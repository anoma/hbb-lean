#!/usr/bin/env python3
"""Bounded search, by SAT, for incorrect executions of the "echo-anchored" rules (EA) on a
fuse-style topology with at most one exposed participant (budget one).  See docs/depth-gap.md,
Section 11.7.  Topologies are given as for gen.py.

Votes for a learner l and value x, cast by members of a quorum of l only:
  D(l, x)  direct:   the voter sees an echo quorum of l for x
  S(l, x)  promise:  the voter sees a decisive vote (D or T) for x for a learner correlated with l,
                     cast by a participant that is not exposed in its view, and not void (below)
  T(l, x)  decisive: the voter sees current rank-0 votes (D or S) for (l, x) from a quorum of l
(l, x) is delivered by a quorum of D(l, x) (fast: depth 4) or a quorum of T(l, x) all cast in the
same epoch (slow).
"Epoch": a view is in epoch 1 when it shows an exposure.  A promise cast in epoch 0 is void in
epoch 1.  In an epoch-1 view the current rank-0 votes are D votes and promises cast in epoch 1.

In epoch 1 a participant acts at least once, and casts S(l, x) only after every other member of a
quorum of l has acted in epoch 1 (so that it sees what they did in epoch 0).  Nobody casts S or T
for a learner each of whose quorums has a member exposed in the view.

Side conditions (own votes for the other value x', for a learner correlated with l in the view):
  D(l, x):  none of any kind, void or not
  S(l, x):  no D unless voidD, no T unless voidT, no promise that is not void
  T(l, x):  no D unless voidD, no T unless voidT, no promise that is not void
voidD(l', x'): the view is in epoch 1 and some other, unexposed member of l' has any vote for x in
               the row of l' (it will never cast D(l', x'))
voidT(l', x'): for a T vote cast in epoch 0: the view is in epoch 1 and some other, unexposed member
               of l' has acted in epoch 1 without having cast T(l', x') (so l' was not delivered in
               epoch 0); for a T vote cast in epoch 1: some other, unexposed member of l' has an
               epoch-1 promise, or a D vote that is not void, for x in the row of l'
The options switch parts of this off, to see what each is for.

Fairness and the question asked are as in gen.py with --budget 1 --strict --common-view.
"""
import sys, time, argparse, itertools
import gen
from gen import CNF
from pysat.solvers import Solver

def build(tp, N, viol=('agree', 'happy', 'cascade'), budget=1, opts=()):
    f = CNF(); T, F = f.T, f.F
    S_ = 'S'
    parts = list(tp['parts']) + [S_]
    real = parts[:-1]
    LS = tp['learners']; learners = list(LS.keys())
    Qs = {l: LS[l]['Qs'] for l in learners}
    mem = {l: sorted(set(m for q in Qs[l] for m in q)) for l in learners}
    VK = ('D', 'S', 'T')
    labels = [('P', x) for x in (0, 1)] + [('E', x) for x in (0, 1)] + \
             [(k, l, x) for k in VK for l in learners for x in (0, 1)] + [('N',), ('U',)]
    E = range(N)
    pl = [{p: f.new() for p in parts} for e in E]
    lab = [{lb: f.new() for lb in labels} for e in E]
    P = [[f.new() if e2 < e else F for e2 in E] for e in E]
    for e in E:
        for d in (pl[e], lab[e]):
            vs = list(d.values()); f.add(vs)
            for a, b in itertools.combinations(vs, 2): f.add([-a, -b])
    for e in E:
        for e1 in range(e):
            for e2 in range(e1):
                f.add([-P[e][e1], -P[e1][e2], P[e][e2]])
    for e in E:
        for lb in labels:
            if lb[0] == 'P':
                for p in real: f.add([-lab[e][lb], -pl[e][p]])
            elif lb[0] != 'U':
                f.add([-lab[e][lb], -pl[e][S_]])
                if lb[0] in VK:
                    for p in real:
                        if p not in mem[lb[1]]: f.add([-lab[e][lb], -pl[e][p]])
    for e in E:
        f.add([-lab[e][('U',)], pl[e][S_]])
        if e + 1 < N: f.add([-lab[e][('U',)], lab[e + 1][('U',)]])
        for e2 in range(e):
            f.add([-lab[e][('U',)], -P[e][e2]]); f.add([-lab[e2][('U',)], -P[e][e2]])
    f.add([lab[0][('P', 0)]])
    for e in E:
        f.add([-pl[e][S_], lab[e][('P', 0)], lab[e][('P', 1)], lab[e][('U',)]])
        if e != 0: f.add([-lab[e][('P', 0)]])
        if e != 1: f.add([-lab[e][('P', 1)]])
        for e2 in range(e):
            f.add([-lab[e][('P', 1)], -P[e][e2]])
    order = {S_: 0}
    for i, p in enumerate(real): order[p] = i + 1
    for e in range(N - 1 if 'nonorm' not in opts else 0):
        for e2 in range(e + 1, N):
            blockers = [P[e2][j] for j in range(e, e2)]
            for p in parts:
                for p2 in parts:
                    if order[p2] < order[p]:
                        f.add(blockers + [-pl[e][p], -pl[e2][p2], lab[e2][('U',)]])
    have = {}
    def Have(e, lb, p):
        k = (e, lb, p)
        if k not in have: have[k] = f.AND([lab[e][lb], pl[e][p]])
        return have[k]
    bad = {}
    def Bad(q, e1, e2):
        k = (q, e1, e2)
        if k not in bad: bad[k] = f.AND([pl[e1][q], pl[e2][q], -P[e2][e1]])
        return bad[k]
    ex = [None] * N          # ex[e]: the past of e shows an exposure

    class View:
        def __init__(v, inv):
            v.inv = inv; v.c = {}
        def memo(v, k, fn):
            if k not in v.c: v.c[k] = fn()
            return v.c[k]
        def seen(v, lb, p):
            return v.memo(('s', lb, p), lambda: f.OR([f.AND([v.inv[e], Have(e, lb, p)]) for e in E if v.inv[e] != F]))
        def any(v, lb):
            return v.memo(('a', lb), lambda: f.OR([f.AND([v.inv[e], lab[e][lb]]) for e in E if v.inv[e] != F]))
        def exposed(v, q):
            return v.memo(('x', q), lambda: f.OR([f.AND([v.inv[e1], v.inv[e2], Bad(q, e1, e2)])
                               for e2 in E if v.inv[e2] != F for e1 in range(e2) if v.inv[e1] != F]))
        def expo(v):
            return v.memo('expo', lambda: f.OR([v.exposed(q) for q in real]))
        def ok(v, a):
            if not LS[a]['row']: return F
            return f.AND([-v.exposed(z) for z in LS[a]['fuses']])
        def corr(v, a, b):
            return T if a == b else v.memo(('c', min(a, b), max(a, b)), lambda: f.AND([v.ok(a), v.ok(b)]))
        def EQ(v, l, x):
            return v.memo(('eq', l, x), lambda: f.OR([f.AND([v.seen(('E', x), m) for m in q]) for q in Qs[l]]))
        def S1(v, l, x, m):          # m has a promise for (l, x) cast in epoch 1
            return v.memo(('s1', l, x, m), lambda: f.OR([f.AND([v.inv[e], Have(e, ('S', l, x), m), ex[e]])
                                                         for e in E if v.inv[e] != F]))
        def Tn(v, n, l, x, m):       # m has T(l, x) cast in epoch n
            return v.memo(('tn', n, l, x, m), lambda: f.OR([f.AND([v.inv[e], Have(e, ('T', l, x), m), ex[e] if n else -ex[e]])
                                                            for e in E if v.inv[e] != F]))
        def liveS(v, l, x, m):       # m has a promise for (l, x) that is not void in this view
            if 'novoidS' in opts: return v.seen(('S', l, x), m)
            return v.memo(('ls', l, x, m), lambda: f.OR([v.S1(l, x, m), f.AND([-v.expo(), v.seen(('S', l, x), m)])]))
        def cur0(v, l, x, m):
            return v.memo(('c0', l, x, m), lambda: f.OR([v.seen(('D', l, x), m), v.liveS(l, x, m)]))
        def cert0(v, l, x):
            return v.memo(('ct0', l, x), lambda: f.OR([f.AND([v.cur0(l, x, m) for m in q]) for q in Qs[l]]))
        def cert(v, k, l, x):        # a quorum of l with votes of kind k for (l, x)
            return v.memo(('ct', k, l, x), lambda: f.OR([f.AND([v.seen((k, l, x), m) for m in q]) for q in Qs[l]]))
        def tcert(v, n, l, x):
            return v.memo(('tct', n, l, x), lambda: f.OR([f.AND([v.Tn(n, l, x, m) for m in q]) for q in Qs[l]]))
        def got(v, l, x):
            if 'mixT' in opts: return v.memo(('got', l, x), lambda: f.OR([v.cert('D', l, x), v.cert('T', l, x)]))
            return v.memo(('got', l, x), lambda: f.OR([v.cert('D', l, x), v.tcert(0, l, x), v.tcert(1, l, x)]))
        def trig(v, l, x):
            # a decisive vote for x, for a learner correlated with l, by a participant not exposed in
            # the view, and not void in the view
            if 'anytrig' in opts:
                return v.memo(('tr', l, x), lambda: f.OR([f.AND([v.corr(a, l), f.OR([v.any(('D', a, x)), v.any(('T', a, x))])])
                                                          for a in learners]))
            def one(a, q):
                return f.AND([-v.exposed(q), f.OR([f.AND([v.seen(('D', a, x), q), -v.voidD(q, a, x)]),
                                                   f.AND([v.Tn(0, a, x, q), -v.voidT0(q, a, x)]),
                                                   f.AND([v.Tn(1, a, x, q), -v.voidT(q, a, x)])])])
            return v.memo(('tr', l, x), lambda: f.OR([f.AND([v.corr(a, l), f.OR([one(a, q) for q in mem[a]])])
                                                      for a in learners]))
        def rep(v, m):               # m has an event whose past shows the exposure
            return v.memo(('rep', m), lambda: f.OR([f.AND([v.inv[e], pl[e][m], ex[e]]) for e in E if v.inv[e] != F]))
        def canlive(v, l):           # some quorum of l has no member exposed in the view
            if 'deadok' in opts: return T
            return v.memo(('cl', l), lambda: f.OR([f.AND([-v.exposed(m) for m in q]) for q in Qs[l]]))
        def waited(v, p, l):         # in epoch 1: every other member of a quorum of l has such an event
            if 'nowait' in opts: return v.canlive(l)
            return v.memo(('wt', p, l), lambda: f.AND([v.canlive(l), f.OR(
                [-v.expo()] + [f.AND([v.rep(m) for m in q if m != p]) for q in Qs[l]])]))
        def votes(v, k, lp, xo, kinds):     # k has a vote of one of the kinds for xo in the row of lp
            def one(kd, a):
                if kd == 'S1': return v.S1(a, xo, k)
                if kd == 'Dalive': return f.AND([v.seen(('D', a, xo), k), -v.voidD(k, a, xo)])
                return v.seen((kd, a, xo), k)
            return f.OR([f.AND([v.corr(a, lp), f.OR([one(kd, a) for kd in kinds if k in mem[a]])]) for a in learners])
        def voidD(v, p, lp, xp):
            if 'novoidD' in opts: return F
            return v.memo(('vd', p, lp, xp), lambda: f.AND([v.expo(), f.OR(
                [f.AND([-v.exposed(k), v.votes(k, lp, 1 - xp, ('D', 'S', 'T'))]) for k in mem[lp] if k != p])]))
        def voidT(v, p, lp, xp):
            if 'novoidT' in opts: return F
            return v.memo(('vt', p, lp, xp), lambda: f.AND([v.expo(), f.OR(
                [f.AND([-v.exposed(k), v.votes(k, lp, 1 - xp, ('Dalive', 'S1'))]) for k in mem[lp] if k != p])]))
        def voidT0(v, p, lp, xp):
            # a T vote cast in epoch 0 is void once another unexposed member of lp has acted in epoch 1
            # without having cast T(lp, xp): then lp was not delivered in epoch 0, and T votes of
            # different epochs do not add up to a delivery
            if 'novoidT' in opts: return F
            if 'mixT' in opts: return v.voidT(p, lp, xp)
            def without(k):
                return f.OR([f.AND([v.inv[e], pl[e][k], ex[e], -past[e].Tn(0, lp, xp, k)]) for e in E if v.inv[e] != F])
            return v.memo(('vt0', p, lp, xp), lambda: f.AND([v.expo(), f.OR(
                [f.AND([-v.exposed(k), without(k)]) for k in mem[lp] if k != p])]))
        def blockD(v, p, l, x):
            return v.memo(('bd', p, l, x), lambda: f.OR([f.AND([v.corr(l, a), v.seen((k, a, 1 - x), p)])
                                                         for a in learners if p in mem[a] for k in VK]))
        def blockST(v, p, l, x):
            def one(a):
                return f.AND([v.corr(l, a), f.OR([
                    f.AND([v.seen(('D', a, 1 - x), p), -v.voidD(p, a, 1 - x)]),
                    f.AND([v.Tn(0, a, 1 - x, p), -v.voidT0(p, a, 1 - x)]),
                    f.AND([v.Tn(1, a, 1 - x, p), -v.voidT(p, a, 1 - x)]),
                    v.liveS(a, 1 - x, p)])])
            return v.memo(('bs', p, l, x), lambda: f.OR([one(a) for a in learners if p in mem[a]]))

    past = [View([P[e][e2] for e2 in E]) for e in E]
    for e in E: ex[e] = past[e].expo()
    ALL = View([T for e in E])
    live = {p: f.new() for p in parts}
    f.add([-live[S_]])
    FV = {}
    for p in real:
        inv = [f.new() for e in E]
        FV[p] = View(inv)
        for e in E:
            f.add([-pl[e][p], inv[e]])
            for e2 in range(e): f.add([-inv[e], -P[e][e2], inv[e2]])
            for p2 in real:
                f.add([-live[p], -live[p2], -pl[e][p2], inv[e]])
    for p in real:
        for p2 in real:
            if p != p2:
                for e in E: f.add([-live[p], -live[p2], -FV[p].inv[e], FV[p2].inv[e]])
    did = {}
    def Did(p, lb):
        k = (p, lb)
        if k not in did: did[k] = f.OR([Have(e, lb, p) for e in E])
        return did[k]
    # backward rules
    for e in E:
        V = past[e]
        for x in (0, 1):
            f.imp(lab[e][('E', x)], V.any(('P', x)))
            for p in real:
                f.add([-Have(e, ('E', x), p), -V.seen(('E', 1 - x), p)])
            seed = f.OR([V.EQ(l, x) for l in learners])
            for l in learners:
                for k in VK: f.imp(lab[e][(k, l, x)], seed)
        for l in learners:
            for x in (0, 1):
                f.imp(lab[e][('D', l, x)], V.EQ(l, x))
                f.imp(lab[e][('S', l, x)], V.trig(l, x))
                f.imp(lab[e][('T', l, x)], V.cert0(l, x))
                for p in mem[l]:
                    f.add([-Have(e, ('D', l, x), p), -V.blockD(p, l, x)])
                    f.add([-Have(e, ('S', l, x), p), -V.blockST(p, l, x)])
                    f.add([-Have(e, ('S', l, x), p), V.waited(p, l)])
                    f.add([-Have(e, ('T', l, x), p), -V.blockST(p, l, x)])
                    f.add([-Have(e, ('T', l, x), p), V.canlive(l)])
    for e in E:
        for p in real:
            f.add([-lab[e][('N',)], -pl[e][p], live[p]])
    # environment: correlationSeq at the end, at most `budget` participants exposed
    for a, b in itertools.combinations_with_replacement(learners, 2):
        for qa in Qs[a]:
            for qb in Qs[b]:
                common = [m for m in qa if m in qb]
                f.add([-ALL.corr(a, b)] + [-ALL.exposed(m) for m in common])
    for sub in itertools.combinations(real, budget + 1):
        f.add([-ALL.exposed(z) for z in sub])
    # fairness, judged at the common final view
    for p in real:
        f.add([-live[p], -ALL.exposed(p)])
        V = FV[p]
        echoed = f.OR([Did(p, ('E', x)) for x in (0, 1)])
        f.add([-live[p], -f.OR([V.any(('P', 0)), V.any(('P', 1))]), echoed])
        if 'nowait' not in opts: f.add([-live[p], -V.expo(), V.rep(p)])
        for l in learners:
            if p not in mem[l]: continue
            for x in (0, 1):
                f.add([-live[p], -V.EQ(l, x), V.blockD(p, l, x), Did(p, ('D', l, x))])
                f.add([-live[p], -V.trig(l, x), V.blockST(p, l, x), -V.waited(p, l), V.cur0(l, x, p)])
                if 'mixT' in opts:
                    f.add([-live[p], -V.cert0(l, x), V.blockST(p, l, x), Did(p, ('T', l, x))])
                else:       # a T vote of the current epoch
                    f.add([-live[p], -V.cert0(l, x), V.blockST(p, l, x), -V.canlive(l), V.expo(), V.Tn(0, l, x, p), V.Tn(1, l, x, p)])
                    f.add([-live[p], -V.cert0(l, x), V.blockST(p, l, x), -V.canlive(l), -V.expo(), V.Tn(1, l, x, p)])
    # violations
    def quorum(k, l, x): return f.OR([f.AND([Did(m, (k, l, x)) for m in q]) for q in Qs[l]])
    def delivered(l, x):
        if 'mixT' in opts: return f.OR([quorum('D', l, x), quorum('T', l, x)])
        return f.OR([quorum('D', l, x), ALL.tcert(0, l, x), ALL.tcert(1, l, x)])
    def qlive(l): return f.OR([f.AND([live[m] for m in q]) for q in Qs[l]])
    def missing(l, x): return f.OR([f.AND([live[p], -FV[p].got(l, x)]) for p in real])
    def nofast(l, x): return f.OR([f.AND([live[p], -FV[p].cert('D', l, x)]) for p in real])
    vs = []
    if 'agree' in viol:
        for a in learners:
            for b in learners:
                vs.append(f.AND([ALL.corr(a, b), delivered(a, 0), delivered(b, 1)]))
    if 'cascade' in viol:
        for a in learners:
            for b in learners:
                for x in (0, 1):
                    vs.append(f.AND([ALL.corr(a, b), delivered(a, x), qlive(b), missing(b, x)]))
    for x in (0, 1):
        only = -ALL.any(('P', 1 - x))
        obs = f.OR([f.AND([live[p], FV[p].any(('P', x))]) for p in real])
        for l in learners:
            if 'happy' in viol: vs.append(f.AND([only, obs, qlive(l), missing(l, x)]))
            if 'fast' in viol: vs.append(f.AND([only, obs, qlive(l), nofast(l, x)]))
    if 'none' not in viol:
        f.add(vs)
    ctx = dict(f=f, pl=pl, lab=lab, P=P, live=live, FV=FV, labels=labels, parts=parts, real=real, N=N,
               learners=learners, ALL=ALL, Did=Did, ex=ex, mem=mem, delivered=delivered, qlive=qlive)
    ctx['dl'] = {(l, x): delivered(l, x) for l in learners for x in (0, 1)}
    ctx['xp'] = {q: ALL.exposed(q) for q in real}
    return ctx

def lbstr(lb):
    v = 'vw'
    if lb[0] == 'P': return 'Propose(%s)' % v[lb[1]]
    if lb[0] == 'E': return 'Echo(%s)' % v[lb[1]]
    if lb[0] in 'DST': return '%s(%s,%s)' % (lb[0], lb[1], v[lb[2]])
    return '-'

def show(ctx, model):
    val = lambda l: (model[abs(l) - 1] > 0) == (l > 0)
    N = ctx['N']; out = []
    for e in range(N):
        p = [q for q in ctx['parts'] if val(ctx['pl'][e][q])][0]
        lb = [x for x in ctx['labels'] if val(ctx['lab'][e][x])][0]
        past = [e2 for e2 in range(e) if val(ctx['P'][e][e2])]
        mx = [a for a in past if not any(val(ctx['P'][b][a]) for b in past if b > a)]
        if lb[0] == 'U': continue
        out.append('%2d %-4s %-14s sees %-12s%s' % (e, p, lbstr(lb), mx, '  (epoch 1)' if val(ctx['ex'][e]) else ''))
    lv = [p for p in ctx['real'] if val(ctx['live'][p])]
    out.append('live: ' + ' '.join(lv))
    if lv: out.append('final view: %s' % [e for e in range(N) if val(ctx['FV'][lv[0]].inv[e])])
    out.append('exposed at the end: ' + (' '.join(q for q in ctx['real'] if val(ctx['xp'][q])) or 'none'))
    out.append('delivered: ' + ' '.join('%s:%s' % (l, 'vw'[x]) for l in ctx['learners'] for x in (0, 1)
                                        if val(ctx['dl'][(l, x)])))
    return '\n'.join(out)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--topo', required=True); ap.add_argument('-N', type=int, default=14)
    ap.add_argument('--viol', default='agree,happy,cascade'); ap.add_argument('--opts', default='')
    ap.add_argument('--force', default='')
    a = ap.parse_args()
    tp = gen.TOPOS[a.topo]() if a.topo in gen.TOPOS else gen.topo(a.topo)
    t0 = time.time()
    ctx = build(tp, a.N, viol=tuple(a.viol.split(',')), opts=tuple(x for x in a.opts.split(',') if x))
    f = ctx['f']
    for tok in a.force.split():       # expose:q  live:q  del:l:x  ndel:l:x  qlive:l
        k = tok.split(':')
        if k[0] == 'expose': f.add([ctx['xp'][k[1]]])
        elif k[0] == 'live': f.add([ctx['live'][k[1]]])
        elif k[0] == 'del': f.add([ctx['dl'][(k[1], 'vw'.index(k[2]))]])
        elif k[0] == 'ndel': f.add([-ctx['dl'][(k[1], 'vw'.index(k[2]))]])
        elif k[0] == 'qlive': f.add([ctx['qlive'](k[1])])
    print('N=%d viol=%s opts=%s: %d vars, %d clauses, built in %.1fs' %
          (a.N, a.viol, a.opts or '-', f.n, len(f.cl), time.time() - t0), flush=True)
    r, m, dt = gen.solve(ctx)
    print('SAT' if r else 'UNSAT (nothing with %d events)' % a.N, 'in %.1fs' % dt)
    if r: print(show(ctx, m))
