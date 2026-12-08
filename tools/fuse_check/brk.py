#!/usr/bin/env python3
"""Bounded search, by SAT, for incorrect executions of the BR rules of br.py generalised in three
directions (docs/depth-gap.md, Section 11.10):

  --fast kf     direct rounds on the fast path.  F_1(l, x) needs an echo quorum of l for x,
                F_i(l, x) needs F_{i-1}(l, x) from the quorum of l; a quorum of F_kf delivers,
                at depth kf + 3.  A participant casts no F vote after promising another value.
  --slow ks     rounds on the recovery path.  S_1(l, x) needs current promise x from the quorum
                of l; S_j(l, x) needs S_{j-1}(l, x), cast on the promises still current, from the
                quorum; S_ks votes of the quorum on the same promises deliver.
  --budget b    at most b participants are exposed, at most --fusebudget of them fuses, and only
                those named in --mayexpose (default: anybody).
  --ddeath R    when a decisive direct vote F_kf(l, x) is dead:
                member  a member of the quorum that is not exposed has promised another value
                        (the rule of br.py);
                cert    some participant that is not exposed has a recovery vote S_j for another
                        value, for a learner in the common row: that vote shows that every member
                        of that learner's quorum promised the other value, and one of them is in
                        the quorum of l and honest.
With --fast 1 --slow 1 --budget 1 --ddeath member this is br.py.  The decisive votes are F_kf and
S_ks; promises, support and the death of an S_ks vote are as in br.py.

Learners may have several quorums.  In a topology, "3@c1,c2,c3,c4" stands for every set of three
of the four, and "z.2@c1,c2,c3" for z together with any two of the three (--expand prints the
result).  A recovery vote S_j(l, x) is cast for a quorum Q of l that contains the voter: every
member of Q has current promise x and, for j > 1, has cast S_{j-1}(l, x) for Q on those promises.
It is dead when no quorum it was cast for can still complete: each has a member, not exposed, with
a later promise.  l delivers x from F_kf votes of any quorum, or from S_ks votes of all of a quorum
Q, each cast for Q, on the same promises.
  --after "p:z,..."   p may be exposed only in a history that already shows z exposed (for a
                      participant whose exposure becomes legal when a fuse has removed a learner)
  --opts anyF         every participant may cast direct votes for every learner, and owes them when
                      live (the rules of BallotRecoveryQuorums.lean); by default only members of
                      some quorum of the learner do
"""
import sys, time, argparse, itertools
import gen
from gen import CNF
from pysat.solvers import Solver

VALS = (0, 1)

def expand(spec):
    """k@a,b,c inside a quorum stands for every k-subset of a, b, c."""
    out = []
    for item in spec.split(';'):
        item = item.strip()
        if not item: continue
        name, rhs = item.split('=')
        tail = ''
        if rhs.endswith('~'): rhs, tail = rhs[:-1], '~'
        if '!' in rhs: rhs, fz = rhs.split('!'); tail = '!' + fz + tail
        qs = []
        for q in rhs.split('|'):
            alts = [[]]
            for tok in q.split('.'):
                if '@' in tok:
                    k, ms = tok.split('@'); ms = ms.split(',')
                    alts = [a + list(c) for a in alts for c in itertools.combinations(ms, int(k))]
                else:
                    alts = [a + [tok] for a in alts]
            qs += ['.'.join(a) for a in alts]
        out.append('%s=%s%s' % (name.strip(), '|'.join(qs), tail))
    return '; '.join(out)

def build(tp, N, kf=1, ks=1, viol=('agree', 'happy', 'cascade'), budget=1, fusebudget=None, mayexpose=None,
          ddeath='member', opts=(), after=()):
    f = CNF(); T, F = f.T, f.F
    def XNOR(a, b):
        if a == T: return b
        if a == F: return -b
        z = f.new()
        f.cl.append([-z, -a, b]); f.cl.append([-z, a, -b]); f.cl.append([z, a, b]); f.cl.append([z, -a, -b])
        return z
    S_ = 'S'
    parts = list(tp['parts']) + [S_]
    real = parts[:-1]
    LS = tp['learners']; learners = list(LS.keys())
    Qs = {l: LS[l]['Qs'] for l in learners}
    mem = {l: sorted(set(m for q in Qs[l] for m in q)) for l in learners}
    # --opts anyF: every participant may cast (and, when live, owes) direct votes for every learner
    memF = {l: (list(tp['parts']) if 'anyF' in opts else mem[l]) for l in learners}
    FL = [('F', l, x, i) for l in learners for x in VALS for i in range(1, kf + 1)]
    SL = [('S', l, x, j) for l in learners for x in VALS for j in range(1, ks + 1)]
    labels = [('P', x) for x in VALS] + [('E', x) for x in VALS] + [('R', x) for x in VALS] + FL + SL + [('N',), ('U',)]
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
                if lb[0] in 'FS':
                    for p in real:
                        if p not in (memF if lb[0] == 'F' else mem)[lb[1]]: f.add([-lab[e][lb], -pl[e][p]])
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
    haveR = {}
    def HaveR(e, p):
        k = (e, p)
        if k not in haveR: haveR[k] = f.AND([pl[e][p], f.OR([lab[e][('R', x)] for x in VALS])])
        return haveR[k]
    bad = {}
    def Bad(q, e1, e2):
        k = (q, e1, e2)
        if k not in bad: bad[k] = f.AND([pl[e1][q], pl[e2][q], -P[e2][e1]])
        return bad[k]
    sameb = {}
    def sameB(l, Q, e1, e2):
        a, b = min(e1, e2), max(e1, e2)
        k = (l, tuple(Q), a, b)
        if k not in sameb:
            sameb[k] = f.AND([f.OR([-f.OR([HaveR(g, r) for r in Q]), XNOR(P[a][g], P[b][g])]) for g in E if g != a and g != b])
        return sameb[k]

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
            return v.memo(('ok', a), lambda: f.AND([-v.exposed(z) for z in LS[a]['fuses']]))
        def corr(v, a, b):
            return T if a == b else v.memo(('c', min(a, b), max(a, b)), lambda: f.AND([v.ok(a), v.ok(b)]))
        def EQ(v, l, x):
            return v.memo(('eq', l, x), lambda: f.OR([f.AND([v.seen(('E', x), m) for m in q]) for q in Qs[l]]))
        def cur(v, r, x):
            def later(g):
                return f.OR([f.AND([v.inv[g2], HaveR(g2, r), P[g2][g]]) for g2 in range(g + 1, N) if v.inv[g2] != F])
            return v.memo(('cur', r, x), lambda: f.OR([f.AND([v.inv[g], Have(g, ('R', x), r), -later(g)])
                                                       for g in E if v.inv[g] != F]))
        def upto(v, e, r):
            return v.memo(('up', e, r), lambda: f.OR([v.exposed(r), f.AND(
                [-f.AND([v.inv[g], HaveR(g, r), -P[e][g]]) for g in E if g != e and v.inv[g] != F])]))
        def fq(v, l, x, i):          # F_i(l, x) from a whole quorum
            return v.memo(('fq', l, x, i), lambda: f.OR([f.AND([v.seen(('F', l, x, i), m) for m in Q]) for Q in Qs[l]]))
        def mayF(v, p, l, x, i):
            base = v.EQ(l, x) if i == 1 else v.fq(l, x, i - 1)
            return v.memo(('mf', p, l, x, i), lambda: f.AND([base, -v.seen(('R', 1 - x), p)]))
        def slowvote(v, x):          # a recovery vote for x, for a learner in the row, by somebody not exposed
            return v.memo(('sv', x), lambda: f.OR([f.AND([v.ok(a), -v.exposed(q), v.seen(('S', a, x, j), q)])
                                                   for a in learners for q in mem[a] for j in range(1, ks + 1)]))
        def aliveD(v, q, l, x):
            if ddeath == 'cert':
                dead = v.slowvote(1 - x)
            else:
                dead = f.AND([v.expo(), -f.OR([f.AND([f.OR([v.exposed(r), -v.seen(('R', 1 - x), r)]) for r in Q])
                                               for Q in Qs[l] if q in Q])])
            return v.memo(('ad', q, l, x), lambda: f.AND([-v.exposed(q), v.seen(('F', l, x, kf), q), -dead]))
        def aliveT(v, q, l, x):
            def alive(e):                # some quorum the vote was cast for can still complete
                return f.OR([f.AND([justS(e, l, x, ks, Q), f.OR([-v.expo(), f.AND([v.upto(e, r) for r in Q])])])
                             for Q in Qs[l] if q in Q])
            return v.memo(('at', q, l, x), lambda: f.AND([-v.exposed(q), f.OR(
                [f.AND([v.inv[e], Have(e, ('S', l, x, ks), q), alive(e)]) for e in E if v.inv[e] != F])]))
        def sup(v, x):
            return v.memo(('sup', x), lambda: f.OR(
                [f.AND([v.ok(l), v.aliveD(q, l, x)]) for l in learners for q in memF[l]] +
                [f.AND([v.ok(l), v.aliveT(q, l, x)]) for l in learners for q in mem[l]]))
        def freshS(v, p, l, x, j, Q):    # p has S_j(l, x), cast for Q, on the promises now current in the view
            return v.memo(('fs', p, l, x, j, tuple(Q)), lambda: f.OR(
                [f.AND([v.inv[e], Have(e, ('S', l, x, j), p), justS(e, l, x, j, Q)] + [v.upto(e, r) for r in Q])
                 for e in E if v.inv[e] != F]))
        def readyS(v, l, x, j, Q):       # an S_j(l, x) vote for Q is in order
            def mk():
                c = [v.ok(l)] + [f.AND([-v.exposed(r), v.cur(r, x)]) for r in Q]
                if j > 1: c += [v.freshS(r, l, x, j - 1, Q) for r in Q]
                return f.AND(c)
            return v.memo(('rs', l, x, j, tuple(Q)), mk)
        def dcert(v, l, x):
            return v.fq(l, x, kf)
        def tcert(v, l, x):
            lb = ('S', l, x, ks)
            def one(Q):
                m0, rest = Q[0], Q[1:]
                return f.OR([f.AND([v.inv[e0], Have(e0, lb, m0), justS(e0, l, x, ks, Q)] + [f.OR(
                    [f.AND([v.inv[e], Have(e, lb, m), justS(e, l, x, ks, Q), sameB(l, Q, e0, e)])
                     for e in E if e != e0 and v.inv[e] != F])
                    for m in rest]) for e0 in E if v.inv[e0] != F])
            return v.memo(('tc', l, x), lambda: f.OR([one(Q) for Q in Qs[l]]))
        def got(v, l, x):
            return v.memo(('got', l, x), lambda: f.OR([v.dcert(l, x), v.tcert(l, x)]))
        def mayR(v, p, x):
            return v.memo(('mr', p, x), lambda: f.AND([v.sup(x), -v.sup(1 - x)]))

    past = [View([P[e][e2] for e2 in E]) for e in E]
    ALL = View([T for e in E])
    justs = {}
    def justS(e, l, x, j, Q):        # at event e, an S_j(l, x) vote for the quorum Q is in order
        k = (e, l, x, j, tuple(Q))
        if k not in justs: justs[k] = past[e].readyS(l, x, j, Q)
        return justs[k]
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
    inrow = {p: [l for l in learners if (p in mem[l] or 'anyF' in opts) and LS[l]['row']] for p in real}
    for e in E:
        V = past[e]
        for x in VALS:
            f.imp(lab[e][('E', x)], V.any(('P', x)))
            seed = f.OR([V.EQ(l, x) for l in learners])
            f.imp(lab[e][('R', x)], seed)
            for p in real:
                f.add([-Have(e, ('E', x), p), -V.seen(('E', 1 - x), p)])
                f.add([-Have(e, ('R', x), p), V.mayR(p, x)])
                f.add([-Have(e, ('R', x), p), -V.cur(p, x)])
            for l in learners:
                for i in range(1, kf + 1):
                    f.imp(lab[e][('F', l, x, i)], seed)
                    for p in memF[l]: f.add([-Have(e, ('F', l, x, i), p), V.mayF(p, l, x, i)])
                for j in range(1, ks + 1):
                    f.imp(lab[e][('S', l, x, j)], seed)
                    for p in mem[l]:
                        f.add([-Have(e, ('S', l, x, j), p)] + [justS(e, l, x, j, Q) for Q in Qs[l] if p in Q])
    for e in E:
        for p in real:
            f.add([-lab[e][('N',)], -pl[e][p], live[p]])
    # environment
    for a, b in itertools.combinations_with_replacement(learners, 2):
        for qa in Qs[a]:
            for qb in Qs[b]:
                common = [m for m in qa if m in qb]
                f.add([-ALL.corr(a, b)] + [-ALL.exposed(m) for m in common])
    for sub in itertools.combinations(real, budget + 1):
        f.add([-ALL.exposed(z) for z in sub])
    fuses = sorted(set(z for l in learners for z in LS[l]['fuses']))
    if fusebudget is not None:
        for sub in itertools.combinations(fuses, fusebudget + 1):
            f.add([-ALL.exposed(z) for z in sub])
    if mayexpose is not None:
        for q in real:
            if q not in mayexpose: f.add([-ALL.exposed(q)])
    for (p, z) in after:             # two incomparable events of p need z exposed in what lies below them
        for e2 in E:
            for e1 in range(e2):
                under = lambda g: f.OR([P[e1][g], P[e2][g]])
                f.add([-Bad(p, e1, e2)] + [f.AND([Bad(z, g1, g2), under(g1), under(g2)])
                                           for g2 in range(e2) for g1 in range(g2)])
    # fairness
    for p in real:
        f.add([-live[p], -ALL.exposed(p)])
        V = FV[p]
        echoed = f.OR([Did(p, ('E', x)) for x in VALS])
        f.add([-live[p], -f.OR([V.any(('P', x)) for x in VALS]), echoed])
        for x in VALS:
            if inrow[p]:
                f.add([-live[p], -V.mayR(p, x), V.cur(p, x)])
            for l in learners:
                canlive = f.OR([f.AND([-V.exposed(m) for m in Q]) for Q in Qs[l]])
                if p in memF[l]:
                    for i in range(1, kf + 1):
                        f.add([-live[p], -V.mayF(p, l, x, i), -canlive, Did(p, ('F', l, x, i))])
                if p not in mem[l]: continue
                for j in range(1, ks + 1):
                    for Q in Qs[l]:
                        if p in Q: f.add([-live[p], -V.readyS(l, x, j, Q), V.freshS(p, l, x, j, Q)])
    dlv = {(l, x): ALL.got(l, x) for l in learners for x in VALS}
    def qlive(l): return f.OR([f.AND([live[m] for m in q]) for q in Qs[l]])
    def missing(l, x): return f.OR([f.AND([live[p], -FV[p].got(l, x)]) for p in real])
    def nofast(l, x): return f.OR([f.AND([live[p], -FV[p].dcert(l, x)]) for p in real])
    vs = []
    if 'agree' in viol:
        for a in learners:
            for b in learners:
                vs.append(f.AND([ALL.corr(a, b), dlv[(a, 0)], dlv[(b, 1)]]))
    if 'cascade' in viol:
        for a in learners:
            for b in learners:
                for x in VALS:
                    vs.append(f.AND([ALL.corr(a, b), dlv[(a, x)], qlive(b), missing(b, x)]))
    for x in VALS:
        only = -ALL.any(('P', 1 - x))
        obs = f.OR([f.AND([live[p], FV[p].any(('P', x))]) for p in real])
        for l in learners:
            if 'happy' in viol: vs.append(f.AND([only, obs, qlive(l), missing(l, x)]))
            if 'fast' in viol: vs.append(f.AND([only, obs, qlive(l), nofast(l, x)]))
    if 'none' not in viol:
        f.add(vs)
    return dict(f=f, pl=pl, lab=lab, P=P, live=live, FV=FV, labels=labels, parts=parts, real=real, N=N,
                learners=learners, ALL=ALL, past=past, mem=mem, dl=dlv, qlive=qlive, kf=kf, ks=ks,
                xp={q: ALL.exposed(q) for q in real}, ex=[past[e].expo() for e in E])

def lbstr(lb):
    v = 'vw'
    if lb[0] == 'P': return 'Propose(%s)' % v[lb[1]]
    if lb[0] == 'E': return 'Echo(%s)' % v[lb[1]]
    if lb[0] == 'R': return 'promise %s' % v[lb[1]]
    if lb[0] in 'FS': return '%s%d(%s,%s)' % (lb[0], lb[3], lb[1], v[lb[2]])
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
        out.append('%2d %-4s %-14s sees %-14s%s' % (e, p, lbstr(lb), mx, '  (exposure seen)' if val(ctx['ex'][e]) else ''))
    lv = [p for p in ctx['real'] if val(ctx['live'][p])]
    out.append('live: ' + ' '.join(lv))
    if lv: out.append('final view: %s' % [e for e in range(N) if val(ctx['FV'][lv[0]].inv[e])])
    out.append('exposed at the end: ' + (' '.join(q for q in ctx['real'] if val(ctx['xp'][q])) or 'none'))
    out.append('delivered: ' + ' '.join('%s:%s' % (l, 'vw'[x]) for l in ctx['learners'] for x in VALS
                                        if val(ctx['dl'][(l, x)])))
    return '\n'.join(out)

EXECS = {}
try:
    from brk_execs import EXECS
except ImportError:
    pass

def fix(ctx, X, exact):
    f = ctx['f']; ev = X['events']; past = []
    for e, (p, lb, pre) in enumerate(ev):
        s = set()
        for q in pre: s |= {q} | past[q]
        past.append(s)
        f.add([ctx['pl'][e][p]]); f.add([ctx['lab'][e][lb]])
        for e2 in range(e): f.add([ctx['P'][e][e2] if e2 in past[e] else -ctx['P'][e][e2]])
    if exact:
        for p in ctx['real']: f.add([ctx['live'][p] if p in X['live'] else -ctx['live'][p]])

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--topo', default=None); ap.add_argument('-N', type=int, default=14)
    ap.add_argument('--fast', type=int, default=1); ap.add_argument('--slow', type=int, default=1)
    ap.add_argument('--budget', type=int, default=1); ap.add_argument('--fusebudget', type=int, default=None)
    ap.add_argument('--mayexpose', default=None); ap.add_argument('--ddeath', default='member', choices=['member', 'cert'])
    ap.add_argument('--viol', default='agree,happy,cascade'); ap.add_argument('--opts', default='')
    ap.add_argument('--force', default=''); ap.add_argument('--prefix', default=None); ap.add_argument('--exact', default=None)
    ap.add_argument('--solver', default='cadical153'); ap.add_argument('--after', default='')
    ap.add_argument('--expand', action='store_true')
    a = ap.parse_args()
    opts = tuple(x for x in a.opts.split(',') if x)
    name = a.prefix or a.exact
    X = EXECS[name] if name else None
    spec = a.topo or X['topo']
    if spec not in gen.TOPOS: spec = expand(spec)
    if a.expand: print(spec); sys.exit(0)
    tp = gen.TOPOS[spec]() if spec in gen.TOPOS else gen.topo(spec)
    N = len(X['events']) if a.exact else a.N
    t0 = time.time()
    ctx = build(tp, N, kf=a.fast, ks=a.slow, viol=tuple(a.viol.split(',')), budget=a.budget, fusebudget=a.fusebudget,
                mayexpose=a.mayexpose.split(',') if a.mayexpose else None, ddeath=a.ddeath,
                opts=opts + (('nonorm',) if X else ()),
                after=[tuple(t.split(':')) for t in a.after.split(',') if t])
    f = ctx['f']
    if X: fix(ctx, X, bool(a.exact))
    for tok in a.force.split():       # expose:q  noexp  live:q  del:l:x  ndel:l:x
        k = tok.split(':')
        if k[0] == 'expose': f.add([ctx['xp'][k[1]]])
        elif k[0] == 'noexp':
            for q in ctx['real']: f.add([-ctx['xp'][q]])
        elif k[0] == 'live': f.add([ctx['live'][k[1]]])
        elif k[0] == 'del': f.add([ctx['dl'][(k[1], 'vw'.index(k[2]))]])
        elif k[0] == 'ndel': f.add([-ctx['dl'][(k[1], 'vw'.index(k[2]))]])
    print('N=%d fast=%d slow=%d budget=%d ddeath=%s viol=%s %s: %d vars, %d clauses, built in %.1fs' %
          (N, a.fast, a.slow, a.budget, a.ddeath, a.viol, name or '', f.n, len(f.cl), time.time() - t0), flush=True)
    r, m, dt = gen.solve(ctx, a.solver)
    print('SAT' if r else 'UNSAT (nothing with %d events)' % N, 'in %.1fs' % dt)
    if r: print(show(ctx, m))
