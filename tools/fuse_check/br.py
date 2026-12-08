#!/usr/bin/env python3
"""Bounded search, by SAT, for incorrect executions of the "ballot recovery" rules (BR) on a
fuse-style topology with at most one exposed participant (budget one).  See docs/depth-gap.md,
Section 11.9.  Topologies are given as for gen.py; every learner here has one minimal quorum.

Events of a participant p, besides Echo:
  D(l, x)  direct vote: p sees an echo quorum of l for x, and has never promised another value.
  R(x)     promise: p's current value for every learner in the common row.  A participant has one
           current promise, its latest; the causal order of its promises is the "ballot".
  T(l, x)  decisive vote: every member of the quorum of l has current promise x in p's view.
           The promises it saw are its basis.
(l, x) is delivered by a quorum of D(l, x) (fast: depth 4), or by T(l, x) votes of a whole quorum
cast on the same basis.

A view is in epoch 1 when it shows an exposure.  In an epoch-1 view a decisive vote is dead when
  D(l, x):  a member of the quorum that is not exposed has promised another value (it never casts
            D(l, x) after that)
  T(l, x):  a member of the quorum that is not exposed has a promise later than the one in the
            basis (so that basis can no longer be completed)
In an epoch-0 view nothing is dead.  A value is supported in a view when some participant that is
not exposed has a decisive vote for it, for a learner in the common row, that is not dead.

p promises x when x is the only supported value and its current promise is not x.  Nothing else
is needed: a participant never has to be told in what order to act.

Fairness and the question asked are as in gen.py with --budget 1 --strict --common-view.
--prefix NAME fixes the first events to those of an execution written out below and leaves the
rest to the search; --exact NAME checks that execution as it stands.
"""
import sys, time, argparse, itertools
import gen
from gen import CNF
from pysat.solvers import Solver

VALS = (0, 1)

def build(tp, N, viol=('agree', 'happy', 'cascade'), budget=1, opts=()):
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
    labels = [('P', x) for x in VALS] + [('E', x) for x in VALS] + [('R', x) for x in VALS] + \
             [(k, l, x) for k in 'DT' for l in learners for x in VALS] + [('N',), ('U',)]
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
                if lb[0] in 'DT':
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
    haveR = {}
    def HaveR(e, p):                 # e is a promise of p
        k = (e, p)
        if k not in haveR: haveR[k] = f.AND([pl[e][p], f.OR([lab[e][('R', x)] for x in VALS])])
        return haveR[k]
    bad = {}
    def Bad(q, e1, e2):
        k = (q, e1, e2)
        if k not in bad: bad[k] = f.AND([pl[e1][q], pl[e2][q], -P[e2][e1]])
        return bad[k]

    sameb = {}
    def sameB(l, Q, e1, e2):         # the promises of the members of Q in the past of e1 and of e2 are the same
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
        def ok(v, a):                # a is in the common row
            if not LS[a]['row']: return F
            return v.memo(('ok', a), lambda: f.AND([-v.exposed(z) for z in LS[a]['fuses']]))
        def corr(v, a, b):
            return T if a == b else v.memo(('c', min(a, b), max(a, b)), lambda: f.AND([v.ok(a), v.ok(b)]))
        def EQ(v, l, x):
            return v.memo(('eq', l, x), lambda: f.OR([f.AND([v.seen(('E', x), m) for m in q]) for q in Qs[l]]))
        def cur(v, r, x):            # the latest promise of r in the view is for x
            def later(g):
                return f.OR([f.AND([v.inv[g2], HaveR(g2, r), P[g2][g]]) for g2 in range(g + 1, N) if v.inv[g2] != F])
            return v.memo(('cur', r, x), lambda: f.OR([f.AND([v.inv[g], Have(g, ('R', x), r), -later(g)])
                                                       for g in E if v.inv[g] != F]))
        def upto(v, e, r):           # every promise of r in the view is in the past of e, or r is exposed
            return v.memo(('up', e, r), lambda: f.OR([v.exposed(r), f.AND(
                [-f.AND([v.inv[g], HaveR(g, r), -P[e][g]]) for g in E if g != e and v.inv[g] != F])]))
        def evid(v):                 # evidence of death counts in epoch 1 only
            return T if 'evid0' in opts else v.expo()
        def aliveD(v, q, l, x):
            if 'nodeadD' in opts:
                return v.memo(('ad', q, l, x), lambda: f.AND([-v.exposed(q), v.seen(('D', l, x), q)]))
            return v.memo(('ad', q, l, x), lambda: f.AND([-v.exposed(q), v.seen(('D', l, x), q), f.OR(
                [-v.evid()] + [f.AND([f.OR([v.exposed(r), -v.seen(('R', 1 - x), r)]) for r in Q]) for Q in Qs[l] if q in Q])]))
        def aliveT(v, q, l, x):
            def alive(e):
                if 'nodeadT' in opts: return T
                return f.OR([-v.evid()] + [f.AND([v.upto(e, r) for r in Q]) for Q in Qs[l] if q in Q])
            return v.memo(('at', q, l, x), lambda: f.AND([-v.exposed(q), f.OR(
                [f.AND([v.inv[e], Have(e, ('T', l, x), q), alive(e)]) for e in E if v.inv[e] != F])]))
        def sup(v, x):
            return v.memo(('sup', x), lambda: f.OR([f.AND([v.ok(l), f.OR([v.aliveD(q, l, x), v.aliveT(q, l, x)])])
                                                    for l in learners for q in mem[l]]))
        def unanimous(v, p, l, x):   # a quorum of l containing p, nobody exposed, all with current promise x
            return v.memo(('un', p, l, x), lambda: f.AND([v.ok(l), f.OR(
                [f.AND([f.AND([-v.exposed(r), v.cur(r, x)]) for r in Q]) for Q in Qs[l] if p in Q])]))
        def freshT(v, p, l, x):      # p has a T(l, x) cast on the promises now current in the view
            return v.memo(('ft', p, l, x), lambda: f.OR([f.AND([v.inv[e], Have(e, ('T', l, x), p)] + [v.upto(e, r) for r in Q])
                                                         for Q in Qs[l] if p in Q for e in E if v.inv[e] != F]))
        def dcert(v, l, x):
            return v.memo(('dc', l, x), lambda: f.OR([f.AND([v.seen(('D', l, x), m) for m in Q]) for Q in Qs[l]]))
        def tcert(v, l, x):          # T votes of a whole quorum cast on the same promises
            def one(Q):
                m0, rest = Q[0], Q[1:]
                return f.OR([f.AND([v.inv[e0], Have(e0, ('T', l, x), m0)] + [f.OR(
                    [f.AND([v.inv[e], Have(e, ('T', l, x), m), sameB(l, Q, e0, e)]) for e in E if e != e0 and v.inv[e] != F])
                    for m in rest]) for e0 in E if v.inv[e0] != F])
            return v.memo(('tc', l, x), lambda: f.OR([one(Q) for Q in Qs[l]]))
        def got(v, l, x):
            return v.memo(('got', l, x), lambda: f.OR([v.dcert(l, x), v.tcert(l, x)]))
        def mayD(v, p, l, x):
            if 'Dafter' in opts: return v.EQ(l, x)
            return v.memo(('md', p, l, x), lambda: f.AND([v.EQ(l, x), -v.seen(('R', 1 - x), p)]))
        def mayR(v, p, x):
            return v.memo(('mr', p, x), lambda: f.AND([v.sup(x), -v.sup(1 - x)]))

    past = [View([P[e][e2] for e2 in E]) for e in E]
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
    inrow = {p: [l for l in learners if p in mem[l] and LS[l]['row']] for p in real}
    # backward rules
    for e in E:
        V = past[e]
        for x in VALS:
            f.imp(lab[e][('E', x)], V.any(('P', x)))
            for p in real:
                f.add([-Have(e, ('E', x), p), -V.seen(('E', 1 - x), p)])
                f.add([-Have(e, ('R', x), p), V.mayR(p, x)])
                f.add([-Have(e, ('R', x), p), -V.cur(p, x)])
            seed = f.OR([V.EQ(l, x) for l in learners])
            f.imp(lab[e][('R', x)], seed)
            for l in learners:
                for k in 'DT': f.imp(lab[e][(k, l, x)], seed)
                for p in mem[l]:
                    f.add([-Have(e, ('D', l, x), p), V.mayD(p, l, x)])
                    f.add([-Have(e, ('T', l, x), p), V.unanimous(p, l, x)])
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
        echoed = f.OR([Did(p, ('E', x)) for x in VALS])
        f.add([-live[p], -f.OR([V.any(('P', x)) for x in VALS]), echoed])
        for x in VALS:
            if inrow[p]:
                f.add([-live[p], -V.mayR(p, x), V.cur(p, x)])
            for l in learners:
                if p not in mem[l]: continue
                canlive = f.OR([f.AND([-V.exposed(m) for m in Q]) for Q in Qs[l]])
                f.add([-live[p], -V.mayD(p, l, x), -canlive, Did(p, ('D', l, x))])
                f.add([-live[p], -V.unanimous(p, l, x), V.freshT(p, l, x)])
    # deliveries: a quorum of D votes, or T votes of a whole quorum cast on the same promises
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
                learners=learners, ALL=ALL, past=past, mem=mem, dl=dlv, qlive=qlive,
                xp={q: ALL.exposed(q) for q in real}, ex=[past[e].expo() for e in E])

def lbstr(lb):
    v = 'vw'
    if lb[0] == 'P': return 'Propose(%s)' % v[lb[1]]
    if lb[0] == 'E': return 'Echo(%s)' % v[lb[1]]
    if lb[0] == 'R': return 'promise %s' % v[lb[1]]
    if lb[0] in 'DT': return '%s(%s,%s)' % (lb[0], lb[1], v[lb[2]])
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
        out.append('%2d %-4s %-14s sees %-14s%s' % (e, p, lbstr(lb), mx, '  (epoch 1)' if val(ctx['ex'][e]) else ''))
    lv = [p for p in ctx['real'] if val(ctx['live'][p])]
    out.append('live: ' + ' '.join(lv))
    if lv: out.append('final view: %s' % [e for e in range(N) if val(ctx['FV'][lv[0]].inv[e])])
    out.append('exposed at the end: ' + (' '.join(q for q in ctx['real'] if val(ctx['xp'][q])) or 'none'))
    out.append('delivered: ' + ' '.join('%s:%s' % (l, 'vw'[x]) for l in ctx['learners'] for x in VALS
                                        if val(ctx['dl'][(l, x)])))
    return '\n'.join(out)

# ---------------------------------------------------------------- executions written out
TX = "c=x.y; a1=f1.x.t; a2=f2.y.t; cc1=f1.y.s!f1; cc2=f2.x.s!f2"
V_, W_ = 0, 1
TA = "a=f.pab.pac; b=pab.pbc; c=pac.pbc; cc=f.pbc!f"
# On T_X, f2 shows v to x and s and w to y and t.  cc2 gets an echo quorum for v (and will leave
# the row), a2 one for w.
_BASE = [('S', ('P', V_), []), ('S', ('P', W_), []), ('f2', ('E', V_), [0]), ('f2', ('E', W_), [1]),
         ('x', ('E', V_), [0]), ('s', ('E', V_), [0]), ('y', ('E', W_), [1]), ('t', ('E', W_), [1])]
_RACE = _BASE + [
    ('x',  ('D', 'cc2', V_), [2, 4, 5]),        #  8
    ('f1', ('R', V_), [8]),                     #  9
    ('x',  ('R', V_), [8]),                     # 10
    ('t',  ('R', V_), [7, 8]),                  # 11
    ('x',  ('T', 'a1', V_), [9, 10, 11])]       # 12  a lone decisive vote for v
# On T_A, f shows v to pbc and w to pab and pac.  cc gets an echo quorum for v (and will leave),
# a one for w.
_TA = [('S', ('P', V_), []), ('S', ('P', W_), []), ('f', ('E', V_), [0]), ('f', ('E', W_), [1]),
       ('pbc', ('E', V_), [0]), ('pab', ('E', W_), [1]), ('pac', ('E', W_), [1]),
       ('pbc', ('D', 'cc', V_), [2, 4]),        #  7
       ('pbc', ('R', V_), [7]),                 #  8
       ('pab', ('R', V_), [5, 7]),              #  9
       ('pab', ('T', 'b', V_), [8, 9])]         # 10  a lone decisive vote for v
EXECS = {
    # the start of the race that defeats the EA rules (ea_exec.py race): a lone T(a1, v) by x and a
    # lone D(a2, w) by y, which is dead because t has promised v
    'race': dict(topo=TX, events=_RACE + [('y', ('D', 'a2', W_), [3, 6, 7])]),
    # a1 is delivered v on promises copied from cc2, before anybody sees the exposure
    'slowv': dict(topo=TX, events=_RACE + [('f1', ('T', 'a1', V_), [9, 10, 11]), ('t', ('T', 'a1', V_), [9, 10, 11]),
                                           ('y', ('D', 'a2', W_), [3, 6, 7])]),
    # a2 is delivered w on the fast path while x, f1 and s promise v, copied from cc2
    'fastw': dict(topo=TX, events=_BASE + [
        ('y', ('D', 'a2', W_), [3, 6, 7]), ('t', ('D', 'a2', W_), [3, 6, 7]), ('f2', ('D', 'a2', W_), [3, 6, 7]),
        ('x', ('D', 'cc2', V_), [2, 4, 5]), ('x', ('R', V_), [11]), ('f1', ('R', V_), [11]),
        ('s', ('D', 'cc2', V_), [2, 4, 5]), ('s', ('R', V_), [14])]),
    # T_A: a lone T(b, v) against a direct vote for (a, w) that pab's promise has killed
    'ta-lone': dict(topo=TA, events=_TA + [('pac', ('D', 'a', W_), [3, 5, 6]), ('pac', ('R', W_), [11]),
                                           ('f', ('D', 'a', W_), [3, 5, 6])]),
    # the race prefix, and y promises w on its own dead vote before it sees the exposure
    'split': dict(topo=TX, events=_RACE + [('y', ('D', 'a2', W_), [3, 6, 7]), ('y', ('R', W_), [13])]),
    # T_X without an exposure so far: cc2 is delivered v on the fast path, y, t and f1 have echoed w
    'fastv': dict(topo=TX, events=[
        ('S', ('P', V_), []), ('S', ('P', W_), []), ('f2', ('E', V_), [0]), ('x', ('E', V_), [0]), ('s', ('E', V_), [0]),
        ('y', ('E', W_), [1]), ('t', ('E', W_), [1]), ('f1', ('E', W_), [1]),
        ('x', ('D', 'cc2', V_), [2, 3, 4]), ('s', ('D', 'cc2', V_), [2, 3, 4]), ('f2', ('D', 'cc2', V_), [2, 3, 4])]),
    # T_A: a is delivered w on the fast path while pbc promises v, copied from cc
    'ta-fastw': dict(topo=TA, events=_TA[:9] + [('pab', ('D', 'a', W_), [3, 5, 6]), ('pac', ('D', 'a', W_), [3, 5, 6]),
                                                ('f', ('D', 'a', W_), [3, 5, 6])]),
    # two fuses: q2 shows v to c and w to q1; L2 is delivered v on the fast path
    'f2-fastv': dict(topo='fuse2', events=[
        ('S', ('P', V_), []), ('S', ('P', W_), []), ('q2', ('E', V_), [0]), ('q2', ('E', W_), [1]),
        ('c', ('E', V_), [0]), ('q1', ('E', W_), [1]),
        ('c', ('D', 'L2', V_), [2, 4]), ('q2', ('D', 'L2', V_), [2, 4]), ('q1', ('D', 'L', W_), [3, 5])]),
    # T_A: b is delivered v on promises copied from cc, then pac votes directly for (a, w)
    'ta-slowv': dict(topo=TA, events=_TA + [('pbc', ('T', 'b', V_), [8, 9]), ('pac', ('D', 'a', W_), [3, 5, 6]),
                                            ('pac', ('R', W_), [12]), ('f', ('D', 'a', W_), [3, 5, 6])]),
}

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
    ap.add_argument('--viol', default='agree,happy,cascade'); ap.add_argument('--opts', default='')
    ap.add_argument('--force', default=''); ap.add_argument('--prefix', default=None)
    ap.add_argument('--solver', default='cadical153')
    a = ap.parse_args()
    opts = tuple(x for x in a.opts.split(',') if x)
    X = EXECS[a.prefix] if a.prefix else None
    spec = a.topo or X['topo']
    tp = gen.TOPOS[spec]() if spec in gen.TOPOS else gen.topo(spec)
    t0 = time.time()
    ctx = build(tp, a.N, viol=tuple(a.viol.split(',')), opts=opts + (('nonorm',) if X else ()))
    f = ctx['f']
    if X: fix(ctx, X, False)
    for tok in a.force.split():       # expose:q  noexp  live:q  del:l:x  ndel:l:x
        k = tok.split(':')
        if k[0] == 'expose': f.add([ctx['xp'][k[1]]])
        elif k[0] == 'noexp':
            for q in ctx['real']: f.add([-ctx['xp'][q]])
        elif k[0] == 'live': f.add([ctx['live'][k[1]]])
        elif k[0] == 'del': f.add([ctx['dl'][(k[1], 'vw'.index(k[2]))]])
        elif k[0] == 'ndel': f.add([-ctx['dl'][(k[1], 'vw'.index(k[2]))]])
    print('N=%d viol=%s opts=%s prefix=%s: %d vars, %d clauses, built in %.1fs' %
          (a.N, a.viol, a.opts or '-', a.prefix or '-', f.n, len(f.cl), time.time() - t0), flush=True)
    r, m, dt = gen.solve(ctx, a.solver)
    print('SAT' if r else 'UNSAT (nothing with %d events)' % a.N, 'in %.1fs' % dt)
    if r: print(show(ctx, m))
