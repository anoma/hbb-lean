#!/usr/bin/env python3
"""Bounded search, by SAT, for incorrect executions of rank-based broadcast rules on arbitrary
"fuse-style" topologies.  A generalisation of enc.py, used to test whether the own-vote recovery
protocol (docs/own-vote-recovery.md), which is written for fuse topologies, extends to others
(docs/depth-gap.md, Section 11.6).  cegar.py searches over voting orders with it.

Topology.  Participants; an external proposer S.  Each learner has one or more minimal quorums, a
set of fuses (participants whose exposure removes the learner from the main row) and a flag saying
whether it is in the main row at all.  At a view, a ~ b iff a == b, or both are in the main row and
none of their fuses is exposed in the view.

Environment. At the entire execution, each event's strict causal past and each live
participant's final view, quorums of correlated learners must intersect in a sequential
participant. This is the place-independent form of correlationSeq for these topologies.
  --budget k          at most k fuses are exposed
  --strict            with --budget: at most k quorum participants are exposed; the
                      external proposer S belongs to no quorum and is not counted.

Rules (two values v, w; ranks 0 .. R-1; decision rank dr; deliveries are implicit: (l, x) is
delivered when every member of a quorum of l has cast Vote_dr(l, x)).
  backward: Echo?, EchoNE, Vote0? (echo quorum, or any vote for a correlated learner), VoteN?,
            VoteNE, only members of a quorum of l vote for l (dropped by --all-vote, which also
            makes the obligations bind everybody), and the voting order:
            --follow "L1:c<q1,L2:c<q2"   in L1, c casts Vote_n(L1, x), n <= dr, only after q1 has.
  forward (judged at the participant's final view, as in HBB4.Local):
            echo; Vote_n(l, x) for every n < R when its backward prerequisites hold and
            --guard own   the participant's own same-rank conflicting votes are outranked (VoteNE), or
            --guard uoo   every conflicting vote it has seen is outranked (UoO);
            --trig any|dec   a rank-0 vote by transfer is owed on seeing any vote / a vote of rank >= dr
                             for a correlated learner.
HBB4.Local with budget B:        -R B+1 --dr B   --guard uoo --trig dec --all-vote
Own-vote recovery with budget B: -R B+1 --dr B-1 --guard own --trig any  --follow <hub follows fuse>

Fairness.  Live participants are sequential, and each has a final view: a downward-closed set of
events containing every event of every live participant, at which all its obligations are met.
  --common-view       the live participants have the same final view (what they all know once they
                      have told each other everything).  Without it a violation may rest on one live
                      participant knowing something another never learns; UNSAT results are
                      unaffected.

The optional --direct-fast path also accepts rank-zero certificates all of whose votes saw an
echo quorum for the same learner and value. All backward and forward voting rules stay the same.

It asks for an execution with at most N events satisfying the backward rules, the environment
assumption and fairness for some live set, and violating Agreement, Happy Termination or Cascade
Termination.  UNSAT means there is none with at most N events in this model.
"""
import sys, time, argparse, itertools
from pysat.solvers import Solver

class CNF:
    def __init__(s):
        s.n = 0; s.cl = []; s.cache = {}
        s.T = s.new(); s.cl.append([s.T]); s.F = -s.T
    def new(s):
        s.n += 1; return s.n
    def add(s, clause):
        c = [l for l in clause if l != s.F]
        if s.T in c: return
        s.cl.append(c)
    def AND(s, lits):
        ls = set(lits)
        if s.F in ls: return s.F
        ls.discard(s.T)
        for l in ls:
            if -l in ls: return s.F
        if not ls: return s.T
        if len(ls) == 1: return next(iter(ls))
        key = tuple(sorted(ls))
        g = s.cache.get(key)
        if g is not None: return g
        g = s.new()
        for l in ls: s.cl.append([-g, l])
        s.cl.append([g] + [-l for l in ls])
        s.cache[key] = g
        return g
    def OR(s, lits):
        return -s.AND([-l for l in lits])
    def imp(s, a, b):
        s.add([-a, b])

# ---------------------------------------------------------------- topologies
def fuse(D):
    """The fuse topology of LowerBound/FuseLowerBound/Topology.lean with D fuses."""
    qs = ['q%d' % i for i in range(1, D + 1)]
    ls = {'L': dict(Qs=[qs], fuses=[], row=True)}
    for i in range(1, D + 1):
        ls['L%d' % i] = dict(Qs=[['q%d' % i, 'c']], fuses=['q%d' % i], row=True)
    ls['O'] = dict(Qs=[['c']], fuses=[], row=False)
    return dict(parts=['c'] + qs, learners=ls)

def topo(spec):
    """spec: 'a=f.pab.pac; b=pab.pbc; cc=f.pbc!f'   quorum members joined by '.', several quorums
    by '|', fuses after '!', a trailing '~' takes the learner out of the main row."""
    ls = {}; parts = []
    for item in spec.split(';'):
        item = item.strip()
        if not item: continue
        name, rhs = item.split('=')
        row = not rhs.endswith('~'); rhs = rhs.rstrip('~')
        fz = []
        if '!' in rhs:
            rhs, fzs = rhs.split('!'); fz = fzs.split('.')
        Qs = [q.split('.') for q in rhs.split('|')]
        for q in Qs:
            for m in q:
                if m not in parts: parts.append(m)
        ls[name.strip()] = dict(Qs=Qs, fuses=fz, row=row)
    return dict(parts=parts, learners=ls)

TOPOS = {'fuse2': lambda: fuse(2), 'fuse3': lambda: fuse(3), 'fuse4': lambda: fuse(4)}

def parse_follow(s):
    fol = {}
    for item in (s or '').split(','):
        item = item.strip()
        if not item: continue
        l, rel = item.split(':'); m, pred = rel.split('<')
        fol.setdefault(l, {}).setdefault(m, []).append(pred)
    return fol

# ---------------------------------------------------------------- encoding
def build(tp, R, dr, N, guard='own', trig='any', follow=None, viol=('agree', 'happy', 'cascade'),
          budget=None, extra=None, members=True, strict=False,
          open_order=False, common=False, direct_fast=False):
    f = CNF(); T, F = f.T, f.F
    follow = follow or {}
    S = 'S'
    parts = list(tp['parts']) + [S]
    real = parts[:-1]
    LS = tp['learners']; learners = list(LS.keys())
    Qs = {l: LS[l]['Qs'] for l in learners}
    mem = {l: sorted(set(m for q in Qs[l] for m in q)) for l in learners}
    labels = [('P', x) for x in (0, 1)] + [('E', x) for x in (0, 1)] + \
             [('V', l, x, n) for l in learners for x in (0, 1) for n in range(R)] + [('N',), ('U',)]
    E = range(N)
    pl = [{p: f.new() for p in parts} for e in E]
    lab = [{lb: f.new() for lb in labels} for e in E]
    P = [[f.new() if e2 < e else F for e2 in E] for e in E]
    osel = None
    if open_order:
        osel = {(l, m, q): f.new() for l in learners for m in mem[l] for q in mem[l] if m != q}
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
            elif lb[0] in ('E', 'V', 'N'):
                f.add([-lab[e][lb], -pl[e][S]])
                if lb[0] == 'V' and members:
                    for p in real:
                        if p not in mem[lb[1]]: f.add([-lab[e][lb], -pl[e][p]])
    # Use duplicate-free, increasing-index predecessor lists for the Lean
    # world triplets. Earlier slots then denote distinct worlds, so comparing
    # past membership bits suffices. Padding slots denote no world.
    for later in E:
        for earlier in range(later):
            same_place = f.OR([f.AND([pl[earlier][p], pl[later][p]]) for p in parts])
            same_label = f.OR([f.AND([lab[earlier][lb], lab[later][lb]]) for lb in labels])
            different_past = []
            for k in range(later):
                a, b = P[earlier][k], P[later][k]
                different_past.extend([f.AND([a, -b]), f.AND([-a, b])])
            f.add([lab[later][('U',)], -same_place, -same_label] + different_past)
    # normal form: unused slots last, at S, invisible; S proposes v as event 0 and, if at all, w as
    # event 1, both with empty past; causally unrelated neighbours are listed in order of place
    for e in E:
        f.add([-lab[e][('U',)], pl[e][S]])
        if e + 1 < N: f.add([-lab[e][('U',)], lab[e + 1][('U',)]])
        for e2 in range(e):
            f.add([-lab[e][('U',)], -P[e][e2]]); f.add([-lab[e2][('U',)], -P[e][e2]])
    f.add([lab[0][('P', 0)]])
    for e in E:
        f.add([-pl[e][S], lab[e][('P', 0)], lab[e][('P', 1)], lab[e][('U',)]])
        if e != 0: f.add([-lab[e][('P', 0)]])
        if e != 1: f.add([-lab[e][('P', 1)]])
        for e2 in range(e):
            f.add([-lab[e][('P', 1)], -P[e][e2]])
    order = {S: 0}
    for i, p in enumerate(real): order[p] = i + 1
    for e in range(N - 1):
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

    class View:
        def __init__(v, inv):
            v.inv = inv; v.c = {}
        def seen(v, lb, p):
            k = ('s', lb, p)
            if k not in v.c:
                v.c[k] = f.OR([f.AND([v.inv[e], Have(e, lb, p)]) for e in E if v.inv[e] != F])
            return v.c[k]
        def any(v, lb):
            k = ('a', lb)
            if k not in v.c:
                v.c[k] = f.OR([f.AND([v.inv[e], lab[e][lb]]) for e in E if v.inv[e] != F])
            return v.c[k]
        def exposed(v, q):
            k = ('x', q)
            if k not in v.c:
                v.c[k] = f.OR([f.AND([v.inv[e1], v.inv[e2], Bad(q, e1, e2)])
                               for e2 in E if v.inv[e2] != F for e1 in range(e2) if v.inv[e1] != F])
            return v.c[k]
        def ok(v, a):
            if not LS[a]['row']: return F
            return f.AND([-v.exposed(z) for z in LS[a]['fuses']])
        def corr(v, a, b):
            return T if a == b else f.AND([v.ok(a), v.ok(b)])
        def EQ(v, l, x):
            return f.OR([f.AND([v.seen(('E', x), m) for m in q]) for q in Qs[l]])
        def cert(v, l, x, n):
            return f.OR([f.AND([v.seen(('V', l, x, n), m) for m in q]) for q in Qs[l]])
        def TR(v, l, x, lo=0):
            return f.OR([f.AND([v.any(('V', l2, x, n2)), v.corr(l, l2)])
                         for l2 in learners for n2 in range(lo, R)])
        def outrank(v, l, x, n):
            return f.OR([f.AND([v.any(('V', l2, x, m)), v.corr(l, l2)])
                         for l2 in learners for m in range(n + 1, R)])
        def UoO(v, l, x):
            k = ('u', l, x)
            if k not in v.c:
                v.c[k] = f.AND([f.OR([-v.any(('V', b, 1 - x, n)), -v.corr(b, l), v.outrank(l, x, n)])
                                for b in learners for n in range(R)])
            return v.c[k]
        def licence(v, p, l, x, n):
            k = ('lic', p, l, x, n)
            if k not in v.c:
                v.c[k] = f.AND([f.OR([-v.seen(('V', l2, 1 - x, n), p), -v.corr(l, l2), v.outrank(l, x, n)])
                                for l2 in learners])
            return v.c[k]
        def fpre(v, p, l, x, n):
            if n > dr: return T
            if osel is not None:    # the order is left open: one selector variable per edge
                return f.AND([f.OR([-osel[(l, p, q)], v.seen(('V', l, x, n), q)])
                              for q in mem[l] if q != p and p in mem[l]])
            return f.AND([v.seen(('V', l, x, n), q) for q in follow.get(l, {}).get(p, [])])

    past = [View([P[e][e2] for e2 in E]) for e in E]
    ALL = View([T for e in E])
    live = {p: f.new() for p in parts}
    f.add([-live[S]])
    FV = {}
    for p in real:
        inv = [f.new() for e in E]
        FV[p] = View(inv)
        for e in E:
            f.add([-pl[e][p], inv[e]])
            for e2 in range(e): f.add([-inv[e], -P[e][e2], inv[e2]])
            for p2 in real:
                f.add([-live[p], -live[p2], -pl[e][p2], inv[e]])
    if common:      # live participants end with the same view (what they know after final gossip)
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
        for l in learners:
            for x in (0, 1):
                for n in range(R):
                    lb = ('V', l, x, n)
                    if n == 0: f.imp(lab[e][lb], f.OR([V.EQ(l, x), V.TR(l, x)]))
                    else: f.imp(lab[e][lb], V.cert(l, x, n - 1))
                    for p in (mem[l] if members else real):
                        h = Have(e, lb, p)
                        f.imp(h, V.fpre(p, l, x, n))
                        for l2 in learners:
                            f.add([-h, -V.seen(('V', l2, 1 - x, n), p), -V.corr(l, l2), V.outrank(l, x, n)])
    for e in E:
        for p in real:
            f.add([-lab[e][('N',)], -pl[e][p], live[p]])
    # a vote for x has an echo quorum for x of some learner in its past (helps the solver)
    for e in E:
        for x in (0, 1):
            seed = f.OR([past[e].EQ(l, x) for l in learners])
            for l in learners:
                for n in range(R):
                    f.imp(lab[e][('V', l, x, n)], seed)
    # The only times of the represented history are the global final time
    # and its worlds' strict pasts. A live final view is also a time at which
    # the checker requires forward rules (an implicit terminal observation).
    def require_environment(view, active):
        for a, b in itertools.combinations_with_replacement(learners, 2):
            for qa in Qs[a]:
                for qb in Qs[b]:
                    intersection = set(qa).intersection(qb)
                    f.add([-active, -view.corr(a, b)] +
                          [-view.exposed(m) for m in sorted(intersection)])
    require_environment(ALL, T)
    for e in E:
        require_environment(past[e], -lab[e][('U',)])
    for p in real:
        require_environment(FV[p], live[p])
    fuseparts = sorted(set(z for l in learners for z in LS[l]['fuses']))
    if budget is not None:
        # --strict: every exposed participant counts against the budget, not only the fuses
        for sub in itertools.combinations(real if strict else fuseparts, budget + 1):
            f.add([-ALL.exposed(z) for z in sub])
    # fairness, judged at the last tuple
    obl = []
    for p in real:
        f.add([-live[p], -ALL.exposed(p)])
        V = FV[p]
        echoed = f.OR([Did(p, ('E', x)) for x in (0, 1)])
        f.add([-live[p], -f.OR([V.any(('P', 0)), V.any(('P', 1))]), echoed])
        for l in learners:
            if members and p not in mem[l]: continue
            for x in (0, 1):
                for n in range(R):
                    if n == 0:
                        t = f.OR([V.EQ(l, x), V.TR(l, x, dr if trig == 'dec' else 0)])
                    else:
                        t = V.cert(l, x, n - 1)
                    g = V.licence(p, l, x, n) if guard == 'own' else V.UoO(l, x)
                    f.add([-live[p], -f.AND([t, g, V.fpre(p, l, x, n)]), Did(p, ('V', l, x, n))])
                    obl.append((p, l, x, n, f.AND([live[p], t, g]), Did(p, ('V', l, x, n))))
    # violations
    def decision(view, l, x):
        standard = view.cert(l, x, dr)
        if not direct_fast:
            return standard
        # Optional early path: every signer has a rank-zero vote whose own
        # strict past includes an echo quorum for this same learner and value.
        def direct_vote(p):
            return f.OR([f.AND([view.inv[e], Have(e, ('V', l, x, 0), p), past[e].EQ(l, x)])
                         for e in E])
        early = f.OR([f.AND([direct_vote(p) for p in quorum]) for quorum in Qs[l]])
        return f.OR([standard, early])
    def deliverable(l, x): return decision(ALL, l, x)
    def qlive(l): return f.OR([f.AND([live[m] for m in q]) for q in Qs[l]])
    def missing(l, x): return f.OR([f.AND([live[p], -decision(FV[p], l, x)]) for p in real])
    vs = []
    if 'agree' in viol:
        for a in learners:
            for b in learners:
                vs.append(f.AND([ALL.corr(a, b), deliverable(a, 0), deliverable(b, 1)]))
    if 'cascade' in viol:
        for a in learners:
            for b in learners:
                for x in (0, 1):
                    vs.append(f.AND([ALL.corr(a, b), deliverable(a, x), qlive(b), missing(b, x)]))
    if 'happy' in viol:
        for x in (0, 1):
            only = -ALL.any(('P', 1 - x))
            obs = f.OR([f.AND([live[p], FV[p].any(('P', x))]) for p in real])
            for l in learners:
                vs.append(f.AND([only, obs, qlive(l), missing(l, x)]))
    if 'none' not in viol:
        f.add(vs)
    ctx = dict(f=f, pl=pl, lab=lab, P=P, live=live, FV=FV, labels=labels, parts=parts, real=real, N=N,
               learners=learners, ALL=ALL, Did=Did, dr=dr)
    ctx['dl'] = {(l, x): deliverable(l, x) for l in learners for x in (0, 1)}
    ctx['ex'] = {q: ALL.exposed(q) for q in real}
    ctx['obl'] = obl; ctx['mem'] = mem; ctx['osel'] = osel
    if extra: extra(ctx)
    return ctx

def lbstr(lb):
    v = 'vw'
    if lb[0] == 'P': return 'Propose(%s)' % v[lb[1]]
    if lb[0] == 'E': return 'Echo(%s)' % v[lb[1]]
    if lb[0] == 'V': return 'Vote_%d(%s,%s)' % (lb[3], lb[1], v[lb[2]])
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
        out.append('%2d %-4s %-18s sees %s' % (e, p, lbstr(lb), mx))
    out.append('live: ' + ' '.join(p for p in ctx['real'] if val(ctx['live'][p])))
    for p in ctx['real']:
        if val(ctx['live'][p]):
            out.append('final view of %s: %s' % (p, [e for e in range(N) if val(ctx['FV'][p].inv[e])]))
    out.append('exposed at the end: ' + (' '.join(q for q in ctx['real'] if val(ctx['ex'][q])) or 'none'))
    out.append('delivered: ' + ' '.join('%s:%s' % (l, 'vw'[x]) for l in ctx['learners'] for x in (0, 1)
                                        if val(ctx['dl'][(l, x)])))
    return '\n'.join(out)

def solve(ctx, solver='cadical153'):
    s = Solver(name=solver, bootstrap_with=ctx['f'].cl)
    t = time.time(); r = s.solve(); dt = time.time() - t
    m = s.get_model() if r else None
    s.delete()
    return r, m, dt

def run(tp, R, dr, N, **kw):
    ctx = build(tp, R, dr, N, **kw)
    r, m, dt = solve(ctx)
    return r, (show(ctx, m) if r else None), dt

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--topo', default='fuse2'); ap.add_argument('-R', type=int, default=2)
    ap.add_argument('--dr', type=int, default=None); ap.add_argument('-N', type=int, default=12)
    ap.add_argument('--guard', default='own', choices=['own', 'uoo'])
    ap.add_argument('--trig', default='any', choices=['any', 'dec'])
    ap.add_argument('--follow', default=''); ap.add_argument('--viol', default='agree,happy,cascade')
    ap.add_argument('--budget', type=int, default=None)
    ap.add_argument('--all-vote', action='store_true')
    ap.add_argument('--strict', action='store_true')
    ap.add_argument('--direct-fast', action='store_true', help='also deliver from a direct-echo rank-zero certificate; voting obligations are unchanged')
    ap.add_argument('--common-view', action='store_true')
    a = ap.parse_args()
    tp = TOPOS[a.topo]() if a.topo in TOPOS else topo(a.topo)
    dr = a.R - 1 if a.dr is None else a.dr
    t0 = time.time()
    ctx = build(tp, a.R, dr, a.N, guard=a.guard, trig=a.trig, follow=parse_follow(a.follow),
                viol=tuple(a.viol.split(',')), budget=a.budget, members=not a.all_vote, strict=a.strict, common=a.common_view, direct_fast=a.direct_fast)
    print('R=%d dr=%d N=%d guard=%s trig=%s follow=%s viol=%s: %d vars, %d clauses, built in %.1fs' %
          (a.R, dr, a.N, a.guard, a.trig, a.follow or '-', a.viol, ctx['f'].n, len(ctx['f'].cl),
           time.time() - t0), flush=True)
    r, m, dt = solve(ctx)
    print('SAT (violation found)' if r else 'UNSAT (no violation with %d events)' % a.N, 'in %.1fs' % dt)
    if r: print(show(ctx, m))
