#!/usr/bin/env python3
"""Bounded search, by SAT, for incorrect executions of HBB4-style rules on the fuse topology.

Participants: 0 = hub c, 1..D = fuses q_i, D+1 = external proposer s.
Learners:     0 = L (minimal quorum: all fuses), i = L_i (minimal quorum {q_i, c}).
Correlation at a view: a ~ b iff a == b or both ok, where ok(L) always and ok(L_i) iff q_i is
sequential in the view.  Two values, v and w.

An execution is N events in a topological order; event e has a place, a label and a past P[e]
(a transitive set of earlier events).  Labels: Propose(x), Echo(x), Vote_n(l, x) with n < R (R ranks,
decision rank R-1, no votes above it), an observation-only tuple "-", and unused padding.
Deliveries are implicit: (l, x) is deliverable when every member of l's minimal quorum has a
Vote_{R-1}(l, x) event somewhere in the history (a fresh participant can then deliver).

The formula asks for an execution satisfying
  * the backward rules (Echo?, EchoNE, Vote0?, VoteN?, VoteNE as in ThyHBB4C, plus the options below),
  * the environment assumption (hub sequential, some fuse sequential),
  * fairness for a chosen live set: live participants are sequential, have a final view containing
    every event of every live participant, and have met every forward-rule obligation,
and violating Agreement, Happy Termination or Cascade Termination (--viol), or exhibiting two
clashing obligations (--viol clash).  UNSAT means: no such execution with at most N events.

Options (rule variants):
  --hf none|rank0|all   hub follows: c casts Vote_n(L_i, x) only after q_i has (rank 0 only / every rank)
  --all-vote            drop "only members of a learner's minimal quorum vote for it"
  --all-oblige          voting obligations bind every live participant, not only the members of the
                        learner's minimal quorum (as in ThyHBB4C; use together with --all-vote)
  --guard G             where the side condition of a voting obligation is tested:
                        event (at the tuple where the certificate is seen; ThyHBB4C, the default),
                        terminal (at the participant's own last tuple; HBB4.Local),
                        global (at the end of time, with every event in view; HBB4.Stable)
                        always (at every tuple of the participant; for comparison only)
  --uoo all|seq|own|drv side condition of the obligations:
                          all  ThyHBB4C's UoO (every observed conflicting vote is outranked)
                          seq  the same, ignoring votes cast by participants exposed in the view
                          own  the same, for the participant's own votes only
                          drv  UoO, or a "driver": a decision-rank vote for the value, cast by a
                               participant not exposed in the view, for a learner always correlated
  --trig vote|voteseq|cert   what triggers a rank-0 vote by transfer: any decision-rank vote / one by
                          a participant not exposed in the view / a decision-rank certificate
  --force "..."         extra constraints, e.g. "x1 x2 live0 live3 w dl0v ndl3v" (see the code)

The candidate protocol of docs/depth-gap.md is:  -R D-1 --hf all --uoo drv --trig voteseq
ThyHBB4C with budget B is:                       -R B+1 --hf none --all-vote --all-oblige (default --uoo, --trig, --guard)

The search space is cut down by a normal form (one proposal per value, by s, with empty past; the
greedy listing of events by place; exposed fuses listed first, then live ones; observation-only
tuples only for live participants).  Each of these keeps a representative of every execution up to
renaming of the fuses and of the two values.
"""
import sys, time, argparse, itertools
from pysat.solvers import Cadical153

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
    def imp(s, a, b):           # a -> b
        s.add([-a, b])

def build(D, R, N, hf='none', members=True, viol=('agree', 'happy', 'cascade'), extra=None, noswitch=False,
          uoo='all', trig='vote', noop_any=False, guard='event', oblige_all=False):
    f = CNF(); T, F = f.T, f.F
    C, S = 0, D + 1
    parts = list(range(D + 2))
    fuses = list(range(1, D + 1))
    learners = list(range(D + 1))
    Q = {0: list(fuses)}
    for i in fuses: Q[i] = [i, C]
    labels = [('P', x) for x in (0, 1)] + [('E', x) for x in (0, 1)] + \
             [('V', l, x, n) for l in learners for x in (0, 1) for n in range(R)] + [('N',), ('U',)]
    E = range(N)
    pl = [{p: f.new() for p in parts} for e in E]
    lab = [{lb: f.new() for lb in labels} for e in E]
    P = [[f.new() if e2 < e else F for e2 in E] for e in E]
    for e in E:
        for d in (pl[e], lab[e]):
            vs = list(d.values()); f.add(vs)
            for a, b in itertools.combinations(vs, 2): f.add([-a, -b])
    # pasts are transitive
    for e in E:
        for e1 in range(e):
            for e2 in range(e1):
                f.add([-P[e][e1], -P[e1][e2], P[e][e2]])
    # which labels can sit where
    for e in E:
        for lb in labels:
            if lb[0] == 'P':
                for p in parts:
                    if p != S: f.add([-lab[e][lb], -pl[e][p]])
            elif lb[0] == 'E':
                f.add([-lab[e][lb], -pl[e][S]])
            elif lb[0] == 'V':
                f.add([-lab[e][lb], -pl[e][S]])
                if members:
                    for p in parts:
                        if p not in Q[lb[1]]: f.add([-lab[e][lb], -pl[e][p]])
    # ---- normal form (each constraint keeps at least one representative of every execution) ----
    # unused slots come last, sit at s, and are invisible
    for e in E:
        f.add([-lab[e][('U',)], pl[e][S]])
        if e + 1 < N: f.add([-lab[e][('U',)], lab[e + 1][('U',)]])
        for e2 in range(e):
            f.add([-lab[e][('U',)], -P[e][e2]]); f.add([-lab[e2][('U',)], -P[e][e2]])
    # s only proposes; one proposal per value, with empty past; v is proposed first (event 0),
    # and w, if proposed at all, is event 1
    f.add([lab[0][('P', 0)]])
    for e in E:
        f.add([-pl[e][S], lab[e][('P', 0)], lab[e][('P', 1)], lab[e][('U',)]])
        if e != 0: f.add([-lab[e][('P', 0)]])
        if e != 1: f.add([-lab[e][('P', 1)]])
        for e2 in range(e):
            f.add([-lab[e][('P', 1)], -P[e][e2]])
    # adjacent causally unrelated events are listed in order of place
    # (the listing is the greedy one: at each position, among the events all of whose past is
    #  already listed, one with the least place comes next)
    order = {S: 0}
    for p in parts[:-1]: order[p] = p + 1
    for e in range(N - 1):
        for e2 in range(e + 1, N):
            # avail: e2 has nothing of e .. e2-1 in its past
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
    def Bad(q, e1, e2):          # e1 < e2, both at q, incomparable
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
            return T if a == 0 else -v.exposed(a)
        def corr(v, a, b):
            return T if a == b else f.AND([v.ok(a), v.ok(b)])
        def EQ(v, l, x):
            return f.AND([v.seen(('E', x), m) for m in Q[l]])
        def cert(v, l, x, n):
            return f.AND([v.seen(('V', l, x, n), m) for m in Q[l]])
        def TR(v, l, x):
            return f.OR([f.AND([v.any(('V', l2, x, n2)), v.corr(l, l2)])
                         for l2 in learners for n2 in range(R)])
        def outrank(v, l, x, n):   # an observed vote for x above rank n, for a learner correlated with l
            return f.OR([f.AND([v.any(('V', l2, x, m)), v.corr(l, l2)])
                         for l2 in learners for m in range(n + 1, R)])
        def anyseq(v, lb):         # an observed event with this label by a voter not exposed in the view
            k = ('q', lb)
            if k not in v.c:
                v.c[k] = f.OR([f.AND([v.seen(lb, p), -v.exposed(p)]) for p in parts[:-1]])
            return v.c[k]
        def UoO(v, l, x, p=None):
            k = ('u', l, x, p if uoo == 'own' else None)
            if k not in v.c:
                cs = []
                for b in learners:
                    for n in range(R):
                        lb = ('V', b, 1 - x, n)
                        if uoo in ('all', 'drv'): c = v.any(lb)
                        elif uoo == 'seq': c = v.anyseq(lb)
                        else: c = v.seen(lb, p)
                        cs.append(f.OR([-c, -v.corr(b, l), v.outrank(l, x, n)]))
                v.c[k] = f.AND(cs)
            return v.c[k]
        def licence(v, p, l, x, n):  # the VoteNE condition for p casting Vote_n(l, x) at this view
            k = ('lic', p, l, x, n)
            if k not in v.c:
                v.c[k] = f.AND([f.OR([-v.seen(('V', l2, 1 - x, n), p), -v.corr(l, l2), v.outrank(l, x, n)])
                                for l2 in learners])
            return v.c[k]
        def trigger(v, l2, x):      # evidence that l2 has decided x
            if trig == 'vote': return v.any(('V', l2, x, R - 1))
            if trig == 'voteseq': return v.anyseq(('V', l2, x, R - 1))
            return v.cert(l2, x, R - 1)
        def hfpre(v, p, l, x, n):
            if p == C and l != 0:
                if hf == 'rank0' and n == 0: return v.seen(('V', l, x, 0), l)
                if hf == 'all': return v.seen(('V', l, x, n), l)
            return T

    past = [View([P[e][e2] for e2 in E]) for e in E]
    ALL = View([T for e in E])
    live = {p: f.new() for p in parts}
    f.add([-live[S]])
    FV = {}
    for p in parts[:-1]:
        inv = [f.new() for e in E]
        FV[p] = View(inv)
        for e in E:
            f.add([-pl[e][p], inv[e]])
            for e2 in range(e): f.add([-inv[e], -P[e][e2], inv[e2]])
            for p2 in parts[:-1]:
                f.add([-live[p], -live[p2], -pl[e][p2], inv[e]])
    did = {}
    def Did(p, lb):
        k = (p, lb)
        if k not in did: did[k] = f.OR([Have(e, lb, p) for e in E])
        return did[k]

    # ---- backward rules ----
    for e in E:
        V = past[e]
        for x in (0, 1):
            f.imp(lab[e][('E', x)], V.any(('P', x)))
            for p in parts[:-1]:
                f.add([-Have(e, ('E', x), p), -V.seen(('E', 1 - x), p)])
        for l in learners:
            for x in (0, 1):
                for n in range(R):
                    lb = ('V', l, x, n)
                    if n == 0: f.imp(lab[e][lb], f.OR([V.EQ(l, x), V.TR(l, x)]))
                    else: f.imp(lab[e][lb], V.cert(l, x, n - 1))
                    for p in parts[:-1]:
                        if members and p not in Q[l]: continue
                        h = Have(e, lb, p)
                        f.imp(h, V.hfpre(p, l, x, n))
                        for l2 in learners:           # VoteNE
                            if noswitch:
                                f.add([-h, -V.seen(('V', l2, 1 - x, n), p), -V.corr(l, l2)])
                            else:
                                f.add([-h, -V.seen(('V', l2, 1 - x, n), p), -V.corr(l, l2), V.outrank(l, x, n)])
    # observation-only tuples are of interest only for participants that end up live
    for e in E:
        for p in parts[:-1]:
            if not noop_any: f.add([-lab[e][('N',)], -pl[e][p], live[p]])
    # fuses are interchangeable: list the exposed ones first, then the live ones, then the rest
    for i in fuses[:-1]:
        f.add([-ALL.exposed(i + 1), ALL.exposed(i)])
        f.add([-live[i + 1], live[i], ALL.exposed(i)])
    # ---- redundant consequences of the backward rules, to help the solver ----
    # a vote for x has, in its past, an echo quorum for x of some learner
    for e in E:
        for x in (0, 1):
            seed = f.OR([past[e].EQ(l, x) for l in learners])
            for l in learners:
                for n in range(R):
                    f.imp(lab[e][('V', l, x, n)], seed)
                    # ... and votes of every lower rank, by every member of the learner's quorum
                    if n >= 2:
                        f.imp(lab[e][('V', l, x, n)], past[e].cert(l, x, n - 2))
    # ---- environment ----
    f.add([-ALL.exposed(C)])
    f.add([-ALL.exposed(q) for q in fuses])
    # ---- what a live member p of l's quorum is obliged to do at a tuple with view V ----
    def driver(p, V, l, x, C=None):   # a decision-rank vote for x (see --trig), for a learner l2 that p
        C = C or FV[p]                 # correlates with l at all its tuples (or, with --guard global, at the end)
        return f.OR([f.AND([C.corr(l, l2), V.trigger(l2, x)]) for l2 in learners])
    def obligation(p, V, l, x, n, G=None, C=None):
        """p must cast Vote_n(l, x): the certificate is seen at V, the side condition holds at G."""
        G = G or V
        if not oblige_all and p not in Q[l]: return F
        if uoo == 'drv':
            guard = f.OR([V.UoO(l, x, p), driver(p, V, l, x)])
            if n == 0: t = f.OR([f.AND([V.EQ(l, x), V.UoO(l, x, p)]), driver(p, V, l, x)])
            else: t = f.AND([V.cert(l, x, n - 1), guard])
            return f.AND([t, V.licence(p, l, x, n), V.hfpre(p, l, x, n)])
        u = G.UoO(l, x, p)
        if n == 0: t = f.OR([V.EQ(l, x), driver(p, V, l, x, C)])
        else: t = V.cert(l, x, n - 1)
        return f.AND([u, t, V.hfpre(p, l, x, n)])
    # where the side condition of a voting obligation is tested (--guard):
    #   event     at the tuple where the certificate is seen           (ThyHBB4C)
    #   terminal  at the participant's own last tuple, its final view  (participant-local)
    #   global    at the end of time, with every event in view         (HBB4.Stable)
    # Certificates, once seen, stay seen, so for 'terminal' and 'global' it is enough to look for
    # the certificate in the final view.
    def obligations_of(p):
        if guard == 'event':
            ts = [(pl[e][p], past[e], 'event %d' % e) for e in E] + [(T, FV[p], 'final view')]
            return [(c, V, name_, None, None) for c, V, name_ in ts]
        if guard == 'terminal':
            return [(T, FV[p], 'final view', None, None)]
        if guard == 'always':           # UoO at every tuple of p (not a proposed rule; for comparison)
            class Always:
                def UoO(v, l, x, q):
                    return f.AND([FV[p].UoO(l, x, q)] + [f.OR([-pl[e][p], past[e].UoO(l, x, q)]) for e in E])
            return [(T, FV[p], 'final view', Always(), None)]
        return [(T, FV[p], 'final view', ALL, ALL)]
    # ---- fairness ----
    for p in parts[:-1]:
        f.add([-live[p], -ALL.exposed(p)])
        echoed = f.OR([Did(p, ('E', x)) for x in (0, 1)])
        for e in list(E) + [None]:      # Echo! is unchanged by --guard
            cond, V = (pl[e][p], past[e]) if e is not None else (T, FV[p])
            f.add([-live[p], -cond, -f.OR([V.any(('P', 0)), V.any(('P', 1))]), echoed])
        for cond, V, _, Gs, Cs in obligations_of(p):   # (not G, C: C is the hub)
            g = f.AND([live[p], cond])
            for l in learners:
                for x in (0, 1):
                    for n in range(R):
                        f.add([-g, -obligation(p, V, l, x, n, Gs, Cs), Did(p, ('V', l, x, n))])
    # ---- do two obligations ever clash?  (a sequential participant obliged, at one tuple, to cast
    #      same-rank votes for different values for learners correlated there) ----
    clash = []; clashinfo = []
    for p in parts[:-1]:
        for cond, V, tname, Gs, Cs in obligations_of(p):
            def obl(l, x, n):
                return f.AND([cond, obligation(p, V, l, x, n, Gs, Cs)])
            for n in range(R):
                for l in learners:
                    for l2 in learners:
                        g = f.AND([-ALL.exposed(p), obl(l, 0, n), obl(l2, 1, n), V.corr(l, l2)])
                        clash.append(g)
                        clashinfo.append((g, '%s at %s: obliged to cast Vote_%d(%s,v) and Vote_%d(%s,w)' %
                                          (name(D, p), tname, n, lname(l), n, lname(l2)), V))
    # ---- violation ----
    def committed(m, l, x): return Did(m, ('V', l, x, R - 1))
    def deliverable(l, x): return f.AND([committed(m, l, x) for m in Q[l]])
    def qlive(l): return f.AND([live[m] for m in Q[l]])
    vs = []
    if 'agree' in viol:
        for a in learners:
            for b in learners:
                vs.append(f.AND([ALL.corr(a, b), deliverable(a, 0), deliverable(b, 1)]))
    if 'cascade' in viol:
        for a in learners:
            for b in learners:
                for x in (0, 1):
                    vs.append(f.AND([ALL.corr(a, b), deliverable(a, x), qlive(b), -deliverable(b, x)]))
    if 'happy' in viol:
        for x in (0, 1):
            only = f.AND([-ALL.any(('P', 1 - x))])
            obs = f.OR([f.AND([live[p], FV[p].any(('P', x))]) for p in parts[:-1]])
            for l in learners:
                vs.append(f.AND([only, obs, qlive(l), -deliverable(l, x)]))
    if 'clash' in viol:
        vs = clash
    if 'none' not in viol:
        f.add(vs)
    ctx = dict(f=f, pl=pl, lab=lab, P=P, live=live, FV=FV, labels=labels, parts=parts, D=D, R=R, N=N,
               Q=Q, ALL=ALL, past=past, deliverable=deliverable, committed=committed, Did=Did, qlive=qlive)
    ctx['clashinfo'] = clashinfo
    ctx['dl'] = {(l, x): deliverable(l, x) for l in learners for x in (0, 1)}
    ctx['ex'] = {q: ALL.exposed(q) for q in fuses}
    if extra: extra(ctx)
    return ctx

def name(D, p):
    return 'c' if p == 0 else ('s' if p == D + 1 else 'q%d' % p)
def lname(l): return 'L' if l == 0 else 'L%d' % l
def lbstr(lb):
    v = 'vw'
    if lb[0] == 'P': return 'Propose(%s)' % v[lb[1]]
    if lb[0] == 'E': return 'Echo(%s)' % v[lb[1]]
    if lb[0] == 'V': return 'Vote_%d(%s,%s)' % (lb[3], lname(lb[1]), v[lb[2]])
    return '-'

def show(ctx, model):
    val = lambda l: (model[abs(l) - 1] > 0) == (l > 0)
    D, N = ctx['D'], ctx['N']
    out = []
    for e in range(N):
        p = [q for q in ctx['parts'] if val(ctx['pl'][e][q])][0]
        lb = [x for x in ctx['labels'] if val(ctx['lab'][e][x])][0]
        past = [e2 for e2 in range(e) if val(ctx['P'][e][e2])]
        # show only the maximal elements of the past
        mx = [a for a in past if not any(val(ctx['P'][b][a]) for b in past if b > a)]
        if lb[0] == 'U': continue
        out.append('%2d %-3s %-16s sees %s' % (e, name(D, p), lbstr(lb), mx))
    out.append('live: ' + ' '.join(name(D, p) for p in ctx['parts'] if val(ctx['live'][p])))
    for p in ctx['parts'][:-1]:
        if val(ctx['live'][p]):
            fv = [e for e in range(N) if val(ctx['FV'][p].inv[e])]
            out.append('final view of %s: %s' % (name(D, p), fv))
    ex = [name(D, q) for q in range(1, D + 1) if val(ctx['ex'][q])]
    out.append('exposed at the end: ' + (' '.join(ex) or 'none'))
    dl = []
    for l in range(D + 1):
        for x in (0, 1):
            if val(ctx['dl'][(l, x)]): dl.append('%s:%s' % (lname(l), 'vw'[x]))
    out.append('deliverable: ' + ' '.join(dl))
    for g, msg, V in ctx.get('clashinfo', []):
        if abs(g) <= len(model) and val(g):
            out.append('CLASH ' + msg + '; view = %s' % [e for e in range(N) if abs(V.inv[e]) <= len(model) and val(V.inv[e])])
    return '\n'.join(out)

def solve(ctx, tmax=None, solver='cadical153'):
    from pysat.solvers import Solver
    f = ctx['f']
    s = Solver(name=solver, bootstrap_with=f.cl)
    t = time.time()
    r = s.solve()
    dt = time.time() - t
    m = s.get_model() if r else None
    s.delete()
    return r, m, dt

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('-D', type=int, default=2); ap.add_argument('-R', type=int, default=1)
    ap.add_argument('-N', type=int, default=12); ap.add_argument('--hf', default='none')
    ap.add_argument('--all-vote', action='store_true'); ap.add_argument('--viol', default='agree,happy,cascade')
    ap.add_argument('--noswitch', action='store_true')
    ap.add_argument('--uoo', default='all'); ap.add_argument('--trig', default='vote')
    ap.add_argument('--force', default='', help='e.g. "x1 x2 live0 live3 dl0v ndl3v nox3 w"')
    ap.add_argument('--solver', default='cadical153')
    ap.add_argument('--guard', default='event', choices=['event', 'terminal', 'global', 'always'])
    ap.add_argument('--all-oblige', action='store_true')
    a = ap.parse_args()
    t0 = time.time()
    def extra(ctx):
        f = ctx['f']
        for tok in a.force.split():
            if tok == 'w': f.add([ctx['lab'][1][('P', 1)]])
            elif tok == 'cw':          # the hub echoes w
                f.add([ctx['Did'](0, ('E', 1))])
            elif tok == 'allv':        # every fuse echoes v
                for q in range(1, ctx['D'] + 1): f.add([ctx['Did'](q, ('E', 0))])
            elif tok.startswith('noops'):   # at most k observation-only tuples
                k = int(tok[5:]); N_ = ctx['N']
                xs = [ctx['lab'][e][('N',)] for e in range(N_)]
                # sequential counter
                prev = [f.F] * (k + 1)
                for xv in xs:
                    cur = []
                    for j in range(k + 1):
                        cur.append(f.OR([prev[j], f.AND([xv, prev[j - 1] if j > 0 else f.T])]))
                    f.add([-xv, -prev[k]])
                    prev = cur
            elif tok.startswith('com'):     # comP,L,x : participant P cast the decision-rank vote (L, x)
                p_, l_, x_ = tok[3:].split(',')
                f.add([ctx['committed'](int(p_), int(l_), 'vw'.index(x_))])
            elif tok.startswith('unseen'):  # unseenP,Q : P's final view does not expose fuse Q
                p_, q_ = tok[6:].split(',')
                f.add([-ctx['FV'][int(p_)].exposed(int(q_))])
            elif tok.startswith('nox'): f.add([-ctx['ex'][int(tok[3:])]])
            elif tok.startswith('x'): f.add([ctx['ex'][int(tok[1:])]])
            elif tok.startswith('live'): f.add([ctx['live'][int(tok[4:])]])
            elif tok.startswith('dead'): f.add([-ctx['live'][int(tok[4:])]])
            elif tok.startswith('dl'): f.add([ctx['dl'][(int(tok[2:-1]), 'vw'.index(tok[-1]))]])
            elif tok.startswith('ndl'): f.add([-ctx['dl'][(int(tok[3:-1]), 'vw'.index(tok[-1]))]])
            else: raise SystemExit('bad token ' + tok)
    ctx = build(a.D, a.R, a.N, hf=a.hf, members=not a.all_vote, viol=tuple(a.viol.split(',')), noswitch=a.noswitch,
                uoo=a.uoo, trig=a.trig, extra=extra, guard=a.guard, oblige_all=a.all_oblige)
    f = ctx['f']
    print('D=%d R=%d N=%d hf=%s members=%s uoo=%s trig=%s guard=%s viol=%s: %d vars, %d clauses, built in %.1fs' %
          (a.D, a.R, a.N, a.hf, not a.all_vote, a.uoo, a.trig, a.guard, a.viol, f.n, len(f.cl), time.time() - t0), flush=True)
    r, m, dt = solve(ctx, solver=a.solver)
    print('SAT (violation found)' if r else 'UNSAT (no violation with %d events)' % a.N, 'in %.1fs' % dt)
    if r: print(show(ctx, m))
