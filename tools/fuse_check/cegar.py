#!/usr/bin/env python3
"""Is there a voting order under which the early-delivery rules of gen.py (--guard own --trig any)
have no violation with at most N events?  Counterexample-guided search over all orders.

A voting order is a set of edges (l, m, p): "in l, m casts Vote_n(l, x), n <= dr, only after p
has"; within each learner it must be a strict partial order.  The execution formula is built once
with one selector variable per edge and solved under assumptions.  A violating execution found for
the order R refutes every order R' that (i) has no edge the execution breaks and (ii) still excuses
every vote that R excused in it; the clause learnt is the negation of that.

Prints an order with no violation up to N events ("FOUND": evidence for that order, up to N), or
"UNSAT" when the counterexamples rule out every order: then each order has a violating execution
with at most N events, which is a refutation of every order in this model, not a bounded result.
--state FILE keeps the counterexamples between runs.
"""
import sys, time, itertools, json, os, argparse
import gen
from pysat.solvers import Solver

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--topo', required=True); ap.add_argument('-R', type=int, default=2)
    ap.add_argument('--dr', type=int, default=0); ap.add_argument('-N', type=int, default=16)
    ap.add_argument('--budget', type=int, default=None); ap.add_argument('--strict', action='store_true')
    ap.add_argument('--common-view', action='store_true')
    ap.add_argument('--max-seconds', type=int, default=3600); ap.add_argument('--state', default=None)
    a = ap.parse_args()
    spec, R, dr, N, budget, strict, state, maxsec = a.topo, a.R, a.dr, a.N, a.budget, a.strict, a.state, a.max_seconds
    tp = gen.TOPOS[spec]() if spec in gen.TOPOS else gen.topo(spec)
    ctx = gen.build(tp, R, dr, N, guard='own', trig='any', budget=budget, strict=strict, open_order=True,
                    common=a.common_view)
    mems = ctx['mem']; osel = ctx['osel']; edges = sorted(osel)
    inner = Solver(name='glucose4', bootstrap_with=ctx['f'].cl)
    idx = {e: i + 1 for i, e in enumerate(edges)}
    outer = Solver(name='glucose4')
    for l in mems:
        for a, b in itertools.permutations(mems[l], 2):
            outer.add_clause([-idx[(l, a, b)], -idx[(l, b, a)]])
        for a, b, c in itertools.permutations(mems[l], 3):
            outer.add_clause([-idx[(l, a, b)], -idx[(l, b, c)], idx[(l, a, c)]])
    nv = [len(edges)]; learnt = []
    def learn(broken, excuses):
        clause = [idx[tuple(b)] for b in broken]
        for U in excuses:
            nv[0] += 1; z = nv[0]
            for u in U: outer.add_clause([-z, -idx[tuple(u)]])
            clause.append(z)
        outer.add_clause(clause)
    if state and os.path.exists(state):
        learnt = json.load(open(state))
        for b, x in learnt: learn(b, x)
        print('resumed with %d counterexamples' % len(learnt), flush=True)
    t0 = time.time(); it = 0
    while time.time() - t0 < maxsec:
        if not outer.solve():
            print('UNSAT: every voting order has a violation with at most %d events '
                  '(%d counterexamples)' % (N, len(learnt))); break
        m = outer.get_model(); rel = [e for e in edges if m[idx[e] - 1] > 0]
        t1 = time.time()
        r = inner.solve(assumptions=[osel[e] if e in rel else -osel[e] for e in edges])
        dt = time.time() - t1
        desc = ','.join('%s:%s<%s' % e for e in rel) or '-'
        if not r:
            print('FOUND after %d counterexamples: no violation up to %d events with\n  %s'
                  % (len(learnt), N, desc)); break
        model = inner.get_model()
        val = lambda x: (model[abs(x) - 1] > 0) == (x > 0)
        ev = []
        for e in range(N):
            p = [q for q in ctx['parts'] if val(ctx['pl'][e][q])][0]
            lb = [x for x in ctx['labels'] if val(ctx['lab'][e][x])][0]
            past = set(e2 for e2 in range(e) if val(ctx['P'][e][e2]))
            ev.append((p, lb, past))
        broken = set()
        for e, (p, lb, past) in enumerate(ev):
            if lb[0] != 'V' or lb[3] > dr: continue
            l = lb[1]
            for q in mems[l]:
                if q != p and not any(ev[e2][0] == q and ev[e2][1] == lb for e2 in past):
                    broken.add((l, p, q))
        excuses = []
        for (p, l, x, n, due, done) in ctx['obl']:
            if n > dr or not val(due) or val(done): continue
            fv = [e for e in range(N) if val(ctx['FV'][p].inv[e])]
            lb = ('V', l, x, n)
            excuses.append([(l, p, q) for q in mems[l] if q != p and
                            not any(ev[e][0] == q and ev[e][1] == lb for e in fv)])
        broken = sorted(broken)
        learn(broken, excuses); learnt.append([broken, excuses]); it += 1
        print('%4d  %-64s violated (%.1fs)' % (len(learnt), desc[:64], dt), flush=True)
    else:
        print('stopped after %.0fs with %d counterexamples' % (time.time() - t0, len(learnt)))
    if state: json.dump(learnt, open(state, 'w'))

main()
