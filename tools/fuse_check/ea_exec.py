#!/usr/bin/env python3
"""Check one given execution against the EA rules of ea.py: is it a fair execution, and does it
violate a guarantee?  The execution is a list of (place, label, direct predecessors); the causal
past is the transitive closure.  Used for executions too long for the search (ea.py --help).

Usage: ea_exec.py NAME      (executions are defined below)
"""
import sys
import gen, ea
from pysat.solvers import Solver

TX = "c=x.y; a1=f1.x.t; a2=f2.y.t; cc1=f1.y.s!f1; cc2=f2.x.s!f2"
V, W = 0, 1
# Two lone decisive votes on T_X, and two participants that commit to different values in epoch 1.
RACE = dict(topo=TX, live=['x', 'y'], viol=('cascade',), events=[
    ('S',  ('P', V), []),                    #  0
    ('S',  ('P', W), []),                    #  1
    ('f2', ('E', V), [0]),                   #  2  f2 shows v to x and s ...
    ('f2', ('E', W), [1]),                   #  3  ... and w to y and t
    ('x',  ('E', V), [0]),                   #  4
    ('s',  ('E', V), [0]),                   #  5
    ('y',  ('E', W), [1]),                   #  6
    ('t',  ('E', W), [1]),                   #  7
    ('x',  ('D', 'cc2', V), [2, 4, 5]),      #  8  cc2 has an echo quorum for v
    ('f1', ('S', 'a1', V), [8]),             #  9  promises copied from cc2, which will leave the row
    ('x',  ('S', 'a1', V), [8]),             # 10
    ('t',  ('S', 'a1', V), [7, 8]),          # 11  from now on t can never cast D(a2, w)
    ('x',  ('T', 'a1', V), [9, 10, 11]),     # 12  a lone decisive vote for v
    ('y',  ('D', 'a2', W), [3, 6, 7]),       # 13  a lone decisive vote for w (dead, but y cannot see that)
    ('y',  ('N',), [13, 8]),                 # 14  y sees both echoes of f2: epoch 1
    ('f1', ('E', V), [9, 3]),                # 15  f1 in epoch 1
    ('s',  ('D', 'cc2', V), [5, 2, 4, 3]),   # 16  s in epoch 1
    ('y',  ('S', 'cc1', W), [14, 15, 16]),   # 17  cc1 follows y's vote for w ...
    ('f1', ('S', 'cc1', W), [15, 14, 16]),   # 18
    ('s',  ('S', 'cc1', W), [16, 14, 15]),   # 19
    ('y',  ('T', 'cc1', W), [17, 18, 19]),   # 20
    ('f1', ('T', 'cc1', W), [18, 17, 19]),   # 21
    ('s',  ('T', 'cc1', W), [19, 17, 18]),   # 22  ... and delivers w
    ('x',  ('S', 'c', V), [12, 14]),         # 23  meanwhile x, seeing its own lone vote, commits c to v
    ('y',  ('S', 'c', W), [20, 21, 22, 23]), # 24  c = {x, y} can never deliver w
])
EXECS = {'race': RACE}

def main():
    X = EXECS[sys.argv[1]]
    opts = tuple(sys.argv[2].split(',')) if len(sys.argv) > 2 else ()
    ev = X['events']; N = len(ev)
    tp = gen.topo(X['topo'])
    ctx = ea.build(tp, N, viol=X['viol'], opts=('nonorm',) + opts)
    f = ctx['f']
    past = []
    for e, (p, lb, pre) in enumerate(ev):
        s = set()
        for q in pre: s |= {q} | past[q]
        past.append(s)
    assum = []
    for e, (p, lb, pre) in enumerate(ev):
        assum += [ctx['pl'][e][p], ctx['lab'][e][lb]]
        for e2 in range(e): assum.append(ctx['P'][e][e2] if e2 in past[e] else -ctx['P'][e][e2])
    for p in ctx['real']:
        assum.append(ctx['live'][p] if p in X['live'] else -ctx['live'][p])
    s = Solver(name='glucose4', bootstrap_with=f.cl)
    if s.solve(assumptions=assum):
        print('This is a fair execution of the rules, within the environment, and it violates %s.' % '/'.join(X['viol']))
        print(ea.show(ctx, s.get_model()))
    else:
        core = set(s.get_core())
        print('Not accepted.  Assumptions in the conflict:')
        for e, (p, lb, pre) in enumerate(ev):
            if ctx['pl'][e][p] in core or ctx['lab'][e][lb] in core: print('  event', e, p, ea.lbstr(lb))
            for e2 in range(e):
                l = ctx['P'][e][e2] if e2 in past[e] else -ctx['P'][e][e2]
                if l in core: print('  past of %d %s %d' % (e, 'contains' if l > 0 else 'lacks', e2))
        for p in ctx['real']:
            l = ctx['live'][p] if p in X['live'] else -ctx['live'][p]
            if l in core: print('  live' if l > 0 else '  not live', p)

main()
