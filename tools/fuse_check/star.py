"""Check the conflict lemma on the fuse topology: conflicting votes at ranks >= r, for learners
correlated in the view, need at least r+1 exposed fuses in the view.  (The whole history is a view.)"""
import sys, itertools
from enc import build, solve, show
D, R, N, r, hf = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
def extra(ctx):
    f = ctx['f']; ALL = ctx['ALL']; learners = range(D + 1)
    # conflicting votes at ranks >= r for learners correlated at the end
    cs = []
    for a in learners:
        for b in learners:
            for n in range(r, R):
                for k in range(r, R):
                    cs.append(f.AND([ALL.any(('V', a, 0, n)), ALL.any(('V', b, 1, k)), ALL.corr(a, b)]))
    f.add(cs)
    # at most r exposed fuses: every set of r+1 fuses has a non-exposed member
    for S in itertools.combinations(range(1, D + 1), r + 1):
        f.add([-ctx['ex'][q] for q in S])
ctx = build(D, R, N, hf=hf, viol=('none',), extra=extra, uoo='drv', trig='voteseq')
res, m, dt = solve(ctx)
print('D=%d R=%d N=%d r=%d hf=%s: %s in %.1fs' % (D, R, N, r, hf, 'COUNTEREXAMPLE' if res else 'holds (UNSAT)', dt), flush=True)
if res: print(show(ctx, m))
