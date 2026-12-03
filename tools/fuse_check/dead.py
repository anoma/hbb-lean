"""Is there a fair execution of the HBB4C rules (budget 1, two fuses) in which the live fuse q2 (fuses are listed exposed-first, so the Byzantine one is q1)
(a) has an observation tuple at which it sees an echo quorum for (L, v) and no votes at all
    (so Vote0E! obliges it to cast Vote_0(L, v)), and
(b) casts Vote_0(L, w)?
If not, then an execution in which q1 has done (a) and (b) -- which the backward rules allow -- has
no fair completion with q1 live.

Usage: dead.py N seq|fair [event|terminal|global] [-v]
The third argument says where the side condition of a voting obligation is tested (see enc.py);
with 'terminal' or 'global' the stale obligation lapses and a fair execution exists."""
import sys
from enc import build, solve, show
N = int(sys.argv[1]); mode = sys.argv[2]
guard = sys.argv[3] if len(sys.argv) > 3 and not sys.argv[3].startswith('-') else 'event'
def extra(ctx):
    f = ctx['f']; past = ctx['past']; lab = ctx['lab']; pl = ctx['pl']
    labels = ctx['labels']
    votes = [lb for lb in labels if lb[0] == 'V']
    f.add([ctx['Did'](2, ('V', 0, 1, 0))])                  # (b)
    taus = []
    for e in range(N):
        novotes = f.AND([-past[e].any(lb) for lb in votes])
        taus.append(f.AND([pl[e][2], lab[e][('N',)], past[e].EQ(0, 0), novotes]))
    f.add(taus)                                             # (a)
    if mode == 'fair': f.add([ctx['live'][2]])
    else: f.add([-ctx['ex'][2]])                            # merely sequential
# HBB4C: anyone may vote, no hub rule, UoO over all observed votes, transfer from any decision-rank vote
def go():
    ctx = build(2, 2, N, hf='none', members=False, uoo='all', trig='vote', viol=('none',), extra=extra, noop_any=(mode != 'fair'), guard=guard, oblige_all=True)
    if mode != 'fair':
        # drop the "observation tuples only for live participants" normal form by declaring q1 live-free:
        pass
    return ctx
ctx = go()
r, m, dt = solve(ctx)
print('N=%d %s guard=%s: %s in %.1fs' % (N, mode, guard, 'SAT' if r else 'UNSAT', dt), flush=True)
if r and '-v' in sys.argv: print(show(ctx, m))
