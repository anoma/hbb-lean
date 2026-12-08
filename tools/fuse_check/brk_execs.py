"""Executions written out by hand for brk.py (--prefix NAME, --exact NAME)."""
V, W = 0, 1
def F(l, x, i): return ('F', l, x, i)
def S(l, x, j): return ('S', l, x, j)
def R(x): return ('R', x)
def E(x): return ('E', x)
def P(x): return ('P', x)

# Three fuses, budget two, two direct rounds.  q1 shows v to the fuses and w to the hub.
_F3 = [('S', P(V), []), ('S', P(W), []), ('q1', E(V), [0]), ('q1', E(W), [1]), ('q2', E(V), [0]), ('q3', E(V), [0]),
       ('c', E(W), [1]),
       ('c', F('L1', W, 1), [3, 6]), ('q1', F('L1', W, 1), [3, 6]), ('c', F('L1', W, 2), [7, 8]),   # 7 8 9
       ('q2', R(W), [4, 9])]                                                                       # 10
EXECS = {
    # L is delivered v on the fast path with the help of q1 and of q2, which has also promised w
    'f3-fast': dict(topo='fuse3', events=_F3 + [
        ('q1', F('L', V, 1), [2, 4, 5]), ('q3', F('L', V, 1), [2, 4, 5]), ('q2', F('L', V, 1), [2, 4, 5]),    # 11 12 13
        ('q3', F('L', V, 2), [11, 12, 13]), ('q1', F('L', V, 2), [11, 12, 13]), ('q2', F('L', V, 2), [11, 12, 13])]),
    # the same, but only q3's second-round vote is on the table: is L delivered or not?
    'f3-lone': dict(topo='fuse3', events=_F3 + [
        ('q1', F('L', V, 1), [2, 4, 5]), ('q3', F('L', V, 1), [2, 4, 5]), ('q2', F('L', V, 1), [2, 4, 5]),
        ('q3', F('L', V, 2), [11, 12, 13])]),
    # L2 is delivered w on the recovery path (one round), on promises copied from L1, which leaves
    'f3-slow1': dict(topo='fuse3', events=_F3 + [
        ('c', R(W), [9]), ('c', S('L2', W, 1), [10, 11]), ('q2', S('L2', W, 1), [10, 11])]),
    # the same with two recovery rounds
    'f3-slow2': dict(topo='fuse3', events=_F3 + [
        ('c', R(W), [9]), ('c', S('L2', W, 1), [10, 11]), ('q2', S('L2', W, 1), [10, 11]),
        ('c', S('L2', W, 2), [12, 13]), ('q2', S('L2', W, 2), [12, 13])]),
}

# One row-changing fuse f and one participant g that can be exposed without changing a row.
TGA = "a=f.pab.pac.g; b=pab.pbc; c=pac.pbc; cc=f.pbc!f"      # g in a
TGB = "a=f.pab.pac; b=pab.pbc.g; c=pac.pbc; cc=f.pbc!f"      # g in b
EXECS.update({
    # g promises w in view of everybody and casts its direct vote for (a, v) on another branch:
    # a is delivered v on the fast path
    'tga-fast': dict(topo=TGA, events=[
        ('S', P(V), []), ('S', P(W), []), ('f', E(W), [1]), ('pbc', E(W), [1]), ('pbc', F('cc', W, 1), [2, 3]),
        ('pab', E(V), [0]), ('pac', E(V), [0]), ('g', E(V), [0]), ('f', E(V), [0]),
        ('g', R(W), [7, 4]),                                                                  #  9
        ('pab', F('a', V, 1), [5, 6, 7, 8]), ('pac', F('a', V, 1), [5, 6, 7, 8]),
        ('f', F('a', V, 1), [5, 6, 7, 8]), ('g', F('a', V, 1), [5, 6, 7, 8])]),
    # b is delivered v on the recovery path (one round) with g's vote on a hidden branch; in view of
    # everybody g then promises w.  Checked as it stands, with pac and pbc live.
    'tgb-slow': dict(topo=TGB, live=['pac', 'pbc'], events=[
        ('S', P(V), []), ('S', P(W), []), ('f', E(V), [0]), ('f', E(W), [1]),
        ('pbc', E(V), [0]), ('pab', E(W), [1]), ('pac', E(W), [1]),
        ('pbc', F('cc', V, 1), [2, 4]),                                                       #  7
        ('pbc', R(V), [7]), ('pab', R(V), [5, 7]), ('g', R(V), [7]),                          #  8  9 10
        ('pab', S('b', V, 1), [8, 9, 10]), ('pbc', S('b', V, 1), [8, 9, 10]), ('g', S('b', V, 1), [8, 9, 10]),
        ('pac', F('a', W, 1), [3, 5, 6]),                                                     # 14
        ('g', R(W), [10, 14])]),                                                              # 15
    # the first 13 events of it: the promises and the first-round recovery votes of pab and pbc
    'tgb-pre': dict(topo=TGB, events=[
        ('S', P(V), []), ('S', P(W), []), ('f', E(V), [0]), ('f', E(W), [1]),
        ('pbc', E(V), [0]), ('pab', E(W), [1]), ('pac', E(W), [1]),
        ('pbc', F('cc', V, 1), [2, 4]),
        ('pbc', R(V), [7]), ('pab', R(V), [5, 7]), ('g', R(V), [7]),
        ('pab', S('b', V, 1), [8, 9, 10]), ('pbc', S('b', V, 1), [8, 9, 10]),
        ('pac', F('a', W, 1), [3, 5, 6])]),
})

# the prefixes of br.py, with D(l, x) read as F_1(l, x) and T(l, x) as S_1(l, x)
try:
    import br as _br
    def _conv(lb):
        if lb[0] == 'D': return ('F', lb[1], lb[2], 1)
        if lb[0] == 'T': return ('S', lb[1], lb[2], 1)
        return lb
    for _k, _x in _br.EXECS.items():
        EXECS.setdefault(_k, dict(topo=_x['topo'], events=[(p, _conv(lb), pre) for (p, lb, pre) in _x['events']]))
except ImportError:
    pass

# Threshold systems.  TH0: one learner, any three of four acceptors, one of which may be exposed.
# TH1: the same learner M, and two learners du = {z, c1, c2}, dy = {z, c3, c4}; exposing z removes
# dy, after which c3 or c4 may be exposed without changing a row.
TH0 = "M=3@c1,c2,c3,c4"
TH1 = "M=3@c1,c2,c3,c4; du=z.c1.c2; dy=z.c3.c4!z"
_T1 = [('S', P(V), []), ('S', P(W), []), ('z', E(V), [0]), ('z', E(W), [1])]
EXECS.update({
    # z shows v to c1, c2 and w to c3, c4: du and dy get echo quorums for different values, and
    # everybody promises what it saw
    'th1-anchors': dict(topo=TH1, events=_T1 + [
        ('c1', E(V), [0]), ('c2', E(V), [0]), ('c3', E(W), [1]), ('c4', E(W), [1]),
        ('c1', F('du', V, 1), [2, 4, 5]), ('c3', F('dy', W, 1), [3, 6, 7]),          #  8  9
        ('c4', R(W), [7, 9]), ('c3', R(W), [9]), ('c2', R(V), [5, 8]), ('c1', R(V), [8])]),
    # once z is exposed c3 echoes both values; M is delivered v on the fast path by c1, c2, c3
    'th1-fastM': dict(topo=TH1, events=_T1 + [
        ('c1', E(V), [0]), ('c2', E(V), [0]), ('c4', E(W), [1]),
        ('c3', E(V), [2, 3]), ('c3', E(W), [2, 3]),                                  #  7  8
        ('c1', F('M', V, 1), [4, 5, 7]), ('c2', F('M', V, 1), [4, 5, 7]), ('c3', F('M', V, 1), [4, 5, 7]),
        ('c4', F('dy', W, 1), [3, 6, 8])]),
    # before anybody sees z's other echo, all four acceptors promise w, copied from dy, and cast
    # their first-round recovery votes for (M, w)
    'th1-slowM': dict(topo=TH1, events=[
        ('S', P(V), []), ('S', P(W), []), ('z', E(W), [1]), ('c3', E(W), [1]), ('c4', E(W), [1]),
        ('c1', E(V), [0]), ('c2', E(V), [0]),
        ('c3', F('dy', W, 1), [2, 3, 4]),                                            #  7
        ('c1', R(W), [5, 7]), ('c2', R(W), [6, 7]), ('c3', R(W), [7]), ('c4', R(W), [4, 7]),
        ('c1', S('M', W, 1), [8, 9, 10, 11]), ('c2', S('M', W, 1), [8, 9, 10, 11]),
        ('c3', S('M', W, 1), [8, 9, 10, 11]), ('c4', S('M', W, 1), [8, 9, 10, 11])]),
    # TH0: M is delivered v on the fast path by c1, c2 and c4, and c3 has echoed w
    'th0-fast': dict(topo=TH0, events=[
        ('S', P(V), []), ('S', P(W), []), ('c1', E(V), [0]), ('c2', E(V), [0]), ('c4', E(V), [0]), ('c3', E(W), [1]),
        ('c1', F('M', V, 1), [2, 3, 4]), ('c2', F('M', V, 1), [2, 3, 4]), ('c4', F('M', V, 1), [2, 3, 4])]),
})
