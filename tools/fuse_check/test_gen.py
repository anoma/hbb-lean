"""Regressions for world identity and correlationSeq in the general checker."""
import unittest

from pysat.solvers import Solver

import gen
import cegar

TX = 'c=x.y; a1=f1.x.t; a2=f2.y.t; cc1=f1.y.s!f1; cc2=f2.x.s!f2'


class HistoryTests(unittest.TestCase):
    def satisfiable(self, ctx, trace):
        with Solver(name='glucose4', bootstrap_with=ctx['f'].cl) as solver:
            return solver.solve(assumptions=cegar.pins(ctx, trace))

    def test_world_identity(self):
        ctx = gen.build(gen.topo('a=f.g!f'), 2, 0, 3, viol=('none',), open_order=True)
        trace = dict(live=[], views={}, order=[], events=[
            ['S', ['P', 0], []], ['f', ['E', 0], [0]], ['f', ['E', 0], [0]]])
        self.assertFalse(self.satisfiable(ctx, trace))
        trace['events'][2][2] = [0, 1]
        self.assertTrue(self.satisfiable(ctx, trace))

    def test_environment_at_an_earlier_time(self):
        ctx = gen.build(gen.topo(TX), 2, 0, 7, viol=('none',), open_order=True)
        # The terminal history exposes f2 and s. Losing cc2 removes the
        # only still-correlated pair that would require s to be sequential.
        # An earlier view exposing only s violates that intersection rule.
        trace = dict(live=[], views={}, order=[], events=[
            ['S', ['P', 0], []], ['S', ['P', 1], []],
            ['f2', ['E', 0], [0]], ['f2', ['E', 1], [1]],
            ['s', ['E', 0], [0]], ['s', ['E', 1], [1]],
            ['x', ['E', 0], [0, 1, 4, 5]]])
        self.assertFalse(self.satisfiable(ctx, trace))
        trace['events'][-1][2] = list(range(6))
        self.assertTrue(self.satisfiable(ctx, trace))

    def test_direct_early_delivery_can_break_cascade(self):
        # All non-proposal events form one chain. The live participants see
        # every event except s's last vote. Every cc1 signer saw its echo quorum.
        live = ['x', 'y', 'f1']
        events = [
            ['S', ['P', 0], []], ['S', ['P', 1], []],
            ['f1', ['E', 0], [0, 1]], ['y', ['E', 0], list(range(3))],
            ['s', ['E', 0], list(range(4))],
            ['y', ['V', 'cc1', 0, 0], list(range(5))],
            ['x', ['V', 'cc1', 0, 0], list(range(6))],
            ['f1', ['V', 'cc1', 0, 0], list(range(7))],
            ['x', ['E', 1], list(range(8))],
            ['s', ['V', 'cc1', 0, 0], list(range(9))],
        ]
        trace = dict(events=events, live=live, views={p: list(range(9)) for p in live}, order=[])
        cases = [(False, ('none',), True), (False, ('cascade',), False),
                 (True, ('cascade',), True)]
        for direct_fast, violation, expected in cases:
            with self.subTest(direct_fast=direct_fast, violation=violation):
                ctx = gen.build(gen.topo(TX), 2, 1, 10, guard='uoo', trig='dec', members=False,
                                strict=True, budget=1, common=True, open_order=True,
                                viol=violation, direct_fast=direct_fast)
                self.assertEqual(self.satisfiable(ctx, trace), expected)


if __name__ == '__main__':
    unittest.main()
