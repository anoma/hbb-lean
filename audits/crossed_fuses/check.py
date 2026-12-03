#!/usr/bin/env python3
"""Replay finite T_X cascade counterexamples and enumerate every static voting order.

Uses only Python's standard library. No SAT clauses, solver, stored coverage
claims, or generating orders are inputs to the proof of coverage.
"""
import argparse
import itertools
import json
from dataclasses import dataclass
from functools import lru_cache
from math import prod
from pathlib import Path

QUORUMS = {
    'c': ('x', 'y'),
    'a1': ('f1', 'x', 't'),
    'a2': ('f2', 'y', 't'),
    'cc1': ('f1', 'y', 's'),
    'cc2': ('f2', 'x', 's'),
}
FUSES = {'cc1': 'f1', 'cc2': 'f2'}
MEMBERS = frozenset(itertools.chain.from_iterable(QUORUMS.values()))


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


@dataclass(frozen=True)
class Event:
    author: str
    label: tuple
    past: frozenset


def local_orders(learner, quorum):
    edges = [(learner, p, q) for p, q in itertools.permutations(quorum, 2)]
    for count in range(len(edges) + 1):
        for chosen in itertools.combinations(edges, count):
            rel = set(chosen)
            if any((learner, q, p) in rel for _, p, q in rel):
                continue
            if all((learner, p, r) in rel for _, p, q in rel
                   for _, middle, r in rel if q == middle):
                yield rel


def order_masks():
    """Bit i denotes order i in the Cartesian product of the local strict orders."""
    local = {l: list(local_orders(l, Q)) for l, Q in QUORUMS.items()}
    sizes = [len(group) for group in local.values()]
    count = prod(sizes)
    universe = (1 << count) - 1
    masks = {}
    for i, (learner, group) in enumerate(local.items()):
        stride = prod(sizes[i + 1:])
        period = len(group) * stride
        block = (1 << stride) - 1
        repeat = universe // ((1 << period) - 1)
        for p, q in itertools.permutations(QUORUMS[learner], 2):
            edge = (learner, p, q)
            pattern = sum(block << (j * stride) for j, order in enumerate(group) if edge in order)
            masks[edge] = pattern * repeat
    return count, universe, masks


class CheckExecution:
    def __init__(self, trace, bound=17):
        events = []
        for i, (p, label, predecessors) in enumerate(trace['events']):
            past = frozenset(predecessors)
            require(all(type(j) is int and 0 <= j < i for j in past), 'invalid predecessor')
            require(all(events[j].past <= past for j in past), 'past lacks a predecessor')
            world = Event(p, tuple(label), past)
            require(world not in events, 'repeated (author, label, strict past) world')
            events.append(world)
        require(1 <= len(events) <= bound, 'event bound')
        self.events = tuple(events)
        self.all = frozenset(range(len(events)))
        self.live = set(trace['live'])
        require(self.live <= MEMBERS, 'invalid live participant')
        require(set(trace['views']) == self.live, 'incorrect set of final views')
        self.views = {p: frozenset(view) for p, view in trace['views'].items()}

    @lru_cache(maxsize=None)
    def labels(self, view):
        return frozenset((self.events[i].author, self.events[i].label) for i in view)

    @lru_cache(maxsize=None)
    def exposed(self, view):
        # Worlds have distinct identities. For i < j only i can be in j's past.
        return frozenset(self.events[i].author for i, j in itertools.combinations(sorted(view), 2)
                         if self.events[i].author == self.events[j].author and i not in self.events[j].past)

    def correlated(self, view, a, b):
        return (a == b or
                (FUSES.get(a) not in self.exposed(view) and FUSES.get(b) not in self.exposed(view)))

    def environment(self, view):
        for a, qa in QUORUMS.items():
            for b, qb in QUORUMS.items():
                if self.correlated(view, a, b):
                    require(set(qa).intersection(qb).difference(self.exposed(view)),
                            f'no sequential intersection of {a} and {b}')

    def certificate(self, view, learner, label):
        return all((p, label) in self.labels(view) for p in QUORUMS[learner])

    def votes(self, view):
        for p, label in self.labels(view):
            if label[0] == 'V':
                yield (p, *label[1:])

    def source(self, view, l, x, rank):
        if rank == 1:
            return self.certificate(view, l, ('V', l, x, 0))
        return (self.certificate(view, l, ('E', x)) or
                any(y == x and self.correlated(view, l, b) for _, b, y, _ in self.votes(view)))

    def compatible(self, view, p, l, x, rank):
        conflicts = any(q == p and n == rank and y != x and self.correlated(view, l, b)
                        for q, b, y, n in self.votes(view))
        return (not conflicts or
                any(n > rank and y == x and self.correlated(view, l, b)
                    for _, b, y, n in self.votes(view)))

    def missing_predecessors(self, view, p, l, x):
        return {(l, p, q) for q in QUORUMS[l] if q != p and (q, ('V', l, x, 0)) not in self.labels(view)}

    def check(self, external_proposals=True):
        require(len(MEMBERS & self.exposed(self.all)) <= 1, 'more than one exposed quorum participant')
        require(not self.live.intersection(self.exposed(self.all)), 'live participant equivocated')
        self.environment(self.all)
        proposers = []
        broken = set()
        for event in self.events:
            p, label, past = event.author, event.label, event.past
            self.environment(past)
            match label:
                case ('P', x) if x in (0, 1):
                    require((p == 'S' if external_proposals else p in MEMBERS) and not past,
                            'invalid proposal')
                    proposers.append(x)
                case ('E', x) if x in (0, 1):
                    require(p in MEMBERS and any(lb == ('P', x) for _, lb in self.labels(past)),
                            'echo lacks proposal')
                    require((p, ('E', 1 - x)) not in self.labels(past), 'incompatible echo')
                case ('V', l, x, n) if l in QUORUMS and x in (0, 1) and n in (0, 1):
                    require(p in QUORUMS[l], 'nonmember voted')
                    require(self.source(past, l, x, n), 'vote lacks source')
                    require(self.compatible(past, p, l, x, n), 'own-vote guard fails')
                    if n == 0:
                        broken.update(self.missing_predecessors(past, p, l, x))
                case ('N',):
                    require(p in self.live, 'null observation by a nonlive participant')
                case _:
                    raise ValueError(f'invalid event {event}')
        require(sorted(proposers) == [0, 1], 'the supplied certificate requires both proposals')
        require(len(set(self.views.values())) == 1, 'missing nonempty common live view')
        visible = next(iter(self.views.values()))
        require(visible <= self.all, 'view refers to an absent world')
        self.environment(visible)
        require(all(self.events[i].past <= visible for i in visible), 'view not downward-closed')
        require(all(i in visible for i, event in enumerate(self.events) if event.author in self.live),
                'live event hidden from a live participant')
        # An unperformed otherwise-owed decision vote needs at least one missing
        # predecessor selected by the order. Recovery votes have no order guard.
        excuses = []
        for p in self.live:
            if any(label[0] == 'P' for _, label in self.labels(visible)):
                require(any((p, ('E', x)) in self.labels(self.all) for x in (0, 1)), 'echo owed')
            for l, quorum in QUORUMS.items():
                if p not in quorum:
                    continue
                for x, n in itertools.product((0, 1), repeat=2):
                    if ((p, ('V', l, x, n)) in self.labels(self.all) or
                            not self.source(visible, l, x, n) or
                            not self.compatible(visible, p, l, x, n)):
                        continue
                    require(n == 0, 'recovery vote owed')
                    candidates = self.missing_predecessors(visible, p, l, x)
                    require(candidates, 'decision vote owed regardless of order')
                    excuses.append(candidates)
        violation = any(self.correlated(self.all, a, b) and set(Q) <= self.live and
                        self.certificate(self.all, a, ('V', a, x, 0)) and
                        not self.certificate(visible, b, ('V', b, x, 0))
                        for a in QUORUMS for b, Q in QUORUMS.items() for x in (0, 1))
        require(violation, 'no cascade-termination violation')
        return broken, excuses


def cover(trace, universe, masks):
    execution = CheckExecution(trace)
    try:
        broken, excuses = execution.check()
    finally:
        execution.labels.cache_clear()
        execution.exposed.cache_clear()
    return orders_satisfying(broken, excuses, universe, masks)


def orders_satisfying(broken, excuses, universe, masks):
    valid = universe
    for edge in broken:
        valid &= ~masks[edge]
    for candidates in excuses:
        with_excuse = 0
        for edge in candidates:
            with_excuse |= masks[edge]
        valid &= with_excuse
    require(valid != 0, 'trace does not refute a strict order')
    return valid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', nargs='?', type=Path,
                        default=Path(__file__).with_name('counterexamples.jsonl'))
    parser.add_argument('--cegar-state', type=Path, help='export all traces and one valid order per trace for CEGAR SAT replay')
    args = parser.parse_args()
    count, universe, masks = order_masks()
    covered = 0
    total = 0
    maximum = 0
    exported = []
    for i, line in enumerate(args.certificate.read_text().splitlines(), 1):
        try:
            trace = json.loads(line)
            valid = cover(trace, universe, masks)
            covered |= valid
            if args.cegar_state:
                first = valid & -valid
                exported.append(dict(trace, order=[e for e, mask in masks.items() if first & mask]))
            total += 1
            maximum = max(maximum, len(trace['events']))
        except (ValueError, KeyError, IndexError, TypeError) as exc:
            raise SystemExit(f'trace {i}: {exc}') from exc
    print(f'{total} cascade counterexamples with at most {maximum} events '
          f'cover {covered.bit_count()} of {count} static orders.')
    require(covered == universe, 'incomplete cover')
    if args.cegar_state:
        learners = {l: dict(Qs=[list(q)], fuses=[FUSES[l]] if l in FUSES else [], row=True)
                    for l, q in QUORUMS.items()}
        parts = list(dict.fromkeys(itertools.chain.from_iterable(QUORUMS.values())))
        config = dict(topology=dict(parts=parts, learners=learners),
                      ranks=2, delivery_rank=0, bound=17, budget=1, strict=True, common_view=True)
        with args.cegar_state.open('x') as output:
            json.dump(dict(version=1, config=config, traces=exported), output, separators=(',', ':'))


if __name__ == '__main__':
    main()
