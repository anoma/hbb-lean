#!/usr/bin/env python3
"""Realize the voting-order certificate with six participants and actual deliveries.

Check two observation layers against every live signer's actual event, known
event, and known learner quorum of an event. The check is pointwise in the
signer, which implies both Knowledge schemes for arbitrary outer learner lists.
"""
import argparse
import itertools
import json
from pathlib import Path

from check import CheckExecution, MEMBERS, QUORUMS, order_masks, orders_satisfying, require


def actual_proposals(trace):
    """Assign both input proposals to six-participant authors without introducing a fork."""
    events, live = trace['events'], set(trace['live'])
    visible = set(next(iter(trace['views'].values())))
    require([events[i][:2] for i in range(2)] == [['S', ['P', 0]], ['S', ['P', 1]]],
            'expected two initial external proposals')
    choices = []
    for i in range(2):
        choices.append([p for p in sorted(MEMBERS) if (p not in live or i in visible)
                        and all(i in past for author, _, past in events if p == author)])
    authors = next(((p, q) for p, q in itertools.product(*choices) if p != q), None)
    require(authors is not None, 'could not realize both input authors')
    return dict(trace, events=[[authors[i] if i < 2 else p, label, past]
                               for i, (p, label, past) in enumerate(events)])


def decisions(execution, view):
    return {(l, x) for l in QUORUMS for x in (0, 1)
            if execution.certificate(view, l, ('V', l, x, 0))}


def add_observations(prefix, execution):
    live = sorted(execution.live)
    view = set(next(iter(execution.views.values())))
    visible_decisions = decisions(execution, frozenset(view))
    sources = sorted(decisions(execution, execution.all))
    pair = next(((a, b, x) for a, x in sources for b, Q in QUORUMS.items()
                 if execution.correlated(execution.all, a, b) and set(Q) <= execution.live
                 and (b, x) not in visible_decisions), None)
    require(pair is not None, 'no implicit cascade failure')
    a, b, x = pair
    nonlive = sorted(MEMBERS - execution.live)
    require(nonlive, 'no nonlive author for the hidden source decision')
    events = list(prefix['events'])
    events.append([nonlive[0], ['D', a, x], sorted(execution.all)])
    for p in live:
        for l, y in sorted(visible_decisions):
            events.append([p, ['D', l, y], sorted(view)])
            view.add(len(events) - 1)
    for _ in range(2):
        past = sorted(view)
        layer = []
        for p in live:
            layer.append(len(events))
            events.append([p, ['N'], past])
        view.update(layer)
    last = {events[i][0]: i for i in layer}
    trace = dict(events=events, live=live, views={p: events[i][2] for p, i in last.items()})
    return trace, last, pair


def verify(expanded, prefix_length, last, pair, original):
    n = len(expanded['events'])
    e = CheckExecution(expanded, bound=n)
    require(all(w.author in MEMBERS for w in e.events), 'unexpected participant')
    require(not (e.exposed(e.all) & e.live), 'live global fork')
    require(len(e.exposed(e.all) & MEMBERS) <= 1, 'global exposure limit')
    e.environment(e.all)
    require(e.correlated(e.all, pair[0], pair[1]), 'source lost final correlation')
    for l in QUORUMS:
        rows, changes = [], []
        for view in [w.past for w in e.events] + [e.all]:
            row = frozenset(b for b in QUORUMS if e.correlated(view, l, b))
            require(all(row <= rows[j] for j in view), 'nonmonotone row')
            depth = max((changes[j] + int(row != rows[j]) for j in view), default=0)
            require(depth <= 1, 'more than one row change on a causal chain')
            rows.append(row)
            changes.append(depth)

    # The original prefix was already checked with the internalized authors.
    # Its SAT backward rules never depend on future worlds. Check the
    # prerequisites and all-time environment at each newly constructed world.
    for w in e.events[prefix_length:]:
        e.environment(w.past)
        if w.label[0] == 'D':
            _, l, x = w.label
            require(e.certificate(w.past, l, ('V', l, x, 0)), 'unjustified concrete delivery')
        else:
            require(w.label == ('N',) and w.author in e.live, 'unexpected extension event')
    a, b, x = pair
    require(any(w.label == ('D', a, x) for w in e.events), 'no actual source decision')
    require(set(QUORUMS[b]) <= e.live and
            all(w.label != ('D', b, x) for w in e.events if w.author in e.live),
            'no actual cascade violation')

    # Compare guards in the final live views. Their old votes, echoes, proposals
    # and exposed quorum participants must all be unchanged. Thus exactly the
    # same voting orders validate the backward rules and settle the terminal
    # vote obligations as in the internalized prefix.
    for p, i in last.items():
        terminal = e.events[i]
        require(terminal.author == p and terminal.label == ('N',), 'invalid terminal tuple')
        require(all(j == i or j in terminal.past for j, w in enumerate(e.events) if w.author == p),
                'terminal tuple misses an own world')
        visible = original.views[p]
        require(visible == terminal.past & original.all, 'old terminal view changed')
        require(e.exposed(terminal.past) == original.exposed(visible), 'terminal exposure changed')
        relevant = {(q, lb) for q, lb in e.labels(terminal.past) if lb[0] in ('P', 'E', 'V')}
        require(relevant == {(q, lb) for q, lb in original.labels(visible) if lb[0] in ('P', 'E', 'V')},
                'normal forward evidence changed')
        require(all((p, ('D', l, y)) in e.labels(e.all) for l, y in decisions(e, terminal.past)),
                'live participant missed a concrete enabled delivery')

    # Enumerate the nonrecursive KnowledgeBody grammar of ThyLive. A body
    # with any absent event atom cannot be true at a live world. For each
    # signer, the final observation of every live actor must see that SAME
    # signer satisfying every body it satisfied somewhere in the global run.
    bodies = []
    for w in e.events:
        facts = set()
        if w.label != ('N',):
            facts.add(('event', w.label))
        observed = {lb for _, lb in e.labels(w.past) if lb != ('N',)}
        for label in observed:
            facts.add(('known', label))
            for l in QUORUMS:
                if e.certificate(w.past, l, label):
                    facts.add(('quorum', l, label))
        bodies.append(facts)
    for q in e.live:
        ever = set().union(*(bodies[j] for j,w in enumerate(e.events) if w.author == q))
        for i in last.values():
            seen = set().union(*(bodies[j] for j in e.events[i].past if e.events[j].author == q))
            require(ever <= seen, 'restricted Knowledge body lacks a same-signer terminal witness')
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path, default=Path(__file__).with_name('counterexamples.jsonl'))
    parser.add_argument('--show', type=int, help='print the expanded trace with this one-based index')
    args = parser.parse_args()
    count, universe, masks = order_masks()
    covered, total, maximum = 0, 0, 0
    for total, line in enumerate(args.certificate.read_text().splitlines(), 1):
        trace = actual_proposals(json.loads(line))
        original = CheckExecution(trace)
        try:
            broken, excuses = original.check(external_proposals=False)
            expanded, last, pair = add_observations(trace, original)
            maximum = max(maximum, verify(expanded, len(original.events), last, pair, original))
            covered |= orders_satisfying(broken, excuses, universe, masks)
            if args.show == total:
                print(json.dumps(dict(expanded, source=pair[0], target=pair[1], value=pair[2]), indent=2))
        except ValueError as exc:
            raise SystemExit(f'trace {total}: {exc}') from exc
        finally:
            original.labels.cache_clear()
            original.exposed.cache_clear()
    require(covered == universe, 'incomplete order cover after expanding the executions')
    print(f'{total} six-participant executions with actual deliveries and restricted Knowledge '
          f'cover all {count} orders; at most {maximum} worlds after expansion.')


if __name__ == '__main__':
    main()
