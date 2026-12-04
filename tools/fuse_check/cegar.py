#!/usr/bin/env python3
"""Search static voting orders for the early-delivery candidate of gen.py.

Each learner's order is irreflexive and transitive. A trace refutes every
order respecting its past dependencies for performed votes and providing
a missing predecessor for each otherwise-owed, unperformed vote.

FOUND means no violation was found up to the event bound for the specified
order. UNSAT means every order has a finite violating trace in this checker.
--state FILE retains the complete counterexamples across runs, including
their orders, labels, causal pasts, live set and live views. On resume every
trace is checked against the current formula before it can eliminate an order.
"""
import argparse
import itertools
import json
import os
import time

from pysat.solvers import Solver

import gen


def project(ctx, model, order):
    def value(literal):
        return (model[abs(literal) - 1] > 0) == (literal > 0)

    live = [p for p in ctx['real'] if value(ctx['live'][p])]
    events = []
    for i in range(ctx['N']):
        p = next(p for p in ctx['parts'] if value(ctx['pl'][i][p]))
        label = next(lb for lb in ctx['labels'] if value(ctx['lab'][i][lb]))
        if label == ('U',):
            break
        past = [j for j in range(i) if value(ctx['P'][i][j])]
        events.append([p, label, past])
    views = {p: [i for i in range(len(events)) if value(ctx['FV'][p].inv[i])]
             for p in live}
    return dict(events=events, live=live, views=views, order=order)


def pins(ctx, trace):
    """Pin every genuine world, its past, the live set and views, and every order edge."""
    events = trace['events']
    if len(events) > ctx['N']:
        raise ValueError('trace exceeds the event bound')
    order = {tuple(edge) for edge in trace['order']}
    assumptions = [var if edge in order else -var for edge, var in ctx['osel'].items()]
    for i in range(ctx['N']):
        if i >= len(events):
            assumptions.append(ctx['lab'][i][('U',)])
            continue
        p, label, past = events[i]
        assumptions.extend((ctx['pl'][i][p], ctx['lab'][i][tuple(label)]))
        assumptions.extend(ctx['P'][i][j] if j in past else -ctx['P'][i][j] for j in range(i))
    for p in ctx['real']:
        if p in trace['live']:
            assumptions.append(ctx['live'][p])
            view = set(trace['views'][p])
            assumptions.extend(lit if i in view else -lit
                               for i, lit in enumerate(ctx['FV'][p].inv) if i < len(events))
        else:
            assumptions.append(-ctx['live'][p])
    return assumptions


def exclusions(ctx, trace, model, dr):
    """Class of orders refuted by this execution, independent of its generating order."""
    events = trace['events']

    def absent(p, label, view):
        l = label[1]
        seen = {events[i][0] for i in view if tuple(events[i][1]) == label}
        return [(l, p, q) for q in ctx['mem'][l] if q != p and q not in seen]

    def value(literal):
        return (model[abs(literal) - 1] > 0) == (literal > 0)

    broken = set()
    for p, label, past in events:
        if label[0] == 'V' and label[3] <= dr:
            broken.update(absent(p, tuple(label), past))
    excuses = []
    for p, l, x, n, due, done in ctx['obl']:
        if n <= dr and value(due) and not value(done):
            excuses.append(absent(p, ('V', l, x, n), trace['views'][p]))
    return broken, excuses


def search(args):
    spec = args.topo
    topology = gen.TOPOS[spec]() if spec in gen.TOPOS else gen.topo(spec)
    ctx = gen.build(topology, args.R, args.dr, args.N, guard='own', trig='any',
                    budget=args.budget, strict=args.strict, open_order=True,
                    common=args.common_view)
    config = dict(topology=topology, ranks=args.R, delivery_rank=args.dr, bound=args.N,
                  budget=args.budget, strict=args.strict, common_view=args.common_view)
    edges = sorted(ctx['osel'])
    index = {edge: i + 1 for i, edge in enumerate(edges)}
    records = []
    with Solver(name='glucose4', bootstrap_with=ctx['f'].cl) as inner, Solver(name='glucose4') as outer:
        for l, members in ctx['mem'].items():
            for a, b in itertools.permutations(members, 2):
                outer.add_clause([-index[l, a, b], -index[l, b, a]])
            for a, b, c in itertools.permutations(members, 3):
                outer.add_clause([-index[l, a, b], -index[l, b, c], index[l, a, c]])
        last_variable = len(edges)

        def learn(trace, model):
            nonlocal last_variable
            broken, excuses = exclusions(ctx, trace, model, args.dr)
            clause = [index[edge] for edge in sorted(broken)]
            for alternatives in excuses:
                last_variable += 1
                for edge in alternatives:
                    outer.add_clause([-last_variable, -index[edge]])
                clause.append(last_variable)
            outer.add_clause(clause)
            records.append(trace)

        if args.state and os.path.exists(args.state):
            with open(args.state) as stream:
                state = json.load(stream)
            if not isinstance(state, dict) or state.get('version') != 1 or state.get('config') != config:
                raise ValueError('incompatible state; use a new file for this configuration')
            for i, trace in enumerate(state['traces']):
                if not inner.solve(assumptions=pins(ctx, trace)):
                    raise ValueError('invalid stored counterexample %d' % (i + 1))
                model = inner.get_model()
                order = [e for e in edges if model[ctx['osel'][e] - 1] > 0]
                learn(project(ctx, model, order), model)
            print('resumed with %d checked counterexamples' % len(records), flush=True)

        start = time.time()
        while time.time() - start < args.max_seconds:
            if not outer.solve():
                print('UNSAT: every voting order has a violation with at most %d events '
                      '(%d counterexamples)' % (args.N, len(records)))
                break
            outer_model = outer.get_model()
            order = [e for e in edges if outer_model[index[e] - 1] > 0]
            order_set = set(order)
            assumptions = [var if e in order_set else -var for e, var in ctx['osel'].items()]
            tick = time.time()
            found = inner.solve(assumptions=assumptions)
            desc = ','.join('%s:%s<%s' % e for e in order) or '-'
            if not found:
                print('FOUND after %d counterexamples: no violation up to %d events with\n  %s'
                      % (len(records), args.N, desc))
                break
            model = inner.get_model()
            learn(project(ctx, model, order), model)
            print('%4d  %-64s violated (%.1fs)' % (len(records), desc[:64], time.time() - tick),
                  flush=True)
        else:
            print('stopped after %.0fs with %d counterexamples' % (time.time() - start, len(records)))

    if args.state:
        temporary = args.state + '.tmp'
        with open(temporary, 'w') as stream:
            json.dump(dict(version=1, config=config, traces=records), stream, separators=(',', ':'))
        os.replace(temporary, args.state)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--topo', required=True)
    parser.add_argument('-R', type=int, default=2)
    parser.add_argument('--dr', type=int, default=0)
    parser.add_argument('-N', type=int, default=16)
    parser.add_argument('--budget', type=int)
    parser.add_argument('--strict', action='store_true')
    parser.add_argument('--common-view', action='store_true')
    parser.add_argument('--max-seconds', type=int, default=3600)
    parser.add_argument('--state')
    search(parser.parse_args())
