#!/usr/bin/env python3
"""Regression check: complete the old hub-follows countermodel with own guards.

This checks one concrete recovery, not universal correctness. Voting obligations
are tested at each live participant's latest actual event, use exact local
VoteNE admissibility, climb through B = r + 1, and impose hub following only at
ranks through the delivery threshold r.
"""

from __future__ import annotations

import importlib.util
from itertools import product
import json
from pathlib import Path
import sys


source = Path(__file__).with_name("check-hub-follows.py")
spec = importlib.util.spec_from_file_location("own_guard_base_checker", source)
assert spec is not None and spec.loader is not None
m = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = m
spec.loader.exec_module(m)
DELIVERY_RANK = m.DECISION_RANK
RECOVERY_RANK = DELIVERY_RANK + 1


def voter_guard(participant, past, learner, value, rank):
    if participant not in m.base(learner):
        return False
    if participant == m.HUB and learner in m.FUSES and rank <= DELIVERY_RANK:
        return m.observed(past, m.vote(learner, value, rank), learner)
    return True


m.voter_guard = voter_guard


def own_compatible(participant, past, learner, value, rank):
    for index in past:
        event, atom = m.EVENTS[index], m.EVENTS[index].atom
        if (event.participant != participant or atom is None or atom.kind != "vote" or
            atom.rank != rank or atom.value == value or
            not m.correlation(past, learner, atom.learner)):
            continue
        if not any((higher := m.EVENTS[j].atom) is not None and higher.kind == "vote" and
                   higher.value == value and higher.rank > rank and
                   m.correlation(past, learner, higher.learner) for j in past):
            return False
    return True


def zero_seed(past, learner, value):
    return m.certificate(past, learner, m.echo(value)) or any(
        (atom := m.EVENTS[index].atom) is not None and atom.kind == "vote" and
        atom.value == value and m.correlation(past, learner, atom.learner)
        for index in past)


def load_trace(path):
    data = json.loads(Path(path).read_text())
    for index, record in enumerate(data["trace"]):
        m.require(record["index"] == index, "Fixture indices must be consecutive")
        atom = None if record["atom"] is None else m.Atom(**record["atom"])
        event = m.Event(record["name"], record["participant"], atom, frozenset(record["past"]))
        m.require(event.participant in m.PARTICIPANTS, "Unknown participant")
        m.require(event.name not in m.NAMES, "Duplicate event name")
        m.require(not any((e.participant, e.atom, e.past) == (event.participant, event.atom, event.past)
                          for e in m.EVENTS), "Duplicate event triple")
        if atom is not None:
            m.require(atom.kind in {"propose", "echo", "vote", "deliver"},
                      "Forbidden event constructor")
            m.require(atom.value in m.VALUES, "Unknown payload")
            if atom.kind in {"vote", "deliver"}:
                m.require(atom.learner in m.LEARNERS, "Unknown learner")
            else:
                m.require(atom.learner == -1, "Malformed unary event")
            if atom.kind == "vote":
                m.require(atom.rank >= 0, "Negative rank")
            else:
                m.require(atom.rank == -1, "Rank field on a non-vote")
        m.NAMES[event.name] = index
        m.EVENTS.append(event)


def complete_countermodel():
    initial = source.parent.parent / "audits" / "hub_follows" / "counterexample.json"
    load_trace(initial)
    actions = 0
    while True:
        full = m.final_history()
        action = None
        for participant, learner, value, rank in product((3, m.HUB), m.LEARNERS, m.VALUES,
                                                        range(RECOVERY_RANK + 1)):
            atom = m.vote(learner, value, rank)
            if (m.observed(full, atom, participant) or
                not voter_guard(participant, full, learner, value, rank) or
                not own_compatible(participant, full, learner, value, rank)):
                continue
            enabled = zero_seed(full, learner, value) if rank == 0 else m.certificate(
                full, learner, m.vote(learner, value, rank - 1))
            if enabled:
                action = (participant, atom)
                break
        if action is None:
            for participant, learner, value in product((3, m.HUB), m.LEARNERS, m.VALUES):
                atom = m.deliver(learner, value)
                if (not m.observed(full, atom, participant) and
                    m.certificate(full, learner, m.vote(learner, value, DELIVERY_RANK))):
                    action = (participant, atom)
                    break
        if action is None:
            break
        participant, atom = action
        actions += 1
        m.require(actions <= 200, "Finite action bound exceeded")
        m.append_global(f"own_recovery_{actions}", participant, atom)
    for sweep, participant in product((1, 2), sorted(m.LIVE)):
        m.append_global(f"own_knowledge_{sweep}_{participant}", participant, None)
    return actions


def check_terminal_forward():
    full = m.final_history()
    count = 0
    for participant in m.LIVE:
        own = [i for i in full if m.EVENTS[i].participant == participant]
        m.require(bool(own), "A live participant has no actual event")
        latest = max(own)
        m.require(all(i == latest or i in m.EVENTS[latest].past for i in own),
                  "Chosen terminal event is not causally latest")
        m.require(m.EVENTS[latest].atom is None, "Terminal world must be null")
        past = m.EVENTS[latest].past
        if any(m.observed(past, m.propose(value)) for value in m.VALUES):
            count += 1
            m.require(any(m.observed(full, m.echo(value), participant) for value in m.VALUES),
                      "Unfulfilled terminal echo obligation")
        for learner, value, rank in product(m.LEARNERS, m.VALUES, range(RECOVERY_RANK + 1)):
            if (not voter_guard(participant, past, learner, value, rank) or
                not own_compatible(participant, past, learner, value, rank)):
                continue
            enabled = zero_seed(past, learner, value) if rank == 0 else m.certificate(
                past, learner, m.vote(learner, value, rank - 1))
            if enabled:
                count += 1
                m.require(m.observed(full, m.vote(learner, value, rank), participant),
                          f"Unfulfilled terminal vote: {participant}, {learner}, {value}, {rank}")
        for learner, value in product(m.LEARNERS, m.VALUES):
            if m.certificate(past, learner, m.vote(learner, value, DELIVERY_RANK)):
                count += 1
                m.require(m.observed(full, m.deliver(learner, value), participant),
                          "Unfulfilled terminal slow delivery")
    return count


def main():
    actions = None
    if "--fixture" in sys.argv:
        position = sys.argv.index("--fixture")
        m.require(position + 1 < len(sys.argv), "--fixture needs a JSON path")
        load_trace(sys.argv[position + 1])
    else:
        actions = complete_countermodel()
    m.check_history()
    m.check_backward()
    depths = m.check_environment()
    obligations = check_terminal_forward()
    knowledge = m.check_thy_live()
    full = m.final_history()
    m.require(all(m.observed(full, m.deliver(3, m.X), p) for p in m.LIVE),
              "The old missing cascade was not discharged")
    result = {
        "status": "verified single-model own-compatible recovery regression",
        "universal_correctness_claim": False,
        "events": len(m.EVENTS), "delivery_rank": DELIVERY_RANK, "recovery_rank": RECOVERY_RANK,
        "realized_depths": depths, "terminal_forward_obligations_checked": obligations,
        "knowledge_obligations_checked": knowledge,
        "recovered_delivery": {"learner": 3, "value": m.X, "participants": sorted(m.LIVE)},
    }
    if actions is not None:
        result["added_actions"] = actions
    if "--trace" in sys.argv:
        result["trace"] = [
            {"index": i, "name": event.name, "participant": event.participant,
             "atom": None if event.atom is None else event.atom.__dict__, "past": sorted(event.past)}
            for i, event in enumerate(m.EVENTS)]
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
