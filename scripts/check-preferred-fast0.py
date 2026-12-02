#!/usr/bin/env python3
"""Check a positive-budget counterexample to preferred fast0 plus ordinary HBB4.

Fast0(x) is a distinct event atom.  In protocol rules it supplies both Echo(x)
and Vote_0(L,x), requires a proposal, and is forbidden after any own echo.
It obeys the same VoteNE rule as Vote_0(L,x).  Knowledge schemata are checked
on literal atoms, not on these two derived protocol predicates.
"""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys


source = Path(__file__).with_name("check-hub-follows.py")
spec = importlib.util.spec_from_file_location("hub_countermodel_checker", source)
assert spec is not None and spec.loader is not None
m = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = m
spec.loader.exec_module(m)
m.DECISION_RANK = 2
literal_observed = m.observed
quorum_voter_guard = m.voter_guard
QUORUM_VOTERS = False


def as_vote(atom):
    if atom is not None and atom.kind in {"vote", "fast0"}:
        return m.vote(atom.learner, atom.value, atom.rank)
    return None


def echo_value(atom):
    return atom.value if atom is not None and atom.kind in {"echo", "fast0"} else None


def observed(past, atom, participant=None):
    for index in past:
        event = m.EVENTS[index]
        if participant is not None and event.participant != participant:
            continue
        if event.atom == atom:
            return True
        if event.atom is not None and event.atom.kind == "fast0":
            if atom == m.echo(m.X) or atom == m.vote(m.L, m.X, 0):
                return True
    return False


def uoo(past, learner, value):
    votes = [v for index in past if (v := as_vote(m.EVENTS[index].atom)) is not None]
    return all(any(other.value == value and other.rank > atom.rank and
                   m.correlation(past, learner, other.learner) for other in votes)
               for atom in votes if atom.value != value and
               m.correlation(past, learner, atom.learner))


m.observed = observed
m.uoo = uoo


def build_trace():
    m.add("propose_x", 3, m.propose(m.X))
    m.add("propose_h", m.HUB, m.propose(m.H))
    for fuse in sorted(m.FUSES):
        m.add(f"fast0_{fuse}", fuse, m.Atom("fast0", m.L, m.X, 0), "propose_x")
    m.add("echo_h_1", 1, m.echo(m.H), "propose_h")
    m.add("echo_h_hub", m.HUB, m.echo(m.H), "propose_h")
    m.add("side1_h0_fuse", 1, m.vote(1, m.H, 0), "echo_h_1", "echo_h_hub")
    m.add("side1_h0_hub", m.HUB, m.vote(1, m.H, 0), "side1_h0_fuse", "echo_h_hub")
    for rank in (1, 2):
        m.add(f"side1_h{rank}_fuse", 1, m.vote(1, m.H, rank),
              f"side1_h{rank - 1}_fuse", f"side1_h{rank - 1}_hub")
        m.add(f"side1_h{rank}_hub", m.HUB, m.vote(1, m.H, rank),
              f"side1_h{rank}_fuse", f"side1_h{rank - 1}_hub")
    m.add("side2_h0_fuse", 2, m.vote(2, m.H, 0), "fast0_2", "side1_h1_fuse")
    m.add("side2_h0_hub", m.HUB, m.vote(2, m.H, 0), "side2_h0_fuse", "side1_h2_hub")
    for rank in (1, 2):
        m.add(f"side2_h{rank}_fuse", 2, m.vote(2, m.H, rank),
              f"side2_h{rank - 1}_fuse", f"side2_h{rank - 1}_hub")
        m.add(f"side2_h{rank}_hub", m.HUB, m.vote(2, m.H, rank),
              f"side2_h{rank}_fuse", f"side2_h{rank - 1}_hub")
    for fuse in sorted(m.FUSES):
        m.add(f"central_x1_{fuse}", fuse, m.vote(m.L, m.X, 1), "fast0_1", "fast0_2", "fast0_3")
    m.add("central_h0_1", 1, m.vote(m.L, m.H, 0), "side1_h1_fuse")
    m.add("central_h0_2", 2, m.vote(m.L, m.H, 0), "side2_h2_fuse")
    m.add("central_h0_3", 3, m.vote(m.L, m.H, 0), "central_x1_3", "side2_h2_fuse")
    for rank in (1, 2):
        for fuse in sorted(m.FUSES):
            m.add(f"central_h{rank}_{fuse}", fuse, m.vote(m.L, m.H, rank),
                  *(f"central_h{rank - 1}_{p}" for p in sorted(m.FUSES)))
    m.add("central_delivery_h", 1, m.deliver(m.L, m.H), "central_h2_1", "central_h2_2", "central_h2_3")
    m.add("orphan_central_x2", 1, m.vote(m.L, m.X, 2), "central_x1_1", "central_x1_2", "central_x1_3")
    m.append_global("observe_both_hub", m.HUB, None)
    m.append_global("observe_both_3", 3, None)
    for rank in (0, 1, 2):
        m.append_global(f"independent_h{rank}_hub", m.HUB, m.vote(4, m.H, rank))
    if not QUORUM_VOTERS:
        for learner in (1, 2, 4):
            for rank in (0, 1, 2):
                m.append_global(f"outside_vote_{learner}_{rank}_3", 3, m.vote(learner, m.H, rank))
    for learner in (1, 2, m.L, 4):
        for participant in sorted(m.LIVE):
            m.append_global(f"delivery_{learner}_{participant}", participant, m.deliver(learner, m.H))
    for sweep in (1, 2):
        for participant in sorted(m.LIVE):
            m.append_global(f"knowledge_{sweep}_{participant}", participant, None)


def check_backward():
    for event in m.EVENTS:
        atom, past, participant = event.atom, event.past, event.participant
        if atom is None or atom.kind == "propose":
            continue
        context = f"Backward rule failed at {event.name}"
        if atom.kind in {"echo", "fast0"}:
            m.require(observed(past, m.propose(atom.value)), f"{context}: echo/fast proposal")
            previous_echoes = [echo_value(m.EVENTS[i].atom) for i in past
                               if m.EVENTS[i].participant == participant and
                               echo_value(m.EVENTS[i].atom) is not None]
            m.require(all(value == atom.value for value in previous_echoes), f"{context}: EchoNE")
            if atom.kind == "fast0":
                m.require(not previous_echoes, f"{context}: fast0 must precede every own echo")
                m.require(atom == m.Atom("fast0", m.L, m.X, 0), f"{context}: wrong fast value/learner")
                m.require(participant in m.FUSES, f"{context}: fast0 must be by a fuse")
        current_vote = as_vote(atom)
        if current_vote is not None:
            m.require(m.voter_guard(participant, past, atom.learner, atom.value, atom.rank),
                      f"{context}: membership or hub-follow guard")
            if atom.kind != "fast0":
                if atom.rank == 0:
                    seeded = m.certificate(past, atom.learner, m.echo(atom.value)) or any(
                        (old := as_vote(m.EVENTS[i].atom)) is not None and old.value == atom.value and
                        m.correlation(past, atom.learner, old.learner) for i in past)
                    m.require(seeded, f"{context}: Vote0?")
                else:
                    m.require(m.certificate(past, atom.learner,
                                            m.vote(atom.learner, atom.value, atom.rank - 1)),
                              f"{context}: VoteN?")
            for i in past:
                previous = m.EVENTS[i]
                old = as_vote(previous.atom)
                if (previous.participant == participant and old is not None and
                    old.rank == atom.rank and old.value != atom.value and
                    m.correlation(past, atom.learner, old.learner)):
                    m.require(any((witness := as_vote(m.EVENTS[j].atom)) is not None and
                                  witness.value == atom.value and witness.rank > atom.rank and
                                  m.correlation(past, atom.learner, witness.learner) for j in past),
                              f"{context}: VoteNE")
        elif atom.kind == "deliver":
            m.require(m.certificate(past, atom.learner, m.vote(atom.learner, atom.value, 2)),
                      f"{context}: DeliverSlow?")
        elif atom.kind == "deliver_fast":
            m.require(m.sequential_echoes(past, atom.value), f"{context}: DeliverFast?")
        elif atom.kind != "echo":
            raise AssertionError(f"Unexpected event kind: {atom.kind}")


def check_thy_live():
    # KnowledgeBody is a grammar of literal atoms. The protocol's two fast0
    # readings are derived predicates and are not aliases in the signature.
    m.observed = literal_observed
    try:
        return m.check_thy_live()
    finally:
        m.observed = observed


def check_cascade_failure():
    full = m.final_history()
    m.require(m.correlation(full, m.L, 3), "L and L3 are not finally correlated")
    m.require(m.base(3) <= m.LIVE, "L3 has no live quorum")
    m.require(observed(full, m.deliver(m.L, m.H)), "No central normal-value delivery")
    m.require(all(not observed(full, m.deliver(3, m.H), p) for p in m.LIVE),
              "L3 already delivered the normal value")
    m.require(not any((atom := as_vote(event.atom)) is not None and atom.learner == 3
                      for event in m.EVENTS), "Unexpected L3 vote")
    m.require(not uoo(full, 3, m.X) and not uoo(full, 3, m.H), "Final UoO is not blocked")


def check_fast0_forward():
    """Even obliging fast0 when its live fuse first observes x is satisfied."""
    full = m.final_history()
    count = 0
    for event in m.EVENTS:
        if (event.participant in m.LIVE & m.FUSES and
            observed(event.past, m.propose(m.X)) and
            not any(m.EVENTS[i].participant == event.participant and
                    echo_value(m.EVENTS[i].atom) is not None for i in event.past)):
            count += 1
            m.require(literal_observed(full, m.Atom("fast0", m.L, m.X, 0), event.participant),
                      "Enabled preferred fast0 obligation is not discharged")
    return count


def load_fixture(path):
    data = json.loads(Path(path).read_text())
    for index, record in enumerate(data["trace"]):
        m.require(record["index"] == index, "Fixture event indices must be consecutive")
        atom = None if record["atom"] is None else m.Atom(**record["atom"])
        event = m.Event(record["name"], record["participant"], atom, frozenset(record["past"]))
        m.require(event.participant in m.PARTICIPANTS, "Unknown participant")
        m.require(event.name not in m.NAMES, "Duplicate event name")
        m.require(not any((e.participant, e.atom, e.past) == (event.participant, event.atom, event.past)
                          for e in m.EVENTS), "Duplicate event triple")
        if atom is not None:
            m.require(atom.value in m.VALUES, "Unknown payload value")
            if atom.kind in {"vote", "fast0", "deliver", "deliver_fast"}:
                m.require(atom.learner in m.LEARNERS, "Unknown learner")
            if atom.kind in {"vote", "fast0"}:
                m.require(atom.rank >= 0, "Negative rank")
        m.NAMES[event.name] = index
        m.EVENTS.append(event)


def main():
    global QUORUM_VOTERS
    if "--fixture" in sys.argv:
        position = sys.argv.index("--fixture")
        m.require(position + 1 < len(sys.argv), "--fixture needs a JSON path")
        QUORUM_VOTERS = json.loads(Path(sys.argv[position + 1]).read_text())["quorum_voters"]
        load_fixture(sys.argv[position + 1])
    else:
        QUORUM_VOTERS = "--quorum-voters" in sys.argv
        build_trace()
    m.voter_guard = quorum_voter_guard if QUORUM_VOTERS else lambda *arguments: True
    m.check_history()
    check_backward()
    depths = m.check_environment()
    historical = m.check_forward(stable=False)
    stable = m.check_forward(stable=True)
    knowledge = check_thy_live()
    fast_obligations = check_fast0_forward()
    check_cascade_failure()
    result = {
        "status": "verified preferred-fast0 cascade counterexample",
        "events": len(m.EVENTS), "fuses": 3, "decision_rank": 2,
        "environment_budget": 2, "realized_depths": depths,
        "quorum_voters": QUORUM_VOTERS,
        "live_participants": sorted(m.LIVE), "preferred_value": m.X,
        "historical_forward_obligations_checked": historical,
        "stable_forward_obligations_checked": stable,
        "knowledge_obligations_checked": knowledge,
        "fast0_forward_obligations_checked": fast_obligations,
        "missing_delivery": {"learner": 3, "value": m.H, "participants": sorted(m.LIVE)},
    }
    if "--trace" in sys.argv:
        result["trace"] = [
            {"index": i, "name": event.name, "participant": event.participant,
             "atom": None if event.atom is None else event.atom.__dict__, "past": sorted(event.past)}
            for i, event in enumerate(m.EVENTS)]
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
