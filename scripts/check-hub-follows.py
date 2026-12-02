#!/usr/bin/env python3
"""Exhaustively check one finite counterexample to the hub-follows candidate.

This is a concrete certificate checker, not a search.  It checks every event,
every participant/learner/value, all relevant ranks, both the historical and
the repaired final-UoO forward guards, and the complete restricted ThyLive
schemata on a finite principal-quorum topology.  The reduction from arbitrary
outer learner lists and arbitrary event atoms is explained in check_thy_live.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, product
import json
from pathlib import Path
import sys


PARTICIPANTS = tuple(range(4))
HUB = 0
FUSES = frozenset({1, 2, 3})
LEARNERS = tuple(range(5))
VALUES = tuple(range(5))
LIVE = frozenset({HUB, 3})
DECISION_RANK = 1
ENVIRONMENT_BUDGET = 2
X = 0
H = 1
L = 0


@dataclass(frozen=True)
class Atom:
    kind: str
    learner: int = -1
    value: int = -1
    rank: int = -1


@dataclass(frozen=True)
class Event:
    name: str
    participant: int
    atom: Atom | None
    past: frozenset[int]


EVENTS: list[Event] = []
NAMES: dict[str, int] = {}


def require(condition: bool, explanation: str) -> None:
    if not condition:
        raise AssertionError(explanation)


def add(name: str, participant: int, atom: Atom | None, *parents: str) -> None:
    require(name not in NAMES, f"Duplicate event name: {name}")
    past: set[int] = set()
    for parent in parents:
        index = NAMES[parent]
        past.add(index)
        past.update(EVENTS[index].past)
    event = Event(name, participant, atom, frozenset(past))
    require(not any((e.participant, e.atom, e.past) ==
                    (event.participant, event.atom, event.past) for e in EVENTS),
            f"Duplicate event triple: {name}")
    NAMES[name] = len(EVENTS)
    EVENTS.append(event)


def append_global(name: str, participant: int, atom: Atom | None) -> None:
    add(name, participant, atom, *(event.name for event in EVENTS))


def propose(value: int) -> Atom:
    return Atom("propose", value=value)


def echo(value: int) -> Atom:
    return Atom("echo", value=value)


def vote(learner: int, value: int, rank: int) -> Atom:
    return Atom("vote", learner, value, rank)


def deliver(learner: int, value: int) -> Atom:
    return Atom("deliver", learner, value)


def base(learner: int) -> frozenset[int]:
    if learner == L:
        return FUSES
    if learner in FUSES:
        return frozenset({HUB, learner})
    return frozenset({HUB})


def sequential(participant: int, past: frozenset[int]) -> bool:
    own = [i for i in past if EVENTS[i].participant == participant]
    return all(i in EVENTS[j].past or j in EVENTS[i].past
               for i, j in combinations(own, 2))


def correlation(past: frozenset[int], first: int, second: int) -> bool:
    def intact(learner: int) -> bool:
        return learner == L or (learner in FUSES and sequential(learner, past))
    return first == second or (intact(first) and intact(second))


def observed(past: frozenset[int], atom: Atom, participant: int | None = None) -> bool:
    return any(EVENTS[i].atom == atom and
               (participant is None or EVENTS[i].participant == participant)
               for i in past)


def certificate(past: frozenset[int], learner: int, atom: Atom) -> bool:
    return all(observed(past, atom, participant) for participant in base(learner))


def uoo(past: frozenset[int], learner: int, value: int) -> bool:
    votes = [EVENTS[i].atom for i in past
             if EVENTS[i].atom is not None and EVENTS[i].atom.kind == "vote"]
    return all(
        any(other.value == value and other.rank > atom.rank and
            correlation(past, learner, other.learner) for other in votes)
        for atom in votes
        if atom.value != value and correlation(past, learner, atom.learner)
    )


def voter_guard(participant: int, past: frozenset[int], learner: int,
                value: int, rank: int) -> bool:
    if participant not in base(learner):
        return False
    if participant == HUB and learner in FUSES:
        return observed(past, vote(learner, value, rank), learner)
    return True


def sequential_echoes(past: frozenset[int], value: int) -> bool:
    return all(not sequential(p, past) or observed(past, echo(value), p)
               for p in PARTICIPANTS)


def build_trace() -> None:
    add("propose_x", 3, propose(X))
    add("propose_h", HUB, propose(H))
    for fuse in sorted(FUSES):
        add(f"echo_x_{fuse}", fuse, echo(X), "propose_x")
    add("echo_h_1", 1, echo(H), "propose_h")
    add("echo_h_hub", HUB, echo(H), "propose_h")
    add("side1_h0", 1, vote(1, H, 0), "echo_h_1", "echo_h_hub")
    add("central_h0_1", 1, vote(L, H, 0), "side1_h0")
    add("central_h0_2", 2, vote(L, H, 0), "side1_h0")
    add("central_h0_3", 3, vote(L, H, 0), "side1_h0", "echo_x_3")
    add("orphan_central_h1", 1, vote(L, H, 1),
        "central_h0_1", "central_h0_2", "central_h0_3")
    all_x_echoes = tuple(f"echo_x_{fuse}" for fuse in sorted(FUSES))
    add("central_x0_1", 1, vote(L, X, 0), *all_x_echoes)
    add("central_x0_2", 2, vote(L, X, 0), *all_x_echoes)
    add("side2_x0_fuse", 2, vote(2, X, 0), "central_x0_2")
    add("side2_x0_hub", HUB, vote(2, X, 0), "side2_x0_fuse", "echo_h_hub")
    add("side2_x1_fuse", 2, vote(2, X, 1), "side2_x0_fuse", "side2_x0_hub")
    add("side2_x1_hub", HUB, vote(2, X, 1), "side2_x1_fuse", "side2_x0_hub")
    add("central_x0_3", 3, vote(L, X, 0), "central_h0_3", "side2_x1_fuse")
    all_x_zero = tuple(f"central_x0_{fuse}" for fuse in sorted(FUSES))
    for fuse in sorted(FUSES):
        add(f"central_x1_{fuse}", fuse, vote(L, X, 1), *all_x_zero)
    add("central_delivery_x", 1, deliver(L, X),
        *(f"central_x1_{fuse}" for fuse in sorted(FUSES)))

    # Both live participants now learn the two rank-one central values together.
    append_global("observe_both_hub", HUB, None)
    append_global("observe_both_3", 3, None)

    # Discharge every remaining obligation of the live participants.  L1 and
    # L2 are disconnected from L and L3; learner 4 was always independent.
    append_global("side1_h0_hub", HUB, vote(1, H, 0))
    append_global("independent_h0_hub", HUB, vote(4, H, 0))
    append_global("independent_h1_hub", HUB, vote(4, H, 1))
    for learner, value in ((2, X), (L, X), (4, H)):
        for participant in sorted(LIVE):
            append_global(f"delivery_{learner}_{participant}", participant,
                          deliver(learner, value))

    # Two full-information null sweeps witness every restricted ThyLive body.
    for sweep in (1, 2):
        for participant in sorted(LIVE):
            append_global(f"knowledge_{sweep}_{participant}", participant, None)


def check_history() -> None:
    for index, event in enumerate(EVENTS):
        require(all(i < index for i in event.past), f"Non-well-founded past: {event.name}")
        require(all(EVENTS[i].past <= event.past for i in event.past),
                f"Nontransitive past: {event.name}")


def check_backward() -> None:
    for event in EVENTS:
        atom, past, participant = event.atom, event.past, event.participant
        if atom is None or atom.kind == "propose":
            continue
        context = f"Backward rule failed at {event.name}"
        if atom.kind == "echo":
            require(observed(past, propose(atom.value)), f"{context}: Echo?")
            require(all(EVENTS[i].atom.value == atom.value for i in past
                        if EVENTS[i].participant == participant and EVENTS[i].atom is not None
                        and EVENTS[i].atom.kind == "echo"), f"{context}: EchoNE")
        elif atom.kind == "vote":
            require(voter_guard(participant, past, atom.learner, atom.value, atom.rank),
                    f"{context}: membership or hub-follow guard")
            if atom.rank == 0:
                seeded = certificate(past, atom.learner, echo(atom.value)) or any(
                    EVENTS[i].atom is not None and EVENTS[i].atom.kind == "vote" and
                    EVENTS[i].atom.value == atom.value and
                    correlation(past, atom.learner, EVENTS[i].atom.learner) for i in past)
                require(seeded, f"{context}: Vote0?")
            else:
                require(certificate(past, atom.learner,
                                    vote(atom.learner, atom.value, atom.rank - 1)),
                        f"{context}: VoteN?")
            for previous in (EVENTS[i] for i in past):
                old = previous.atom
                if (previous.participant == participant and old is not None and
                    old.kind == "vote" and old.rank == atom.rank and old.value != atom.value and
                    correlation(past, atom.learner, old.learner)):
                    require(any(EVENTS[i].atom is not None and EVENTS[i].atom.kind == "vote" and
                                EVENTS[i].atom.value == atom.value and
                                EVENTS[i].atom.rank > atom.rank and
                                correlation(past, atom.learner, EVENTS[i].atom.learner)
                                for i in past), f"{context}: VoteNE")
        elif atom.kind == "deliver":
            require(certificate(past, atom.learner,
                                vote(atom.learner, atom.value, DECISION_RANK)),
                    f"{context}: DeliverSlow?")
        elif atom.kind == "deliver_fast":
            require(sequential_echoes(past, atom.value), f"{context}: DeliverFast?")
        else:
            raise AssertionError(f"Unexpected event kind {atom.kind}")


def final_history() -> frozenset[int]:
    return frozenset(range(len(EVENTS)))


def check_environment() -> dict[int, int]:
    full = final_history()
    for past in [event.past for event in EVENTS] + [full]:
        require(sequential(HUB, past), "Hub is not sequential")
        require(any(sequential(fuse, past) for fuse in FUSES), "All fuses exposed")
        for first, second in product(LEARNERS, repeat=2):
            require(correlation(past, first, second) == correlation(past, second, first),
                    "Asymmetric correlation")
            if correlation(past, first, second):
                require(any(sequential(p, past) for p in base(first) & base(second)),
                        "Correlation lacks a sequential quorum-intersection witness")
        for first, second, third in product(LEARNERS, repeat=3):
            require(not (correlation(past, first, second) and correlation(past, second, third)) or
                    correlation(past, first, third), "Nontransitive correlation")
    for participant in LIVE:
        require(sequential(participant, full), f"Live participant {participant} equivocated")
    depths: dict[int, int] = {}
    for learner in LEARNERS:
        # Every possible time is an event's past or the final history.  In a
        # causal chain every world except the last must be an actual event.
        # Correlation ignores the participant/event fields, so an actual event
        # with the same time represents every phantom endpoint at that time.
        # Adding the final time therefore covers all possible-world endpoints.
        rows = [frozenset(other for other in LEARNERS if correlation(event.past, learner, other))
                for event in EVENTS]
        chain: list[int] = []
        for index, event in enumerate(EVENTS):
            require(all(rows[index] <= rows[i] for i in event.past), "Nonmonotone row")
            chain.append(max((chain[i] + int(rows[i] != rows[index]) for i in event.past), default=0))
        final_row = frozenset(other for other in LEARNERS if correlation(full, learner, other))
        require(all(final_row <= row for row in rows), "Nonmonotone final row")
        depths[learner] = max((chain[i] + int(rows[i] != final_row) for i in full), default=0)
        require(depths[learner] <= ENVIRONMENT_BUDGET, "Environment depth exceeds budget")
    return depths


def check_forward(stable: bool) -> int:
    full = final_history()
    checked = 0
    for event in EVENTS:
        participant, past = event.participant, event.past
        if participant not in LIVE:
            continue
        if any(EVENTS[i].atom is not None and EVENTS[i].atom.kind == "propose" for i in past):
            checked += 1
            require(any(observed(full, echo(value), participant) for value in VALUES),
                    f"Echo! failed at {event.name}")
        for learner, value in product(LEARNERS, VALUES):
            guard_past = full if stable else past
            context = f"{'Stable' if stable else 'Historical'} forward rule at {event.name}, {learner}, {value}"
            if (voter_guard(participant, past, learner, value, 0) and
                uoo(guard_past, learner, value)):
                if certificate(past, learner, echo(value)):
                    checked += 1
                    require(observed(full, vote(learner, value, 0), participant), f"{context}: Vote0E!")
                for source in LEARNERS:
                    corr_guard = correlation(full, learner, source) if stable else all(
                        correlation(own.past, learner, source) for own in EVENTS
                        if own.participant == participant)
                    if corr_guard and observed(past, vote(source, value, DECISION_RANK)):
                        checked += 1
                        require(observed(full, vote(learner, value, 0), participant), f"{context}: Vote0V!")
            for rank in range(DECISION_RANK):
                if (voter_guard(participant, past, learner, value, rank + 1) and
                    uoo(guard_past, learner, value) and
                    certificate(past, learner, vote(learner, value, rank))):
                    checked += 1
                    require(observed(full, vote(learner, value, rank + 1), participant), f"{context}: VoteN!")
            if certificate(past, learner, vote(learner, value, DECISION_RANK)):
                checked += 1
                require(observed(full, deliver(learner, value), participant), f"{context}: DeliverSlow!")
            if sequential_echoes(past, value):
                checked += 1
                require(observed(full, Atom("deliver_fast", learner, value), participant),
                        f"{context}: DeliverFast!")
    return checked


def check_thy_live() -> int:
    """Check all Knowledge schemata, using exact finite reductions.

    Every quorum is a superset of its nonempty base.  Consequently an outer
    list of learners reduces to the intersection of their bases: diamond is
    existential over this intersection, and box is universal over it.  Repeated
    learner names do not change the intersection, so all arbitrary finite lists
    are covered by the subsets of LEARNERS, including the empty list.

    The allowed bodies are E, K E, and Q_l E.  An atom absent from the entire
    history makes each of these bodies false at every event (all bases are
    nonempty), so one fresh absent atom covers every absent event atom.
    """
    full = final_history()
    intersections = {frozenset(PARTICIPANTS)}
    for mask in range(1 << len(LEARNERS)):
        intersection = frozenset(PARTICIPANTS)
        for learner in LEARNERS:
            if mask & (1 << learner):
                intersection &= base(learner)
        intersections.add(intersection)
    atoms = {event.atom for event in EVENTS if event.atom is not None}
    atoms.add(vote(L, 4, 0))

    def body(event: Event, mode: str, atom: Atom, learner: int) -> bool:
        if mode == "event":
            return event.atom == atom
        if mode == "known":
            return observed(event.past, atom)
        return certificate(event.past, learner, atom)

    def modal(past: frozenset[int], intersection: frozenset[int],
              mode: str, atom: Atom, learner: int, is_box: bool, live_only: bool) -> bool:
        def has_body(participant: int) -> bool:
            return (not live_only or participant in LIVE) and any(
                EVENTS[i].participant == participant and body(EVENTS[i], mode, atom, learner)
                for i in past)
        return all(has_body(p) for p in intersection) if is_box else any(has_body(p) for p in intersection)

    count = 0
    body_kinds = [("event", -1), ("known", -1)] + [("quorum", learner) for learner in LEARNERS]
    for intersection, atom, (mode, learner), is_box in product(intersections, atoms, body_kinds, (False, True)):
        if not modal(full, intersection, mode, atom, learner, is_box, live_only=True):
            continue
        for participant in LIVE:
            count += 1
            require(any(event.participant == participant and
                        modal(event.past, intersection, mode, atom, learner, is_box, live_only=False)
                        for event in EVENTS),
                    f"ThyLive failed for {intersection}, {atom}, {mode}, {learner}, {is_box}, {participant}")
    return count


def check_cascade_failure() -> None:
    full = final_history()
    require(correlation(full, L, 3), "L and L3 are not finally correlated")
    require(base(3) <= LIVE, "L3 does not have a live quorum")
    require(observed(full, deliver(L, X)), "No central delivery of x")
    require(all(not observed(full, deliver(3, X), p) for p in LIVE), "L3 already delivered x")
    require(not any(event.atom is not None and event.atom.kind == "vote" and event.atom.learner == 3
                    for event in EVENTS), "Unexpected L3 vote")
    require(not uoo(full, 3, X) and not uoo(full, 3, H), "Final UoO is not blocked")


def main() -> None:
    if "--fixture" in sys.argv:
        position = sys.argv.index("--fixture")
        require(position + 1 < len(sys.argv), "--fixture needs a JSON path")
        data = json.loads(Path(sys.argv[position + 1]).read_text())
        for index, record in enumerate(data["trace"]):
            require(record["index"] == index, "Fixture event indices must be consecutive")
            require(record["participant"] in PARTICIPANTS, "Unknown fixture participant")
            atom = None if record["atom"] is None else Atom(**record["atom"])
            if atom is not None:
                require(atom.value in VALUES, "Unknown fixture value")
                if atom.kind in {"vote", "deliver", "deliver_fast"}:
                    require(atom.learner in LEARNERS, "Unknown fixture learner")
                if atom.kind == "vote":
                    require(atom.rank >= 0, "Negative fixture vote rank")
            event = Event(record["name"], record["participant"], atom,
                          frozenset(record["past"]))
            require(event.name not in NAMES, "Duplicate fixture name")
            require(not any((e.participant, e.atom, e.past) ==
                            (event.participant, event.atom, event.past) for e in EVENTS),
                    "Duplicate fixture event triple")
            NAMES[event.name] = index
            EVENTS.append(event)
    else:
        build_trace()
    check_history()
    check_backward()
    depths = check_environment()
    historical = check_forward(stable=False)
    stable = check_forward(stable=True)
    knowledge = check_thy_live()
    check_cascade_failure()
    result = {
        "status": "verified finite cascade-termination counterexample",
        "events": len(EVENTS),
        "fuses": 3,
        "decision_rank": DECISION_RANK,
        "environment_budget": ENVIRONMENT_BUDGET,
        "realized_depths": depths,
        "live_participants": sorted(LIVE),
        "historical_forward_obligations_checked": historical,
        "stable_forward_obligations_checked": stable,
        "knowledge_obligations_checked": knowledge,
        "missing_delivery": {"learner": 3, "value": X, "participants": sorted(LIVE)},
    }
    if "--trace" in sys.argv:
        result["trace"] = [
            {"index": i, "name": event.name, "participant": event.participant,
             "atom": None if event.atom is None else event.atom.__dict__,
             "past": sorted(event.past)} for i, event in enumerate(EVENTS)]
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
