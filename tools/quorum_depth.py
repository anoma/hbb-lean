#!/usr/bin/env python3
"""Exact depth classifier for constant total correlation and a shared quorum system.

Input JSON: {"participants": 3, "quorums": [[0, 1], [0, 2], [1, 2]],
             "protected_learners": 1, "payload_values": 2}
Quorums are a basis: all their supersets are quorums too. Payload cardinalities
below two are outside this classifier's theorem. The output includes a finite
quorum certificate. It computes the depth; it does not compile protocol rules.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from pathlib import Path


def members(mask: int) -> list[int]:
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def basis_masks(n: int, quorums: list[list[int]]) -> tuple[int, ...]:
    if type(n) is not int or n < 1:
        raise ValueError("participants must be a positive integer")
    if not isinstance(quorums, list) or not quorums:
        raise ValueError("quorums must be a nonempty list of nonempty lists")
    masks = set()
    for quorum in quorums:
        if not isinstance(quorum, list) or not quorum:
            raise ValueError("every basis quorum must be a nonempty list")
        if any(type(p) is not int or p < 0 or p >= n for p in quorum):
            raise ValueError("quorum members must be integer participant IDs in range")
        masks.add(sum(1 << p for p in set(quorum)))
    ordered = sorted(masks)
    if any(not (a & b) for a, b in itertools.combinations(ordered, 2)):
        raise ValueError("the quorum basis is not pairwise intersecting")
    return tuple(a for a in ordered if not any(b != a and b & a == b for b in ordered))


def obstruction(bases: tuple[int, ...], bad: tuple[int, int, int]) -> dict:
    left, right, live = bad
    candidates = [(a & b, a, b) for a, b in itertools.combinations_with_replacement(bases, 2)
                  if (a & b) & (left & right) == (a & b)]
    intersection, left, right = min(candidates, key=lambda item: (item[0].bit_count(), item))
    if intersection.bit_count() == 1:
        omitted = next((r for r in bases if not (r & intersection)), None)
        if omitted is None:
            raise AssertionError("a singleton intersection common to all quorums is a depth-two hub")
        live = omitted
    visible = intersection & live
    if visible.bit_count() > 1:
        raise AssertionError("the minimal pair intersection must meet the selected live quorum at most once")
    hidden = intersection & ~live
    if not hidden:
        raise AssertionError("the first designated deliverer must be outside the live quorum")
    q0 = members(hidden)[0]
    q1 = members(visible)[0] if visible else q0
    return {
        "kind": "hiding_exchange",
        "first_quorum": members(left),
        "second_quorum": members(right),
        "live_quorum": members(live),
        "minimal_pair_intersection": members(intersection),
        "first_deliverer": q0,
        "second_deliverer": q1,
    }


def classify(n: int, quorums: list[list[int]], protected_learners: int = 1,
             payload_values: int = 2) -> dict:
    bases = basis_masks(n, quorums)
    if type(protected_learners) is not int or protected_learners < 0:
        raise ValueError("protected_learners must be a nonnegative integer")
    if type(payload_values) is not int or payload_values < 2:
        raise ValueError("this theorem requires at least two payload values")
    result = {"depth": 0, "basis": [members(b) for b in bases]}
    if not protected_learners or n < 2:
        result["certificate"] = {"kind": "no_targets"}
        return result
    core = (1 << n) - 1
    for quorum in bases:
        core &= quorum
    for a, b in itertools.combinations_with_replacement(bases, 2):
        intersection = a & b
        if intersection.bit_count() == 1 and intersection & core:
            result.update(depth=2, certificate={
                "kind": "compulsory_hub", "participant": members(intersection)[0],
                "first_quorum": members(a), "second_quorum": members(b)})
            return result
    if n == 2 and all(b == 3 for b in bases):
        result.update(depth=2, certificate={"kind": "two_participant_universal_quorum"})
        return result
    minimum = n
    triples = 0
    for a, b, c in itertools.combinations_with_replacement(bases, 3):
        triples += 1
        size = (a & b & c).bit_count()
        minimum = min(minimum, size)
        if size < 2:
            result.update(depth=4, certificate=obstruction(bases, (a, b, c)))
            return result
    result.update(depth=3, certificate={
        "kind": "two_members_in_every_triple", "minimum_triple_intersection": minimum,
        "unordered_triples_checked": triples})
    return result


def verify_certificate(n: int, quorums: list[list[int]], answer: dict,
                       protected_learners: int = 1) -> None:
    """Independently check the returned finite certificate against the input."""
    bases = basis_masks(n, quorums)
    cert = answer["certificate"]
    kind = cert["kind"]
    as_mask = lambda xs: sum(1 << p for p in set(xs))
    if kind == "no_targets":
        assert answer["depth"] == 0 and (protected_learners == 0 or n < 2)
    elif kind == "compulsory_hub":
        p = cert["participant"]
        a, b = as_mask(cert["first_quorum"]), as_mask(cert["second_quorum"])
        assert answer["depth"] == 2 and a in bases and b in bases
        assert a & b == 1 << p and all(q & (1 << p) for q in bases)
    elif kind == "two_participant_universal_quorum":
        assert answer["depth"] == 2 and n == 2 and bases == (3,)
    elif kind == "two_members_in_every_triple":
        sizes = [(a & b & c).bit_count() for a in bases for b in bases for c in bases]
        assert answer["depth"] == 3 and min(sizes) >= 2
        assert not (n == 2 and bases == (3,))
        assert min(sizes) == cert["minimum_triple_intersection"]
        assert cert["unordered_triples_checked"] == math.comb(len(bases) + 2, 3)
    elif kind == "hiding_exchange":
        a, b, r, j = [as_mask(cert[k]) for k in (
            "first_quorum", "second_quorum", "live_quorum", "minimal_pair_intersection")]
        q0, q1 = cert["first_deliverer"], cert["second_deliverer"]
        assert answer["depth"] == 4 and a in bases and b in bases and r in bases
        assert j == a & b and j & (1 << q0) and j & (1 << q1)
        assert not r & (1 << q0) and j & r & ~(1 << q1) == 0
        for x in bases:
            for y in bases:
                k = x & y
                assert k & j != k or k == j
                assert k & (~j | (1 << q0))
                assert k & (~j | (1 << q1))
    else:
        raise AssertionError(f"unknown certificate kind: {kind}")


def examples() -> list[dict]:
    specs = [
        ("star", 3, [[0, 1], [0, 2]], 2),
        ("principal_pair_with_outside_participant", 3, [[0, 1]], 3),
        ("two_of_three", 3, [[0, 1], [0, 2], [1, 2]], 4),
        ("three_of_four", 4, [list(q) for q in itertools.combinations(range(4), 3)], 4),
        ("four_of_five", 5, [list(q) for q in itertools.combinations(range(5), 4)], 3),
        ("two_participant_universal_quorum", 2, [[0, 1]], 2),
    ]
    output = []
    for name, n, bases, expected in specs:
        answer = classify(n, bases)
        verify_certificate(n, bases, answer)
        assert answer["depth"] == expected
        output.append({"name": name, "participants": n, **answer})
    return output


def self_test() -> dict:
    examples()
    systems = 0
    totals = {0: 0, 2: 0, 3: 0, 4: 0}
    # Enumerate all antichain quorum bases on at most four participants.
    for n in range(1, 5):
        subsets = list(range(1, 1 << n))
        for family_bits in range(1, 1 << len(subsets)):
            basis = [q for i, q in enumerate(subsets) if (family_bits >> i) & 1]
            if any(not (a & b) or a & b in (a, b) for a, b in itertools.combinations(basis, 2)):
                continue
            quorums = [members(q) for q in basis]
            answer = classify(n, quorums)
            verify_certificate(n, quorums, answer)
            # The equivalent minimal-intersection formulation is independent
            # of the classifier's direct triple scan.
            intersections = {a & b for a in basis for b in basis}
            minimal = {a for a in intersections if not any(b != a and b & a == b for b in intersections)}
            cap_three = all((j & r).bit_count() >= min(2, j.bit_count())
                            for j in minimal for r in basis)
            assert (answer["depth"] <= 3) == cap_three
            systems += 1
            totals[answer["depth"]] += 1
    return {"quorum_systems_checked": systems, "counts_by_depth": totals,
            "example_results": examples()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--examples", action="store_true")
    group.add_argument("--self-test", action="store_true")
    parser.add_argument("input", nargs="?", help="JSON file; omit to read standard input")
    args = parser.parse_args()
    try:
        if args.examples:
            result = examples()
        elif args.self_test:
            result = self_test()
        else:
            request = json.loads(Path(args.input).read_text() if args.input else sys.stdin.read())
            result = classify(request["participants"], request["quorums"],
                              request.get("protected_learners", 1), request.get("payload_values", 2))
            verify_certificate(request["participants"], request["quorums"], result,
                               request.get("protected_learners", 1))
        print(json.dumps(result, indent=2))
        return 0
    except (ValueError, TypeError, KeyError, OSError) as exc:
        print(f"invalid input: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
