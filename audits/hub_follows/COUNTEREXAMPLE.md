# A finite counterexample to hub follows

The natural hub-follows modification with three fuses and decision rank `1`
does not satisfy Cascade Termination. The admissible environment budget is
`B = 2`; the candidate attempts to save a step by deciding at rank `B - 1`.
The counterexample has 38 event records. It satisfies both versions of the
voting obligations described below and the restricted `ThyLive` theory.

This result is checked by a standalone Python verifier, not by Lean:

```sh
python scripts/check-hub-follows.py --fixture audits/hub_follows/counterexample.json
```

The JSON file gives every record and its complete causal past. Running the
checker without `--fixture` reconstructs the same records from the shorter
parent lists in its source. `--trace` prints the complete JSON certificate.

## Exact candidate being refuted

Participants are `c, q1, q2, q3`, encoded as `0, 1, 2, 3`. The value type has
five elements. They also name learners `L, L1, L2, L3, O`, encoded as
`0, 1, 2, 3, 4`. The two proposed values are `x = 0` and `h = 1`.

The minimal quorums are:

| Learner | Minimal quorum |
|---|---|
| `L` | `{q1, q2, q3}` |
| `Li`, `1 ≤ i ≤ 3` | `{c, qi}` |
| `O` | `{c}` |

Every quorum is a superset of its learner's minimal quorum. Correlation is
exactly the fuse correlation from `LowerBound/FuseLowerBound/FuseLowerBound/Topology.lean`: identity always
holds; distinct learners correlate exactly when they belong to `L` together
with the `Li` whose `qi` is sequential in the current past.

The event constructors `Propose`, `Echo`, `Vote_n`, `DeliverSlow`, and
`DeliverFast` are distinct, and the constructors `Vote_n` are distinct for
distinct ranks. Thus there is no symbol aliasing. The checker has a separate
`None` record for `†`; this is not an event atom.

The candidate uses the HBB4C echo, vote, non-equivocation, and delivery rules,
with decision rank `1`, and adds these voting restrictions:

1. Only members of a learner's designated minimal quorum vote for it.
2. A hub vote `Vote_n(Li,v)` must have a `qi` vote `Vote_n(Li,v)` strictly in
   its causal past.

The same restrictions guard the forward voting obligations. Otherwise the
obligations could demand an event forbidden by the new backward restrictions.
For `O`, the hub votes without a fuse-follower restriction. Deliveries remain
available to every participant.

The checker verifies two choices for the remaining voting guards:

- **Historical:** `UoO` at the actual triggering event, and the original
  `⇕(l ⋈ s)` transfer condition over all events of that participant.
- **Stable:** `UoO` at the final world, and final correlation with the transfer
  source, as in `LowerBound/HBB4Analysis/StableFairness.lean`.

Certificates in both versions must be observed at an actual event of the
live participant. Echo and delivery obligations are unchanged. Ranks above
`1` are permitted by the backward schemata; there are none in this history,
and the forward climb stops at rank `1`.

## The complete history

The past of a record in the following table is the downward closure of the
listed parent records. Record identities are the integers in the first column.
`V_n(a,v)` means `Vote_n(a,v)` and `D(a,v)` means `DeliverSlow(a,v)`.

| ID | Participant | Event | Parents |
|---:|---|---|---|
| 0 | q3 | Propose(x) | none |
| 1 | c | Propose(h) | none |
| 2 | q1 | Echo(x) | 0 |
| 3 | q2 | Echo(x) | 0 |
| 4 | q3 | Echo(x) | 0 |
| 5 | q1 | Echo(h) | 1 |
| 6 | c | Echo(h) | 1 |
| 7 | q1 | V_0(L1,h) | 5, 6 |
| 8 | q1 | V_0(L,h) | 7 |
| 9 | q2 | V_0(L,h) | 7 |
| 10 | q3 | V_0(L,h) | 7, 4 |
| 11 | q1 | V_1(L,h) | 8, 9, 10 |
| 12 | q1 | V_0(L,x) | 2, 3, 4 |
| 13 | q2 | V_0(L,x) | 2, 3, 4 |
| 14 | q2 | V_0(L2,x) | 13 |
| 15 | c | V_0(L2,x) | 14, 6 |
| 16 | q2 | V_1(L2,x) | 14, 15 |
| 17 | c | V_1(L2,x) | 16, 15 |
| 18 | q3 | V_0(L,x) | 10, 16 |
| 19 | q1 | V_1(L,x) | 12, 13, 18 |
| 20 | q2 | V_1(L,x) | 12, 13, 18 |
| 21 | q3 | V_1(L,x) | 12, 13, 18 |
| 22 | q1 | D(L,x) | 19, 20, 21 |

Every remaining record has every smaller-numbered record as its causal past:

| ID | Participant | Event |
|---:|---|---|
| 23 | c | † |
| 24 | q3 | † |
| 25 | c | V_0(L1,h) |
| 26 | c | V_0(O,h) |
| 27 | c | V_1(O,h) |
| 28 | c | D(L2,x) |
| 29 | q3 | D(L2,x) |
| 30 | c | D(L,x) |
| 31 | q3 | D(L,x) |
| 32 | c | D(O,h) |
| 33 | q3 | D(O,h) |
| 34 | c | † |
| 35 | q3 | † |
| 36 | c | † |
| 37 | q3 | † |

The live set is exactly `{c,q3}`. All of their records are causally comparable.
Participants `q1` and `q2` equivocate: records `2` and `5` expose `q1`, and
records `3` and `9` expose `q2`. The hub and `q3` remain sequential globally
and therefore in every causal past.

## Why the critical switch is permitted

Record `18` changes `q3`'s rank-zero vote for `L` from `h` to `x`. It has
record `16`, a rank-one vote for `x` for `L2`, in its past. It has not seen
record `9`, so `q2` is sequential in that past and `L ⋈ L2` still holds.
This is exactly the witness required by `VoteNE`.

The hub's records `15` and `17` follow the same-rank records `14` and `16`
of `q2`. The follower restriction therefore permits all the votes needed to
license record `18`.

Record `11`, a rank-one vote for `h` for `L`, is justified by the older
rank-zero votes `8`, `9`, and `10`. Those records remain valid certificates
after record `18`; the later vote does not remove an earlier signed vote.

## Environment and fairness

The realized row depths are:

| Learner | maxDepth |
|---|---:|
| L | 2 |
| L1 | 1 |
| L2 | 2 |
| L3 | 2 |
| O | 0 |

Only `q1` and `q2` become exposed, so every row changes at most twice.
The sequential hub and `q3` witness `correlationSeq` at every possible time.
The correlation function is symmetric, transitive, and causally monotone.

After records `23` and `24`, the final correlation class of `L` is
`{L,L3}`. Both live participants have observed `V_1(L,x)` and `V_1(L,h)`,
and there is no higher vote. Thus neither `UoO(L3,x)` nor `UoO(L3,h)` holds.
Before those observations, the only rank-one transfer source seen by a live
participant is `L2`; its correlation with `L3` fails at later records of
that participant. Consequently the historical `⇕` transfer guard does not
force an earlier `L3` vote either.

Records `25` through `33` discharge the remaining obligations. `L1` has no
rank-one fuse vote, so the hub-follower guard does not oblige the hub to cast
one. The checker verifies every enabled forward implication: 116 historical
instances and 113 stable instances, including 22 enabled echo obligations.

Records `34` through `37` are two complete null sweeps by the live set. They
witness the restricted `ThyLive` Knowledge axioms. For these principal quorum
systems, an arbitrary outer learner list is equivalent to the intersection of
its learners' minimal quorums; duplicate learner names have no effect, and the
empty list denotes all four participants. The checker enumerates every such
intersection. It checks bodies `E`, `K E`, and `Q_l E` for every atom present
in the history and one absent atom. All other absent atoms have the same false
truth value at every record, and every minimal quorum is nonempty. This covers
the full schemata, including vacuous box antecedents for empty intersections.
The checker verifies 1,192 consequent obligations.

For the depth calculation, every possible time is an actual record's past or
the final history. In a causal chain, every world except its last is an actual
record. Correlation depends only on the past, so an actual record represents
every possible endpoint with that same past; the final history is checked as
one additional endpoint. Phantom worlds and final worlds are therefore covered.

## The violated property

`D(L,x)` exists, beginning with record `22`. At the end, `L ⋈ L3` holds for
every observer, and the minimal quorum `{c,q3}` of `L3` is entirely live.
No record votes or delivers for `L3`. Hence neither live participant delivers
`x` for `L3`, contradicting Cascade Termination.

This refutes the stated hub-follows candidate. It does not prove that every
protocol needs depth `B + 4`, and it does not resolve the existence of a
different protocol attaining depth `B + 3`.
