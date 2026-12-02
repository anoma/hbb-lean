# Preferred fast0 does not repair the weak-network gap

This audit refutes one concrete value-biased candidate at positive budget
`B = 2`, on the three-fuse topology. It does not refute every value-biased
protocol.

The candidate adds a special `Fast0(x)` event for the main learner `L` and a
distinguished preferred value `x`. It is permitted only for fuses, requires an
observed proposal of `x`, and is forbidden after any echo by that participant.
For the protocol rules, it supplies both `Echo(x)` and `Vote_0(L,x)`. It obeys
the same `VoteNE` constraint as a rank-zero vote. Subsequent echo rules also
count it for `EchoNE`. Ordinary transferred rank-zero votes do not supply
echoes. All other backward rules, the rank-`2` delivery threshold, and the
voting `UoO` guards are unchanged.

As an actual event atom, `Fast0` is distinct from `Echo` and `Vote_0`. The two
protocol readings are derived predicates. The verifier checks `ThyLive` on
the literal atoms and does not turn those derived readings into signature
aliases.

The candidate would admit a preferred delivery after a proposal, a `Fast0`
quorum, rank-one and rank-two quorum rounds, and a delivery, giving depth
`5 = B + 3`. Its problem is Cascade Termination for the other value.

## Reproduce the two complete countermodels

```sh
python scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/counterexample.json
python scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/quorum-counterexample.json
```

The first model has 59 records and permits every participant to vote for every
learner, as in HBB4C. It satisfies 475 historical forward implications, 470
stable forward implications, one enabled preferred-fast0 obligation, and
1,926 restricted Knowledge consequences.

The second model has 50 records. It additionally restricts voters to the
designated minimal quorums and makes the hub follow its fuse at the same rank.
It satisfies 233 historical forward implications, 228 stable forward
implications, one enabled preferred-fast0 obligation, and 1,674 Knowledge
consequences.

These are complete finite checks by Python, not Lean proofs and not random
search. The checker reuses the finite principal-quorum and Knowledge-scheme
reductions documented in `audits/hub_follows/COUNTEREXAMPLE.md`. It switches
back to literal-atom semantics while checking Knowledge bodies.

## Common initial records

Participants are `c,q1,q2,q3`. Learners are `L,L1,L2,L3,O`, with minimal
quorums `{q1,q2,q3}`, `{c,qi}`, and `{c}` respectively. Correlation is the
standard fuse correlation. The live set is `{c,q3}`. Payloads are `x = 0`
and `h = 1`; the five-element value sort also names the five learners.

The causal past of each record below is the downward closure of its listed
parents. `V_n(a,v)` denotes an ordinary vote and `D(a,v)` a slow delivery.

| ID | Participant | Event | Parents |
|---:|---|---|---|
| 0 | q3 | Propose(x) | none |
| 1 | c | Propose(h) | none |
| 2 | q1 | Fast0(x) | 0 |
| 3 | q2 | Fast0(x) | 0 |
| 4 | q3 | Fast0(x) | 0 |
| 5 | q1 | Echo(h) | 1 |
| 6 | c | Echo(h) | 1 |
| 7 | q1 | V_0(L1,h) | 5, 6 |
| 8 | c | V_0(L1,h) | 7, 6 |
| 9 | q1 | V_1(L1,h) | 7, 8 |
| 10 | c | V_1(L1,h) | 9, 8 |
| 11 | q1 | V_2(L1,h) | 9, 10 |
| 12 | c | V_2(L1,h) | 11, 10 |
| 13 | q2 | V_0(L2,h) | 3, 9 |
| 14 | c | V_0(L2,h) | 13, 12 |
| 15 | q2 | V_1(L2,h) | 13, 14 |
| 16 | c | V_1(L2,h) | 15, 14 |
| 17 | q2 | V_2(L2,h) | 15, 16 |
| 18 | c | V_2(L2,h) | 17, 16 |
| 19 | q1 | V_1(L,x) | 2, 3, 4 |
| 20 | q2 | V_1(L,x) | 2, 3, 4 |
| 21 | q3 | V_1(L,x) | 2, 3, 4 |
| 22 | q1 | V_0(L,h) | 9 |
| 23 | q2 | V_0(L,h) | 17 |
| 24 | q3 | V_0(L,h) | 21, 17 |
| 25 | q1 | V_1(L,h) | 22, 23, 24 |
| 26 | q2 | V_1(L,h) | 22, 23, 24 |
| 27 | q3 | V_1(L,h) | 22, 23, 24 |
| 28 | q1 | V_2(L,h) | 25, 26, 27 |
| 29 | q2 | V_2(L,h) | 25, 26, 27 |
| 30 | q3 | V_2(L,h) | 25, 26, 27 |
| 31 | q1 | D(L,h) | 28, 29, 30 |
| 32 | q1 | V_2(L,x) | 19, 20, 21 |

## Why the switches are legal

At record `13`, `q2` has its own preferred `Fast0`, but has not seen record
`2`, the preferred `Fast0` of `q1`. Learner `L1` is therefore still correlated
with `L2` in that past. Record `9` is the higher normal vote needed to change
the rank-zero value to `h`.

At record `24`, `q3` has seen the entire preferred `Fast0` quorum and therefore
has exposed `q1` when it learns the normal seed. It has not seen record `20`,
the alternate preferred rank-one record of `q2`. The normal side-`L2` chain
extends `q2`'s `Fast0` record `3`, so `q2` is still sequential in this view.
Record `17` therefore licenses the rank-zero switch at `24` and the rank-one
switch at `27`.

Records `28` through `30` give a complete normal rank-two quorum for `L`.
Record `32` is separately justified by the retained preferred rank-one records
`19`, `20`, and `21`. It need not have a preferred rank-two quorum: its single
vote is enough to block `UoO` for the normal value after it is observed.

## Completion and violated property

After record `32`, both live participants append a null record whose past is
all records so far. The hub then casts the normal ranks `0,1,2` for `O`.
In the unrestricted-voter model, `q3` also casts ranks `0,1,2` for each of
`L1,L2,O`; these discharge its extra obligations as a permitted nonmember
voter. Both live participants deliver `h` for `L1,L2,L,O`. Finally both append
two full-information null sweeps. Every tail record has every earlier record
as its past; the fixtures state every record exactly.

Participants `q1` and `q2` are globally nonsequential, while `c` and `q3`
remain sequential. The realized depths of `L,L1,L2,L3,O` are respectively
`2,1,2,2,0`, so budget `2` is respected.

In the final row `{L,L3}`, the live participants have observed both
`V_2(L,h)` and `V_2(L,x)`, with no higher vote. Consequently both voting guards
for `L3` fail. Earlier normal transfers from `L1` or `L2` do not create a
historical obligation for `L3`: the original `⇕` condition fails at the later
live events that expose their fuses. No event ever votes or delivers for `L3`.

Nevertheless `D(L,h)` exists, `L ⋈ L3` holds finally for every observer, and
`{c,q3}` is a live quorum of `L3`. Cascade Termination requires both live
participants to deliver `h` for `L3`, which neither does.
