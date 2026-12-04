# Static voting orders on crossed fuses

The 498 executions in `counterexamples.jsonl` cover all 390,963 strict partial voting orders for the crossed-fuse topology. Each execution violates Cascade Termination in the two-value checker with ranks 0 and 1, delivery from a rank-0 certificate, member-only voting, own-vote permission, rank-0 transfer from either rank, at most one exposed quorum participant, and a common live final view. Each has at most 17 actual events. The external proposer belongs to no quorum and may make incomparable proposals.

Run from the repository root with Python 3.10 or later.

```sh
python audits/crossed_fuses/check.py
```

The independent checker uses only the standard library. It validates finite causal pasts, world identity, the backward rules, every live participant’s forward obligations, and the required sequential quorum intersection at the final history, each actual event’s strict past, and the common live view. Each record stores the author, label and strict-past indices of every event, the live participants, and their final views. The checker rejects repeated triplets of author, label and predecessor set. To map its records to Lean’s list-backed prehistories, use predecessor lists in increasing event-index order without duplicates. Raw Lean prehistories can also distinguish reordered or repeated entries. It verifies the existence of a global source certificate, end correlation, a live target quorum, and the absence of a target certificate in the common live view.

For each executed decision-rank vote, any quorum member whose matching vote lies outside its past cannot be ordered before the voter. An unperformed, otherwise-owed decision-rank vote must have at least one selected predecessor whose matching vote is missing in the final view. These are all uses of the order in the candidate. The verifier intersects the corresponding constraints for each trace and takes the union across traces. It enumerates 3 orders on the two-member quorum and 19 on each of the four three-member quorums. The resulting Cartesian product has `3 * 19**4 = 390963` elements. Recovery votes have no order guard.

To verify the same finite executions against the SAT encoding, install `python-sat`. Use an output path that does not yet exist for the state file.

```sh
python audits/crossed_fuses/check.py --cegar-state /tmp/crossed-fuses-state.json
python tools/fuse_check/cegar.py \
  --topo 'c=x.y; a1=f1.x.t; a2=f2.y.t; cc1=f1.y.s!f1; cc2=f2.x.s!f2' \
  -R 2 --dr 0 -N 17 --budget 1 --strict --common-view \
  --state /tmp/crossed-fuses-state.json
python tools/fuse_check/test_gen.py
```

The SAT replay pins each execution’s genuine worlds, causal relation, memberships in live views, live set and one admissible order. It then independently derives the order-exclusion clauses from the solver models. With these 498 executions its outer order problem is unsatisfiable. A fresh search may generate a different number of counterexamples.

The deliverability predicate is the existence of votes for a quorum at the decision rank. The 17-event count excludes an explicit delivery event or an implicit terminal observation. The checker does not measure delivery depth, analyze general protocol rules, or encode Lean’s full `ThyLive` schemes and completion property.

## Explicit deliveries and the original communication schemes

```sh
python audits/crossed_fuses/expand.py
python audits/crossed_fuses/expand.py --show 1
```

This independent finite check realizes the same 498 counterexamples on the six quorum participants, with two actual proposals, an explicit source delivery, explicit live deliveries, and actual terminal null observations. After expansion every order has a counterexample of at most 27 worlds. The proposer for each input is chosen so that its other old actions follow its proposal and the common live view already includes each proposal assigned to a live actor. All normal prerequisites and order constraints are checked again on the resulting six-participant prefix.

A nonlive participant appends a source delivery above its full decision certificate. Above the common live view, each live actor appends every enabled decision, followed by two parallel layers of live null observations. The hidden source delivery stays outside the live views. The verifier checks each decision’s strict-past certificate, the actual cascade failure, all-time quorum intersections, and the realized depth of every correlation row. Each live actor is globally sequential and ends at a greatest own null world. The actors’ final views preserve the proposal, echo and vote evidence and the exposure sets that determine the old guards. The expanded prefix therefore settles the same terminal voting obligations.

For each live signer and each body in the three-case grammar of `ThyLive`, the verifier checks that every live actor’s terminal past includes a world of that same signer satisfying the body whenever the signer satisfied it anywhere in the execution. The three bodies are an actual event atom, observation of that atom, and observation of a specified learner’s quorum for that atom. This pointwise implication suffices for both outer Knowledge schemes for every learner list by monotonicity of the quorum-intersection test. Liveness designation is constant. The corresponding general two-layer theorem is `HiddenObservation.thyLive` in `ModalDistribution/LowerBound/FiniteHistories/HiddenObservation.lean`. The finite checks and the correspondence of these concrete rules to the voting-order candidate are executable mathematical evidence, outside the Lean kernel. A protocol’s requirement of fair completion is separate from the existence of a particular fair execution that violates Cascade Termination.
