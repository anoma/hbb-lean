# fuse_check: bounded model checking on the fuse topology

`enc.py` encodes, as a SAT problem, the question "is there an execution with at most `N` events,
of a given variant of the HBB4 rules on the fuse topology with `D` fuses, that satisfies the
environment assumption and fairness and violates Agreement, Happy Termination or Cascade
Termination?".  It needs Python 3 and `python-sat` (`pip install python-sat`).  The model and the
options are described at the top of `enc.py`; the reasoning these checks support is in
`docs/depth-gap.md`, Section 10.3 (the driver variant).

The driver candidate tested here (`--hf all --uoo drv --trig voteseq`) cannot be completed fairly.
`HBB4.DriverCandidate.no_protocol` (`ModalDistribution/LowerBound/HBB4Analysis/DriverCompletion.lean`) proves
this in Lean. Its UNSAT results below show only that short fair executions have no correctness
violation. They do not show that every permitted prefix extends to a fair execution.

What it is and is not.  A satisfiable instance is a concrete counterexample, printed as a list of
events; these can be checked by hand.  An unsatisfiable instance says only that no counterexample
with at most `N` events exists *in this model*: two values, one external proposer, the fairness
assumption "live participants eventually see every event of every live participant".  It is
evidence, not a proof, and it has not been cross-checked against the Lean development.

## Reproducing the results quoted in `docs/depth-gap.md`

Times are from a 4-core ARM machine.

| Command | Result |
|---|---|
| `enc.py -D 2 -R 1 -N 10` | SAT: HBB4 rules with one rank too few lose Cascade Termination (10 events; also with `--all-vote -N 12`) |
| `enc.py -D 2 -R 2 -N 16 --all-vote` | UNSAT (13 s): `ThyHBB4C` with budget 1 on two fuses |
| `enc.py -D 2 -R 1 -N 24 --hf all --uoo drv --trig voteseq` | UNSAT (16 s): the candidate, two fuses |
| `enc.py -D 3 -R 2 -N 20 --all-vote --force "x1 x2 live0 live3 w" --viol cascade` | SAT: HBB4 rules, one rank too few, three fuses (20 events) |
| `enc.py -D 3 -R 2 -N 22 --hf all --uoo drv --trig voteseq` | UNSAT (7 min): the candidate, three fuses |
| `enc.py -D 3 -R 2 -N 26 --hf rank0 --uoo drv --trig voteseq --force "x1 x2 live0 live3 w dl0w ndl3w" --viol cascade` | SAT: following the fuse at rank 0 only is not enough |
| `enc.py -D 3 -R 1 -N 16 --hf all --uoo drv --trig voteseq` | SAT: the candidate with a rank fewer still fails, as the lower bound says it must |
| `enc.py -D 2 -R 1 -N 16 --hf all --uoo drv --trig voteseq --all-vote` | SAT: "only members vote" is needed |
| `enc.py -D 3 -R 2 -N 18 --hf all --uoo drv --trig voteseq --viol clash` | UNSAT (10 min): no clashing obligations |
| `enc.py -D 3 -R 2 -N 16 --hf all --uoo own --trig voteseq --viol clash` | SAT: a weaker side condition gives clashing obligations |

`star.py D R N r hf` checks the conflict lemma on the fuse topology (conflicting votes at ranks
at least `r`, for learners correlated in a view, need `r + 1` exposed fuses in it), for example
`star.py 3 2 16 1 none`.

## Where the side condition of a voting obligation is tested

`--guard event|terminal|global` chooses where `UoO` (and, for transfers, the correlation) is
tested: at the tuple where the certificate is seen (`ThyHBB4C`, the default), at the participant's
own last tuple (`HBB4.Local`), or at the end of time with every event in view (`HBB4.Stable`).
`--all-oblige` makes the voting obligations bind every live participant, as in `ThyHBB4C`, and not
only the members of the learner's minimal quorum. The Lean development proves correctness for all
three placements and fair completion for the last two; these runs only cross-check the encoding.

| Command | Result |
|---|---|
| `enc.py -D 2 -R 2 -N 16 --all-vote --all-oblige --guard G` | UNSAT for `event` (20 s), `terminal` (16 s), `global` (5 s) |
| `enc.py -D 2 -R 2 -N 18 --all-vote --all-oblige --guard terminal` | UNSAT (23 s) |
| `enc.py -D 3 -R 3 -N 18 --all-vote --all-oblige --guard G` | UNSAT for `event` (32 s), `terminal` (32 s), `global` (12 s) |
| `enc.py -D 3 -R 3 -N 20 --all-vote --all-oblige --guard terminal` | UNSAT (58 s) |
| `enc.py -D 2 -R 2 -N 16 --all-vote --all-oblige --guard terminal --viol clash` | UNSAT: no clashing obligations (also `-D 3 -R 3 -N 16`) |
| `enc.py -D 2 -R 2 -N 18 --all-vote --all-oblige --guard terminal --viol none --force "x1 live0 live2 w dl0v dl2v"` | SAT: fair executions with an exposed fuse and both live participants delivering exist |
| `dead.py 14 fair event` / `terminal` / `global` | UNSAT / SAT / SAT: the stale obligation blocks fairness only for `event` |
| `enc.py -D 2 -R 1 -N 12 --all-vote --all-oblige --guard terminal --viol cascade` | SAT: the last-tuple rules with one rank too few (budget `MaxDepth − 1`) lose Cascade Termination; `--viol agree` and `--viol happy` are UNSAT up to 14 events |
| `enc.py -D 2 -R 2 -N 12 --all-vote --all-oblige --guard always --viol cascade` | SAT: requiring `UoO` at every tuple of the participant (a comparison, not a proposed rule) loses Cascade Termination |

`dead.py N seq|fair [event|terminal|global]` supports the result of `docs/depth-gap.md` Section 11.1 that fair completion
fails for `ThyHBB4C` as stated: with `seq` it finds an execution of the backward rules in which a sequential fuse has
skipped an obligation and then voted otherwise; with `fair` it shows that no fair execution with at
most `N` events contains that pattern with the fuse live.

## Other topologies: `gen.py` and `cegar.py`

`gen.py` is `enc.py` for a topology given on the command line, used in `docs/depth-gap.md`
Section 11.6 to test whether the own-vote recovery protocol extends beyond fuse topologies. A
topology is a list of learners, `name=quorum|quorum!fuses`, with members joined by `.`; exposing
one of a learner's fuses removes it from the common row. `fuse2`, `fuse3`, `fuse4` are built in.
Each actual world is a distinct (participant, label, strict-past set) triplet, with increasing-index predecessor lists for a canonical realization in Lean. The current checker enforces the sequential quorum-intersection rule at each event’s strict past, the global final time, and each live final view. Its header describes the optional global exposure restriction (`--budget`, `--strict`) and fairness
(`--common-view`). `cegar.py` searches over all voting orders (strict partial orders on the members
of each quorum) for one with no violation; `UNSAT` means it found a violating execution for every
order. The state file for `--state` records complete executions and run parameters. On resume, every saved execution is rechecked against the current formula.

```
TA='a=f.pab.pac; b=pab.pbc; c=pac.pbc; cc=f.pbc!f'
TX='c=x.y; a1=f1.x.t; a2=f2.y.t; cc1=f1.y.s!f1; cc2=f2.x.s!f2'
E='--budget 1 --strict --common-view'
```

| Command | Result |
|---|---|
| `gen.py --topo fuse2 -R 2 --dr 0 -N 16 --follow "L1:c<q1,L2:c<q2" --common-view` | UNSAT (1 min): early delivery with "hub follows fuse", two fuses |
| `gen.py --topo fuse2 -R 2 --dr 0 -N 14 --common-view` | SAT: without the order, Cascade Termination fails |
| `gen.py --topo fuse3 -R 3 --dr 1 -N 16 --follow "L1:c<q1,L2:c<q2,L3:c<q3" --common-view` | UNSAT (20 s): three fuses, budget two |
| `gen.py --topo "$TA" -R 2 --dr 0 -N 16 --follow "b:pbc<pab,c:pbc<pac" $E` | UNSAT (20 s): the same rules with a voting order on a topology that is not a fuse topology |
| `gen.py --topo "$TA" -R 2 --dr 0 -N 16 $E`, and with `--follow "b:pab<pbc,c:pac<pbc"` | SAT: no order, or the reverse order |
| `gen.py --topo "$TA" -R 2 --dr 1 -N 15 --guard uoo --trig dec --all-vote $E` | UNSAT (7 s): `HBB4.Local`, budget 1 |
| `gen.py --topo "$TX" -R 2 --dr 1 -N 15 --guard uoo --trig dec --all-vote $E` | UNSAT (45 s): `HBB4.Local`, budget 1 |
| `gen.py --topo "$TX" -R 2 --dr 0 -N 17 $E` | SAT: early delivery, no order |
| `cegar.py --topo "$TX" -R 2 --dr 0 -N 17 $E` | UNSAT: all 390,963 orders have a Cascade Termination violation with at most 17 events. The [independent audit](../../audits/crossed_fuses/README.md) proves coverage with 498 saved executions, using only Python’s standard library |
| `cegar.py --topo "$TA" -R 2 --dr 0 -N 16 $E` | FOUND: an order with no violation up to 16 events |
| `cegar.py` on `T_X` without `cc2` (`-N 18`), without `a2` (`-N 18`), without `c` (`-N 17`) | FOUND in each case: `T_X` is minimal in that sense |

The preceding bounded results originated from the earlier encoding. The saved 498-trace audit uses distinct worlds and verifies the environment at all represented times. The checker treats a quorum of decision-rank votes as an implicit delivery; its event bound does not include an explicit delivery or terminal observation. None of these SAT queries measures delivery depth.

A `FOUND` at a small `N` is weak evidence: on `fuse2` with `-N 16` the search returns an order in
which the hub follows only one fuse.

The direct-echo proposal can also be checked by adding `--direct-fast` to the original last-tuple voting configuration. This permits early delivery from direct rank-zero votes while the transfer obligation still requires a rank-one vote. On crossed fuses, the ten-event regression in `test_gen.py` has a direct `cc1` certificate: `f1,y,s` each echoed `v` and voted with the whole echo quorum in view. The last vote by `s` stays hidden. The central live quorum `x,y` echoed different values and sees no rank-one vote. Cascade fails with no exposed quorum participant. The same fixed execution satisfies the original voting rules and has no cascade violation with the added delivery permission disabled. This test concerns the stated change to the delivery rule alone.

```sh
python gen.py --topo "$TX" -R 2 --dr 1 -N 10 --guard uoo --trig dec --all-vote \
  --budget 1 --strict --common-view --direct-fast --viol cascade
```
