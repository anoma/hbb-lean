# fuse_check: bounded model checking on the fuse topology

`enc.py` encodes, as a SAT problem, the question "is there an execution with at most `N` events,
of a given variant of the HBB4 rules on the fuse topology with `D` fuses, that satisfies the
environment assumption and fairness and violates Agreement, Happy Termination or Cascade
Termination?".  It needs Python 3 and `python-sat` (`pip install python-sat`).  The model and the
options are described at the top of `enc.py`; the reasoning these checks support is in
`docs/depth-gap.md`, Section 10.3 (the driver variant).

The driver candidate tested here (`--hf all --uoo drv --trig voteseq`) cannot be completed fairly.
`HBB4.DriverCandidate.no_protocol` (`ModalDistribution/LowerBound/DriverCompletion.lean`) proves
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
