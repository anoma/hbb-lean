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

## An order-free fast path: `ea.py` and `ea_exec.py`

`ea.py` checks the "echo-anchored" rules of `docs/depth-gap.md` Section 15.3 (budget one, at most
one exposed participant, common final view). Its header states the rules; `--opts` switches parts
off. `ea_exec.py NAME` checks one execution written out in the file, for executions too long for the
search. `TA` and `TX` as above.

| Command | Result |
|---|---|
| `ea.py --topo "$TX" -N 15` | UNSAT (7 min): no violation of the three guarantees; `-N 16` does not finish in 10 min |
| `ea.py --topo "$TA" -N 23` | UNSAT (3 min) |
| `ea.py --topo fuse2 -N 18` | UNSAT (35 s) |
| `ea.py --topo "$TX" -N 17 --viol agree`, `--topo "$TA" -N 20 --viol agree` | UNSAT (1 min, 30 s): Agreement |
| `ea.py --topo T -N 13 --viol fast` for `"$TX"`, `"$TA"`, `fuse2` | UNSAT: every fair run with one proposal and a live quorum delivers from `D` votes, at depth 4 |
| `ea.py --topo "$TX" -N 16 --opts novoidS,novoidD,novoidT` | SAT: without the voiding rules the copied vote of Section 13.3 blocks |
| `ea.py --topo "$TA" -N 17 --opts nowait`, `-N 17 --opts anytrig`, `-N 19 --opts mixT`, `-N 19 --opts deadok` | SAT: each of these rules is needed on `T_A` |
| `ea_exec.py race` | accepted: a fair 25-event execution on `T_X` that violates Cascade Termination. The rules are not correct |

## Ballot-style recovery: `br.py`

`br.py` checks the BR rules of `docs/depth-gap.md` Section 15.4 (budget one, at most one exposed
participant, common final view). Its header states the rules. `--prefix NAME` fixes the first events
to an execution written out in the file and leaves the continuation, the live set and the violation
to the search; `--viol none` asks only for a fair execution. `--opts` removes rules: `nodeadT`,
`nodeadD`, `Dafter`, and `evid0` (deaths counted in every view, which should make no difference).

| Command | Result |
|---|---|
| `br.py --topo "$TX" -N 14` | UNSAT (6 min): no violation of the three guarantees |
| `br.py --topo "$TA" -N 18` | UNSAT (9 min) |
| `br.py --topo fuse2 -N 19` | UNSAT (4 min) |
| `br.py --topo "$TX" -N 17 --viol agree`, `--topo "$TA" -N 21 --viol agree` | UNSAT (1 min, 2 min) |
| `br.py --topo T -N 13 --viol fast` for `"$TX"`, `"$TA"`, `fuse2` | UNSAT: every fair run with one proposal and a live quorum delivers from `D` votes, at depth 4 |
| `br.py --prefix race -N 26`, `--prefix slowv -N 26`, `--prefix fastw -N 26` | UNSAT (3 min, 5 s, 11 s) |
| `br.py --prefix split -N 24`, `--prefix fastv -N 22` | UNSAT (13 s, 2 min) |
| `br.py --prefix ta-lone -N 24`, `--prefix ta-slowv -N 24`, `--prefix ta-fastw -N 22`, `--prefix f2-fastv -N 20` | UNSAT (seconds) |
| `br.py --prefix P -N 22 --viol none` for each prefix | SAT: the prefix is accepted and extends to a fair execution |
| `br.py --prefix race -N 24 --opts nodeadT` | SAT: `T` votes must be able to die |
| `br.py --topo "$TA" -N 16 --opts nodeadD`, `--prefix ta-lone -N 22 --opts nodeadD` | SAT: so must `D` votes |
| `br.py --topo fuse2 -N 13 --opts Dafter` | SAT: Agreement fails if `D` is allowed after a promise of another value |
| `br.py --prefix race -N 24 --opts evid0`, `--topo "$TA" -N 15 --opts evid0` | UNSAT |

## Further budgets and free exposures: `brk.py`

`brk.py` is `br.py` with `--fast kf` direct rounds, `--slow ks` recovery rounds, `--budget b`
(with `--fusebudget` and `--mayexpose`), and `--ddeath member|cert`; its header states the rules,
and `docs/depth-gap.md` Section 15.5 the results. `--prefix NAME` and `--exact NAME` take
executions from `brk_execs.py`, which also re-reads the prefixes of `br.py`.

```
B2='--topo fuse3 --budget 2'
X='--budget 2 --fusebudget 1 --mayexpose f,g'
TGA='a=f.pab.pac.g; b=pab.pbc; c=pac.pbc; cc=f.pbc!f'     TGB='a=f.pab.pac; b=pab.pbc.g; c=pac.pbc; cc=f.pbc!f'
TGC='a=f.pab.pac; b=pab.pbc.g; c=pac.pbc.g; cc=f.pbc!f'   TGD='a=f.pab.pac.g; b=pab.pbc.g; c=pac.pbc; cc=f.pbc!f'
C='--slow 2 --ddeath cert'
```

| Command | Result |
|---|---|
| `brk.py --topo fuse2 -N 15`, `--topo "$TA" -N 14` | UNSAT, as `br.py` |
| `brk.py $B2 -N 14` | SAT: BR as stated fails with budget two |
| `brk.py $B2 -N 16 --slow 2`, `$B2 -N 16 --ddeath cert`, `$B2 -N 17 $C` | SAT: so does every variant with one direct round, as the kernel-checked bound requires |
| `brk.py $B2 -N 17 --fast 2`, `$B2 -N 17 --fast 2 --slow 2` | UNSAT (3.5 min, 2.5 min) |
| `brk.py $B2 -N 16 --fast 2 $C` | UNSAT (1 min) |
| `brk.py $B2 -N 20 --fast 2 --viol agree`, `$B2 -N 14 --fast 2 --viol fast` | UNSAT (4 min, 2 s): Agreement; delivery from `F2` votes at depth 5 |
| `brk.py --prefix f3-fast --budget 2 --fast 2 [--slow 2] -N 26`, `--prefix f3-lone ... -N 24`, `--prefix f3-slow1 --budget 2 --fast 2 -N 24`, `--prefix f3-slow2 --budget 2 --fast 2 --slow 2 -N 24` | UNSAT (seconds) |
| `brk.py --topo "$TGA" -N 15 $X`, `--topo "$TGD" -N 14 $X` | SAT: BR as stated fails with a free exposure |
| `brk.py --exact tgb-slow $X --viol cascade` (also with `--ddeath cert`) | accepted: a fair 16-event execution on `TGB` that violates Cascade Termination |
| `brk.py --prefix tga-fast $X -N 22`, `--prefix tga-fast $X --slow 2 -N 22` | SAT: the `member` rule fails, with one or two recovery rounds |
| `brk.py --prefix tgb-pre $X --ddeath cert -N 22` | SAT: one recovery round fails |
| `brk.py --topo T -N n $X $C` for `TGA`, `TGB` (15), `TGC`, `TGD` (14) | UNSAT (about 1 min each) |
| `brk.py --prefix tga-fast $X $C -N 24`, `--prefix tgb-pre $X $C -N 24` | UNSAT |
| `brk.py --topo "$TGA" -N 17 $X $C --viol agree`, `--topo "$TGA" -N 13 $X $C --viol fast` | UNSAT |
| `brk.py --topo fuse2 -N 16 $C`, `--topo "$TA" -N 16 $C`, `--topo "$TX" -N 13 $C`, and `--prefix P $C` for the nine prefixes of `br.py` | UNSAT |
| `gen.py --topo "$TGA" -R 2 --dr 1 -N 14 --guard uoo --trig dec --all-vote --budget 1 --common-view` (and `"$TGB"`) | UNSAT: `HBB4.Local` |

### Two row changes with a free exposure

Section 15.11 of `docs/depth-gap.md`. Two fuses and `g` may be exposed.

```
F3G1='L=q1.q2.q3; L1=q1.c.g!q1; L2=q2.c!q2; L3=q3.c!q3; O=c~'
F3G3='L=q1.q2.q3; L1=q1.c!q1; L2=q2.c!q2; L3=q3.c.g; O=c~'
F3GA='L=q1.q2.q3.g; L1=q1.c!q1; L2=q2.c!q2; L3=q3.c!q3; O=c~'
X3='--budget 3 --fusebudget 2 --mayexpose q1,q2,g'      (for F3GA: q1,q2,q3,g)
K='--fast 2 --slow 3 --ddeath cert'
TX='c=x.y; a1=f1.x.t; a2=f2.y.t; cc1=f1.y.s!f1; cc2=f2.x.s!f2'
XX='--budget 2 --fusebudget 2 --mayexpose f1,f2'
```

| Command | Result |
|---|---|
| `brk.py --topo "$F3G1" -N 16 $X3 --fast 1 $C`, the same for `"$F3G3"` | SAT: one direct round fails with two fuses exposed (UNSAT at 15) |
| `brk.py --topo "$F3GA" -N 14 $X3 --fast 1 $C` | UNSAT: too short for a quorum of four |
| `brk.py --topo T -N 17 $X3 --fast 2 $C` for `F3G1`, `F3G3`; `-N 16` for `F3GA` | UNSAT (about 2 min each) |
| `brk.py --topo fuse3 --budget 2 -N 17 $K`, `-N 19 $K --viol agree` | UNSAT (2 min, 12 s) |
| `brk.py --prefix P --budget 2 $K -N n` for `f3-fast` (26), `f3-lone`, `f3-slow1`, `f3-slow2` (24) | UNSAT; with `--viol none`, SAT |
| `brk.py --topo T -N 17 $X3 $K` for `F3G1`, `F3G3`, `F3GA` | UNSAT (about 1.5 min each) |
| `brk.py --topo "$F3G1" -N 18 $X3 $K --viol agree`, `--topo "$F3G3" -N 20 $X3 $K --viol agree` | UNSAT |
| `brk.py --topo T -N 15 $X3 $K --viol fast` for `F3G1`, `F3G3` | UNSAT: delivery from `F2` votes |
| `brk.py --topo T -N 16 $X3 --fast 2 --slow 2 --ddeath member`, `--fast 2 --slow 1 --ddeath cert` for `F3G1`, `F3G3` | UNSAT: the bound does not separate these from `$K` |
| `brk.py --topo "$TX" -N 14 $XX --fast 1 $C`, `--topo "$TX" -N 15 $XX $K` | UNSAT |

### Several quorums per learner

`brk.py` accepts learners with several quorums (`3@c1,c2,c3,c4` is every three of the four;
`--expand` prints the expanded topology, which `gen.py` also accepts) and `--after "p:z,..."`:
`p` may be exposed only in a history that already shows `z` exposed. Section 15.6 has the rules.

```
TH0='M=3@c1,c2,c3,c4'
TH1='M=3@c1,c2,c3,c4; du=z.c1.c2; dy=z.c3.c4!z'
X1='--budget 2 --fusebudget 1 --mayexpose z,c3,c4 --after c3:z,c4:z'
```

| Command | Result |
|---|---|
| `brk.py --topo "$TH0" -N 27`, `--topo "$TH0" -N 27 $C` | UNSAT (about 1.5 min each) |
| `brk.py --topo "$TH0" -N 26 $C --viol agree`, `-N 14 $C --viol fast`, `--prefix th0-fast $C -N 28` | UNSAT |
| `brk.py --topo "$TH1" -N 14 $X1`, `--topo "$TH1" -N 15 $X1 $C` | UNSAT (2 min, 3 min) |
| `brk.py --topo "$TH1" -N 18 $X1 $C --viol agree`, `-N 13 $X1 $C --viol fast` | UNSAT |
| `brk.py --prefix P $X1 [$C] -N n` for `th1-anchors` (28, 30), `th1-fastM` (26, 28), `th1-slowM` (28, 30) | UNSAT |
| the same with `--viol none --force "live:c1 live:c2 live:c4 expose:c3 del:M:v"` and the like | SAT: fair continuations with both exposures and a delivery exist |
| `gen.py --topo "$(brk.py --topo "$TH0" --expand)" -R 1 --dr 0 -N 15 --guard uoo --trig dec --all-vote --budget 1 --strict --common-view` | UNSAT: `HBB4.Local`, budget 0 |
| `gen.py --topo "$(brk.py --topo "$TH1" --expand)" -R 2 --dr 1 -N 13 --guard uoo --trig dec --all-vote --budget 2 --strict --common-view` | UNSAT: `HBB4.Local`, budget 1 |

#### A learner with several quorums that leaves the row

Section 15.13 of `docs/depth-gap.md`. `--opts anyF` lets every participant cast direct votes for
every learner (and obliges the live ones to), as the Lean rules of
`BallotRecoveryQuorums.lean` do; without it only members of some quorum of the learner vote.

```
TL='A=3@c1,c2,c3,c4!c1.c2; C=c1.c2.d'
```

| Command | Result |
|---|---|
| `brk.py --topo "$TL" -N 14 --budget 1 --mayexpose c1 $C --viol cascade` | SAT (1 s): `A` delivers from `{c1, c3, c4}`, its live quorum `{c2, c3, c4}` never does |
| `gen.py --topo "$(brk.py --topo "$TL" --expand)" -R 2 --dr 1 -N n --guard uoo --trig dec --all-vote --budget 1 --common-view`, `n = 13, 14, 15` | UNSAT: `HBB4.Local` |
| `brk.py --topo "$TH1" -N 13 $X1 $C`, and with `--opts anyF` at `-N 13`, `-N 14` | UNSAT (about 30 s, 30 s, 65 s) |
| `brk.py --topo "$TH1" -N 13 $X1 $C --opts anyF --viol fast`, `-N 17 $X1 $C --opts anyF --viol agree` | UNSAT |
| `brk.py --prefix P $X1 $C --opts anyF -N 28` for `th1-anchors`, `th1-fastM`, `th1-slowM` | UNSAT |
