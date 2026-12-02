# Verification and resolution record

Date: **2026-12-02**.

This records the resolution of the issues explicitly listed in Sections
11.1–11.5 of the original `docs/depth-gap.md` handoff (commit `d680477`). The
revised [`depth-gap.md`](depth-gap.md) states the definitions, results, scope,
and proof level for each question. The repository includes the complete Lean
developments, mathematical proof notes, and fixed finite certificates.

## 1. Original issue-to-result map

| Original issue | Resolution | Evidence and proof level |
|---|---|---|
| §11.1: Prove original HBB4 fair completion on finite fuse topologies, or establish nonvacuity another way | Original completion is false. A ten-world prefix on three participants and four values has no fair extension. The same topology refutes completion for every budget at least one. A separately defined retrospective fairness theory has unconditional finite completion and correctness. | Kernel-checked `CompletionCounterexample.not_completion`, `not_completion_of_budget`, and `HBB4.Stable.finiteProtocol_correct`; see [`CompletionAnalysis.lean`](../ModalDistribution/LowerBound/CompletionAnalysis.lean) and [`StableSaturation.lean`](../ModalDistribution/LowerBound/StableSaturation.lean). |
| §11.2: Attain `B+3` on the fuse topology using the original communication guarantee | A protocol with exact own-vote compatibility, rank-`B−1` delivery certificates, and one recovery rank attains `B+3` with the original restricted `ThyLive` and hiding completion. | Complete hand construction in [`own-vote-recovery.md`](own-vote-recovery.md), using kernel-checked certificate and permission lemmas. The stronger-observation abstract construction is separately kernel-checked as `HBB4.Early.finite_depth_tight`. |
| §11.3: Find a stronger topology or argument; account for the abstract fairness interface | Under the original five-field interface and its one-way environment coverage, the finite globally causal `B+4` strengthening is false. A general protocol has exact `B+3` witnesses; its fairness includes full observation and its measured witness may use an additional nonstandard recovery environment. | Complete hand construction in [`global-causal-early-delivery.md`](global-causal-early-delivery.md), using checked positive-budget and zero-budget certificate lemmas. |
| §11.3: Add hiding completion and establish the requested bound and an HBB4 instance | For every `B≥1` and prescribed `N≥3`, four participants and two learners suffice to force depth at least `N`. Correlation is globally causal, globally coherent, and has depth at most one. A padded protocol attains `N`; original HBB4 has hiding completion and attains the matching instance `N=B+4`. | Universal exclusion and correlation properties are kernel-checked in [`HidingClockExclusion.lean`](../ModalDistribution/LowerBound/HidingClockExclusion.lean) and [`HidingClock.lean`](../ModalDistribution/LowerBound/HidingClock.lean). Complete attaining-protocol and original-HBB4 completion hand proofs are in [`hiding-clock-bound.md`](hiding-clock-bound.md). |
| §11.4: Strengthen the zero-budget `Tri` result to exclude a single shallow delivery | False: a distinguished-value protocol with hiding completion admits a depth-three delivery. | Complete protocol and proof in [`b0-analysis.md`](b0-analysis.md). |
| §11.4: Establish HBB4 hiding completion on `Tri` | Holds with finite sorts, constant total correlation, budget zero, and the faithful event vocabulary specified in the proof. | Complete hand proof in [`b0-analysis.md`](b0-analysis.md), using checked `HBB4.ZeroBudget` vote and echo-certificate uniqueness lemmas. |
| §11.4: Relate the zero-budget question to published broadcast round bounds | The cited bounds have different termination premises and latency quantifiers. They do not imply the proposed single-cone exclusion. | Primary-source comparison in [`depth-gap.md`, Section 10.4](depth-gap.md#104-other-topologies-and-the-published-round-bounds). |
| §11.5: Formalize budgeted slow-delivery depth and exact fuse witnesses | The bound is `B(l)+4`. Exact honest quorum-only `AfterProposal` witnesses exist for every `B≥1`; the one-fuse `B=0` version is impossible at every depth because its quorum is a singleton. | Kernel-checked [`BudgetDepth.lean`](../ModalDistribution/LowerBound/BudgetDepth.lean). A fair exact witness with exactly the quorum live is checked in [`StableWitness.lean`](../ModalDistribution/LowerBound/StableWitness.lean). |

The main question in the original document uses the abstract `Protocol`
interface. The added hiding-completion question is answered for the original
positive-budget setting; the original zero-budget issue list concerns `Tri`
and is answered at that scope. No unrestricted all-topology zero-budget
hiding theorem is claimed.

The new arbitrary-threshold construction also corrects an inference in the
original document: the existence of a stronger topology alone does not prove
that `B+4` is a universal optimum. Arbitrary history-dependent correlation
can impose any chosen threshold. At `N=B+4`, the separate HBB4 completion
argument supplies a matching instance; for `N>B+4`, that original-HBB4 hiding
completion premise fails instead.

## 2. Lean build and axiom audit

The pinned toolchain is `leanprover/lean4:v4.24.0-rc1`, with no external Lean
dependencies. The checked executable reported:

```text
Lean (version 4.24.0-rc1, x86_64-unknown-linux-gnu,
commit 919e297292280cdb27598edd4e03437be5850221, Release)
```

From the repository root:

```sh
lake build
```

Final result: **exit status 0; build completed successfully, 128 jobs**.
The root module imports all new proof modules, including both clock modules
and the formerly standalone `Vacuity` module.

[`AxiomAudit.lean`](../ModalDistribution/AxiomAudit.lean) has **164 executable
`#guard_msgs` blocks**. Their checked outputs permit only `propext`,
`Classical.choice`, and `Quot.sound`; several clock theorems use only
`propext`. The audit includes both the generic arbitrary-threshold exclusion
and its explicit `Fin 4`/`Fin 2` instance. The build succeeds only when these
printed axiom sets match their guards.

No `sorry`, `admit`, `sorryAx`, or custom `axiom` declaration was introduced.
Protocol and environment assumptions remain explicit theorem arguments or
fields of proposition-valued structures; they are not Lean axioms.

## 3. Executable finite certificates

All four commands below completed with exit status zero. They verify fixed
certificates; they do not depend on a random search finding a model.

```sh
python3 scripts/check-hub-follows.py --fixture audits/hub_follows/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/quorum-counterexample.json
python3 scripts/check-own-compatible.py --fixture audits/own_compatible/recovery.json
```

| Certificate | Actual worlds | Verified result | Knowledge obligations checked |
|---|---:|---|---:|
| Hub follows | 38 | Cascade Termination fails for learner `L₃`, value `0`, at both live participants | 1,192 |
| Preferred Fast0, unrestricted voters | 59 | Cascade Termination fails for learner `L₃`, value `1`, at both live participants | 1,926 |
| Preferred Fast0, quorum voters | 50 | The same Cascade failure survives the quorum-voter restriction | 1,674 |
| Own-compatible recovery | 55 | Both live participants deliver the previously blocked value `0` for `L₃` | 1,838 |

The recovery certificate verifies one execution. Its output explicitly says
`universal_correctness_claim: false`; universal correctness follows from the
separate complete hand construction and its checked lemmas. The Python
certificate results are not presented as Lean theorems.

## 4. Formalization boundaries

The compiled development includes the original-completion counterexample,
the repaired finite completion and protocol, the abstract early-delivery
protocol, all requested budgeted depth and exact-witness theorems, certificate
safety, local voting permission, zero-budget batch safety, the per-model
correlation filter, and the globally causal hiding-clock exclusion.

The complete weak-communication fuse protocol, generic all-topology compiler,
zero-budget protocol constructions, padded clock protocol, and matching
original-HBB4 clock completion have mathematical proofs in the linked notes.
Their full `Protocol` records are not claimed to be encoded in Lean. No
remaining proof premise in those notes is silently treated as established
by a finite checker or by the build.

Historical plans and earlier investigation files remain historical records.
The current resolution and verification status is given by
[`depth-gap.md`](depth-gap.md) and this file.
