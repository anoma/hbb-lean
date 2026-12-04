# Heterogeneous Broadcast in Lean 4

A Lean 4 formalization of the paper "Heterogeneous trust in reliable broadcast via modal logic and history structures". This repository contains mechanically verified proofs of four broadcast algorithms using history structures and modal logic.

**Update 10: an exact quorum formula and infinite payloads on constant total correlation.**
For one quorum system used by every learner, the original nonvacuous optimum
is two at the hub/pair boundary, three when every triple quorum intersection
has at least two participants, and four otherwise. The test takes
`O(b³ n)` bit operations on a normalized quorum basis of size `b ≤ 2^n`.
The same formula is checked for `Nat` payloads and agrees with every finite
payload type with at least two values. One executable selector returns
optimal rules in every branch, with all original contracts and an actual
depth-three fast run in the same protocol. General changing-exposure classification and its countable
payload compiler remain open. Joint learner/payload restriction and
uncountable payload enumeration have separate checked obstructions.
[Classification](docs/constant-total-classification.md) ·
[Countable compiler](docs/countable-constant-total-compiler.md) ·
[Results and remaining scope](docs/remaining-questions-results.md)

The following update sections retain their historical scopes.

**Update 09: finite payload-target cutoff.** A checked computable threshold
bounds how many distinct payloads must be scored at each candidate depth.
The executable reduced search computes the same original optimum and
returns the same optimal slow/fast protocol. It retains the full ambient
learner/value type and all allowed proposals. Two-payload sufficiency and
exact infinite-payload compilation remain open.
[New bound, search and proof](docs/payload-target-cutoff.md)

**Update 08: exact finite optimum with an actual depth-three fast path.**
The synthesized protocol now has an honest all-live fast witness with exactly
one proposal, in addition to the original optimal slow targets and all
original contracts. Pruning and startup enrichment preserve the computed
number and remain executable. Only the exposure-only two-value/infinite-value
reduction remains open.
[New construction, checked proof and remaining issue](docs/optimal-fast-witness.md)

The following update sections retain their historical scopes.

**Update 07: exact computation for every finite exposure table.** A
terminating finite search now computes the original protected worst-target
optimum with changing correlation rows, arbitrary finite quorum systems and
individual budgets. One explicit compiled protocol attains the answer with
original correctness, hiding completion, `ThyLive`, and all five fast
contracts. The lower bound applies to all original correct hiding protocols.
Exposure-only binary/infinite-value sufficiency and a general one-proposal
depth-three fast witness remain open.
[Formula, compiler, checked proofs and remaining work](docs/changing-exposure-depth.md)

The update notes below describe earlier scopes; update 07 supersedes their
open finite-exposure computation and synthesis questions.

**Update 06: exact synthesis with fixed protected exposure rows.** Only
protected rows and their related rows need be fixed. Unrelated unprotected
rows may change and have positive budgets. Zero protected budgets suffice.
The finite optimizer returns the original optimum and runnable rules with
all original contracts and the fast path. A checked two-participant example
passes the new scope test and fails update 05's test. General changing
protected rows and exposure-only binary sufficiency remain open.
[New scope, algorithm and proofs](docs/protected-exposure-depth.md)

**Update 05: exact synthesis for fixed admitted exposure rows.** A finite
check selects this class, including every zero-budget exposure instance.
The compiler now handles non-total correlation and empty rows while retaining
individual budgets, the exact original environment, the protected objective,
hiding completion, `ThyLive`, and the original fast path. Its returned depth
is the original optimum; the same protocol has a depth-three honest fast
witness. General changing admitted rows and exposure-only binary sufficiency
remain open. [New algorithm and checked endpoints](docs/static-exposure-depth.md)

**Update 04: exact finite synthesis on constant total correlation.** A
terminating finite search now computes the original instance optimum for
finite participants and values, arbitrary quorum systems, individual budgets
and a designated finite protected learner list. Its output parameterizes
runnable rules attaining every target, with the exact original environment,
correctness, hiding completion, `ThyLive` and `FastGuarantees`, plus an all-live
one-proposal honest fast witness at depth three. The proof
normalizes arbitrary optimal witnesses into a finite syntax search and
discharges the search's completeness premise. The general changing-exposure
case and exposure-only binary sufficiency remain open.
[Algorithm, exact scope and proofs](docs/finite-exposure-depth.md)

**Good-case delivery depth.** The combined frozen-row recovery protocol supports
arbitrary proposed values, a finite learner pool, separate learner budgets and
the original fast path. With the original environment-stability and null-
invariance hypotheses, and invariance under the specified slow-delivery recoding,
it has hiding completion and a fair single-proposal slow witness of depth
`max(1,B(a))+3` for every protected learner, value and nonsingleton quorum.
Exposure-based correlations satisfy the recoding condition. A delivery-sensitive
matching clock satisfies the original generic hypotheses but forces `B+4`.
The positive-budget `B+3` bound is sharp in the worst topology, while a
value-symmetric star has exact instance optimum two, even with one actual row
change. The earlier finite-history characterization is now accompanied by the
terminating finite-exposure algorithm in update 07.
[All six follow-up answers](docs/depth-gap.md) ·
[Combined theorem](docs/combined-recovery.md) ·
[Declarations and reproduction commands](docs/verification.md)

**Effective instance optimality.** No computable exact depth formula or effective
universally optimal local-rule compiler exists on the full class of computable
history-dependent correlations. A checked fixed-quorum, five-participant,
two-value, budget-one family has optimum three or five exactly according to
nonhalting or halting of an encoded finite machine. The correlation evaluator is
total and executable; the final undecidability step uses the classical halting
theorem. This does not settle the narrower finite exposure-table problem.
New exact positive cases are the crossed topology at four, a principal-quorum
topology at three, and a runnable fast-enabled star protocol at two with arbitrary
values and individual budgets. [Effective optimality, proofs and limits](docs/effective-topology-depth.md)

**Update 03: delivery-invariant computation.** A second reduction stays
invariant under delivery-label rewriting for every machine input. With four
participants, six fixed learners/values and budget one, the original slow
optimum is three for nonhalting and four for halting. A separate enumeration
argument excludes an effective compiler attaining that optimum. Another
computable invariant instance has optimum four although every binary payload
restriction admits depth three. The general finite exposure optimum, its
optimal executable compiler, and exposure-only binary sufficiency remain
unresolved. A new executable finite profile test characterizes the original
exposure environment under its stability premise.
[Results, exact scope and remaining questions](docs/delivery-invariant-depth.md)

**Knowledge restriction on this branch:** `ThyLive` permits Knowledge bodies
exactly `E`, `K E`, and `Q_l E`, where `E` is an event atom. This is an explicit
amendment to Figure 6's unrestricted scheme; finite histories and semantics are
unchanged. All HBB1–3 correctness claims retain their mathematical meaning and are kernel-checked.
[The finite-model theorem](ModalDistribution/Examples/ThyLive/FiniteModel.lean)
exhibits a model of the restricted shared theory containing a live performed
event. It establishes nonvacuity of `ThyLive`, not of every full protocol theory.
[The finite-history investigation](HBB4_FINITE_HISTORIES.md) records the obstruction
for unrestricted Knowledge and its historical provenance.

**HBB4 CM and VM (branch `test-lower-depth`):** On this branch `MaxDepth(l)`
counts row *changes* along a causal chain (one less than the chain length of the
main branch, so it can be `0`). Both theories deliver from a certificate at
rank `MaxDepth(l)` (there is no separate round cap on votes), and justify a
round-zero transfer by a single observed vote, at any rank, for some learner
`l'` correlated with `l` at the voting world (not a quorum). Votes carry
no source learner (`Vote(l, v, n)`), so the former Vote-source rule is folded into
`Vote0?`. Compared with the main branch this is two rounds fewer. A delivery may also be justified by the fast path — an echo for `v` from every
participant not yet seen to equivocate (every participant sequential in the
delivering world's past), together with the end-of-time guarantee that the
learner, if then correlated with itself, has a quorum sequential at the end of
time — whose safety rests on that guarantee rather than on depth. No separate
axiom is needed: the guarantee is part of the delivery rule.
Decision ranks are the realized `maxDepth` of the completed model (HBB4 is a
specification; `ThyAgreement` below is the implementable variant with a static
budget). Two coherence conditions are formalized: CM (causal monotonicity) and VM (vote
monotonicity: the observer's correlations of a learner hold at that learner's
round-zero votes and same-round switch votes; strictly weaker than CM, and
exactly what the proofs use). Agreement, Liveness 1 and Liveness 2 are proved
for both, with no `sorry` anywhere. The earlier SW and CW theories of this
branch were dropped once VM subsumed them; see PAPER_MAPPING.md.
The proofs require no three-quorum intersection axiom.
**ThyAgreement** ([`Examples/ThyAgreement`](ModalDistribution/Examples/ThyAgreement.lean))
is a generalization of HBB4 that keeps `ThyLive`, the correlation axioms and a
static, implementable depth budget `depthBound` (with `depthBound_dominates`),
assumes agreement, Liveness 1 and Liveness 2 as *axioms*, and assumes none of
HBB4's event rules (`echo…`, `vote…`, `deliver…`, kept commented out in its
`Axioms.lean`). `FromHBB4.lean` proves HBB4 (CM or VM) ⇒ ThyAgreement (CM or VM),
instantiating the budget with the realized depth. The depth lower bound does
**not** transfer: [`LowerBoundAgreement/`](ModalDistribution/LowerBoundAgreement/Theorem.lean)
proves the witness half (`agreement_witness`) and refutes the lower-bound half
(`agreement_depth_lower_bound_fails`) with a model that delivers at depth `1`.
[`ModalDistribution/LowerBound/`](ModalDistribution/LowerBound/PLAN.md) proves a
depth lower bound for this HBB4: for every `D` there are a topology and an
exposure-based correlation relation on which `Q`-only `L`-deliveries are at
least `D + 4` deep in every model realizing `maxDepth(L) ≥ D`, while a causally
monotone witness model realizes `maxDepth(L) = D` and delivers at exactly
`D + 4` (`hbb4_depth_lower_bound`, no `sorry`). The general theorem
(`fuse_depth_lower_bound`, `LowerBound/Theorem.lean`) proves, on a topology with
`D ≥ 2` "fuses", the bound `D + 1` for *every* correct protocol with depth budget
`D - 1` there — any set of executions closed under locality, free proposals and
fair completion that satisfies agreement and both liveness properties — for honest
`Q`-only deliveries, by grafting fairly completed branches, and `D + 2` for
deliveries that come after a proposal (`fuse_depth_lower_bound_proposal`);
`depth_lower_bound(_proposal)` are the existential repackagings. The statements
need only `D + 1` distinct participants and `D + 2` distinct values, so they
admit finite instances. With infinitely many distinct learners on the stated
fuse environment, no correct protocol exists (`LowerBound/Vacuity.lean`).
Finite nonvacuity is now proved by
`HBB4.Stable.finiteProtocol_correct`: the construction uses explicitly revised
retrospective voting guards and proves finite fair completion. The literal
abstract fuse bound is attained: `HBB4.Early.finite_depth_tight` gives an
unconditional correct protocol with a fair, live-quorum delivery at `B + 3`.
It reads rank-`B` votes as deliveries and requires observation of events from
silent participants too. `finiteProtocol_not_hiding_completion` proves the
precise limit of that stronger fairness. A separate kernel-checked protocol
in `OwnVoteRecovery.lean` and `OwnVoteWitness.lean` attains `B + 3` using the
original restricted `ThyLive` and `HidingCompletion`, with full correctness,
completion, standard coverage, and exact live-quorum witnesses. See
[`docs/own-vote-recovery.md`](docs/own-vote-recovery.md).

The finite all-topology question is also resolved under the original abstract
interface. [`docs/global-causal-early-delivery.md`](docs/global-causal-early-delivery.md)
explains the kernel-checked compiler for arbitrary globally causally monotone
correlation, including participant and event-history dependence. It covers
every standard budget-`B` environment and has exact `B + 3` witnesses. It uses
full observation and additional recovery environments that preserve `EnvOK`
but may exceed the budget or fail coherence; the measured witness may use
one of them. Those choices are permitted by the original theorem's one-way
coverage and its conclusion over all `Proto.env` executions. No all-topology
negative claim with a separately standard measured execution is made.

Adding `HidingCompletion` changes the answer. For every `B ≥ 1` and chosen
threshold `N ≥ 3`, four participants and two learners suffice to force depth
at least `N`, with globally causally monotone, globally coherent correlation
of depth at most one. `HidingClockExclusion.Finite.delivery_depth` checks the
universal exclusion; it needs neither correctness nor an environment assumption
on the measured execution. `ClockProtocol.lean` supplies a kernel-checked
correct protocol, explained in
[`docs/hiding-clock-bound.md`](docs/hiding-clock-bound.md), with the original `ThyLive` communication rules, hiding completion,
and fair standard witnesses at exact `N` for both values. The correlation
function explicitly examines the delivery atom and its causal depth.
Choosing `N=B+4` answers the proposed strengthened question; arbitrary larger
thresholds show why that answer alone does not establish HBB4 optimality.
At the matching threshold `N=B+4`, Section 9 of the same note also proves
hiding completion and exact attainment for the original HBB4 historical
forward rules. The complete `HBB4.Clock` protocol, hiding completion, and
matching fair witness are checked in `ClockHBB4Protocol.lean`.

If global causal monotonicity is omitted, an arbitrary minimum depth can also
be enforced directly through environment admissibility, as shown by
`EnvironmentFilter.lean` and the nonvacuity proof in
[`docs/environment-filter.md`](docs/environment-filter.md).

The proposed driver candidate cannot satisfy fair completion:
`DriverCompletion.lean` proves `HBB4.DriverCandidate.no_protocol` using a
finite permitted prefix and its historical voting obligation. The independent
backward-only conflict lemma is checked in `CappedVoteSafety.lean`.
[`docs/verification.md`](docs/verification.md) indexes the complete protocol
records, completion and correctness theorems, exact witnesses, and axiom audits.

See
[`docs/depth-gap.md`](docs/depth-gap.md) for a self-contained account of the
problem and these resolutions, and `LowerBound/PLAN.md` for historical
working notes.

**ThyHBB4C** ([`Examples/ThyHBB4C`](ModalDistribution/Examples/ThyHBB4C.lean),
paper-style presentation in [`docs/hbb4c.tex`](docs/hbb4c.tex)) is HBB4 with a
static depth budget, its axioms grouped into `BackwardRules`, `EnvRules` and
`ForwardRules`, and two delivery events. Slow deliveries satisfy agreement and
both liveness properties outright; fast deliveries agree with each other and
with slow ones for learners `l` with `⊨ l ⋈ l ⇒ □[l] seq` (`agreementFast_modal`).
`LowerBound/HBB4Protocol.lean` uses the three groups directly as the
`executions`, `env` and `fair` of a `Protocol` on a given topology and
correlation relation — locality, free proposals, fairness properties and
correctness are conditional on fair completion (`Completion σ T κ`). That
premise is **false** on the finite two-fuse topology: a ten-world prefix leaves
an old voting obligation that a later vote makes impossible to discharge
(`CompletionAnalysis.lean`). The counterexample also applies to every larger
budget on that same topology. The conditional lower-bound theorems remain
valid implications; they do not supply an unconditional original-HBB4 instance.

The separate `StableFairness`, `StableCompletion`, and `StableSaturation`
modules preserve the backward and environment rules, change the voting guards
explicitly, and prove finite completion and correctness on finite fuse
topologies. `BudgetDepth.slow_delivery_depth` proves the budgeted `B(l) + 4`
chain under backward rules alone. `Rounds.finite_exact_witness` attains it for
`B ≥ 1`, and `Stable.finite_live_exact_witness` places the same measured world
in a fair execution with exactly `Q` live. At `B = 0`, a one-fuse `Q` is a
singleton, and `AfterProposal` is impossible at every depth. The independent
zero-budget `Tri` completion and asymmetric depth-three protocol are checked
in `ZeroBudgetCompletion.lean` and `AsymmetricProtocol.lean`; see
[`docs/b0-analysis.md`](docs/b0-analysis.md).
(`Examples/ThyHBB4B` is the earlier ungrouped budgeted copy, now superseded.)
`MaxDepth` is the attained maximum of row changes along causal chains, not a
separate budget. The rules are semantic schemata over the existing model because
legality quantifies over natural-number ranks, while the formula syntax quantifies
over values. Neither histories nor satisfaction semantics change.
[The finite-model theorem](ModalDistribution/Examples/ThyHBB4/FiniteModel.lean)
checks a common four-event live execution for CM and VM with both liveness
premises. CM implies VM by a kernel-checked proof (`ProtocolCM.toVM`). The
formalization does not yet include a separating model proving the implication
strict. The separate
[52-event executable audit](audits/hbb4_cm/INVESTIGATION.md) additionally exercises
distinct learners and failure of three-quorum intersection.

## Reading the proofs

The canonical `agreement`, `livenessOne`, and `livenessTwo` theorems use explicit
participants and semantic observations. Their `_modal` corollaries express the
same results in the paper's notation. Shared equivalences in
[Properties/Satisfaction.lean](ModalDistribution/Logic/Properties/Satisfaction.lean)
connect the two presentations.

Three world domains matter: a **possible world** has a history preceding or equal
to the model history; an **actual event** belongs to that history; a **final world**
`finalWorld M p` evaluates a participant at the full history with the null event.
Theory validity ranges over possible worlds. `ObservedAt M w φ` witnesses an
actual causal predecessor of `w`; `OccursAt M p φ` witnesses an event somewhere
in the full history at participant `p`, without asserting it follows an observation.
`Occurs M φ` permits any participant. `Correlated` makes the world at which
correlation is evaluated explicit.

For the correlation comparison, start with HBB3's `correlation_global_allPast`
and HBB4's `CausalMonotonicity`. The former assumes correlation at every final
participant; the latter starts from correlation at a single possible world.
Both use the same `Correlated` predicate.

## What's in this repository?

This formalization includes:

- **Foundations (Section 2-3)**: History structures, prehistories, event-tuples, semifilters, and Kripke-style modal semantics
- **Modal Logic Framework (Section 4-5)**: Box/diamond modalities, quorum intersection properties, sequentiality, and liveness reasoning
- **Broadcast Algorithms**:
  - **ThyHBB1** (Section 6): Basic heterogeneous broadcast with unique proposals
  - **ThyHBB2** (Section 7): Improved protocol with non-equivocation
  - **ThyHBB3** (Section 8): Full protocol with correlation axioms
  - **ThyHBB4 (CM/VM)**: Capped rounds with two separately stated coherence conditions
- **Correctness Proofs**: Agreement, Liveness 1, and Liveness 2 properties for all four algorithms

### Repository structure

```
ModalDistribution/
├── Core/              # Foundation: prehistories, histories, semifilters, models
│   ├── Prehistory.lean
│   ├── History.lean
│   ├── Semifilter.lean
│   ├── Model.lean
│   └── ...            # Hand-rolled Set/Equiv infrastructure and tactics
├── Logic/             # Modal logic syntax, semantics, and axiom system
│   ├── Syntax.lean
│   ├── Semantics.lean
│   ├── AxiomSystem.lean
│   └── Properties/    # Satisfaction machinery, modalities, sequentiality, quorums
├── Examples/          # Broadcast algorithms and their proofs
│   ├── ThyLive.lean            # Liveness (Section 5.2)
│   ├── HBB.lean                # Axiom schemes shared by the three theories
│   ├── Counterexamples.lean    # Lemmas 4.2.1(3,4) and 4.2.3(3)
│   ├── ThyHBB1/                # Section 6
│   │   ├── Axioms.lean
│   │   ├── Safety.lean
│   │   ├── Uniqueness.lean
│   │   ├── Agreement.lean
│   │   ├── Liveness_One.lean
│   │   ├── Liveness_Two.lean
│   │   └── Correctness.lean
│   ├── ThyHBB2/                # Section 7
│   │   └── [similar, with Lemmas.lean in place of Safety/Uniqueness]
│   ├── ThyHBB3/                # Section 8
│   │   └── [similar, with Lemmas.lean in place of Safety/Uniqueness]
│   └── ThyHBB4/                # Corrected capped CM/VM protocols
│       ├── Depth.lean         # Exact finite MaxDepth
│       ├── Axioms.lean        # Shared rules and CM/VM axioms
│       ├── Semantics.lean
│       ├── Safety.lean        # Shared provenance and quorum lemmas
│       ├── StrictDepth.lean   # Strict row-inclusion chains
│       ├── Liveness.lean      # Capped progress and Liveness 1
│       ├── LivenessTwo.lean   # Shared transfer to a correlated learner
│       ├── CM.lean            # CM agreement and both liveness results
│       ├── VM.lean            # VM agreement and both liveness results; CM ⇒ VM
│       └── FiniteModel.lean   # Finite live protocol witness
└── AxiomAudit.lean    # Build-enforced axiom hygiene for the main theorems
```

See [PAPER_MAPPING.md](PAPER_MAPPING.md) for a detailed mapping between paper definitions/theorems and their Lean implementations; the same mapping is embedded in the sources (every anchored declaration's doc comment begins with `Paper: <item>.`). One representational choice to be aware of: prehistories are list-backed, realising the paper's inductive-datatype presentation rather than the quotiented set-theoretic definition — see the note in PAPER_MAPPING.md.

## Installation

### Prerequisites

You need:
1. **Lean 4** - A theorem prover and functional programming language
2. **elan** - The Lean version manager
3. **lake** - Lean's build tool (installed with Lean)

### Step-by-step installation (for paper readers new to Lean)

#### 1. Install elan (Lean version manager)

On Linux/macOS:
```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

On Windows, download and run [elan-init.exe](https://github.com/leanprover/elan/releases).

After installation, restart your terminal or run:
```bash
source ~/.profile  # or source ~/.bashrc
```

#### 2. Clone this repository

```bash
git clone https://github.com/anoma/hbb-lean.git
cd hbb-lean
```

(Or unpack the zip archive of this repository, if you have downloaded it from a DOI or other source.)

#### 3. Build and verify the proofs

```bash
# EITHER type
lake build
# OR (for informative verification announcements as each protocol is verified during the build) type
./build_with_announcements.sh
```
This builds the project **and verifies all proofs**. It will:
- Automatically install the correct Lean version (v4.24.0-rc1)
- Build and verify all formalized correctness proofs for ThyHBB1, ThyHBB2, and ThyHBB3

**What to expect during the build:**
- The project has no external dependencies beyond Lean itself, so the first build takes well under a minute on a typical machine
- You'll see messages like "✔ [13/38] Built ModalDistribution.Logic.Properties.Modalities (842ms)" as modules are being processed
- The build compiles 39 files total, which can be used to gauge build progress
- When you see modules from `ModalDistribution.Examples.ThyHBB1`, `ThyHBB2`, and `ThyHBB3` being processed, that's when the correctness properties (Agreement, Liveness 1, and Liveness 2) for each protocol are being verified
- Subsequent builds are much faster

**If the build completes without errors, all proofs are mechanically verified correct.** This means the correctness properties of all three broadcast protocols have been formally proven.

#### 4. (Optional) Install VS Code with Lean 4 extension

For the best experience viewing and stepping through proofs:

1. Install [Visual Studio Code](https://code.visualstudio.com/)
2. Open this repository in VS Code by running `code .` from the terminal in the repository directory
3. Install the "Lean 4" extension:
   - Click the "Extensions" icon in the VS Code sidebar (or press Ctrl+Shift+X / Cmd+Shift+X)
   - Search for "Lean 4"
   - Install the extension published by "leanprover"
   - **Note**: You may see a warning about installing extensions from unverified publishers. This is normal for first-time installation. The Lean 4 extension is the official extension from the Lean development team. You can verify this at the [official Lean installation page](https://lean-lang.org/install/)
4. Open any `.lean` file (e.g., `ModalDistribution.lean`) to see syntax highlighting and proof states
   - If prompted about opening in Restricted mode, you can choose either option

## How to explore the formalization

### For paper readers

If you're reading the paper and want to see how something is formalized:

1. Open [PAPER_MAPPING.md](PAPER_MAPPING.md)
2. Find the definition/theorem from the paper (e.g., "Definition 2.3.5")
3. Follow the file path to see the Lean code

Example: To see the Agreement proof for ThyHBB1 (Proposition 6.3.1), open `ModalDistribution/Examples/ThyHBB1/Agreement.lean`, or you may find the entry for that proposition in PAPER_MAPPING.md and click on its link, which will take you to the same place.

### In VS Code

1. Open a `.lean` file (e.g., `ModalDistribution.lean`)
2. Click anywhere in a proof
3. The "Lean Infoview" panel shows the proof state at that point
4. Hover over identifiers to see their types
5. Ctrl+click (or Cmd+click) on names to jump to definitions
6. Right click on terms to get a list of interactions

## License

This work is licensed under [CC-BY 4.0](LICENSE).
