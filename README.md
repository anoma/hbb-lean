# Heterogeneous Broadcast in Lean 4

A Lean 4 formalization of the paper "Heterogeneous trust in reliable broadcast via modal logic and history structures". This repository contains mechanically verified proofs of four broadcast algorithms using history structures and modal logic.

## Good-case delivery depth

HBB4CLocal, the local form of HBB4, delivers in the good case at causal depth
`B + 4`, where `B` bounds how often a learner's set of correlated learners may
change. For every correlation that does not read delivery events (under
HBB4CLocal's stability hypotheses), one protocol reaches `B + 3`, which some
topologies force, while keeping the original communication rules, hiding
completion, separate budgets, any value type and the fast path. When correlation may read delivery events, `B + 4` is forced
and HBB4CLocal is optimal.

The best depth of one fixed topology can be smaller, for example 2 on a star.
It is computed exactly by a terminating search for every finite exposure
table, which also returns optimal runnable rules. Under constant total
correlation with one quorum system it is 2, 3 or 4 by a direct quorum test,
for finite and `Nat` payloads alike. It is not computable once correlation
may inspect the event history: a halting reduction makes it 3 or 5 (3 or 4
inside the delivery-invariant class).

[`docs/depth-gap.md`](docs/depth-gap.md) states every result with its Lean
declaration, explains the model, and lists what remains open.
[`docs/verification.md`](docs/verification.md) maps each claim to its Lean
declaration.

**Knowledge restriction:** `ThyLive` permits Knowledge bodies
exactly `E`, `K E`, and `Q_l E`, where `E` is an event atom. This is an explicit
amendment to Figure 6's unrestricted scheme; finite histories and semantics are
unchanged. All HBB1–3 correctness claims retain their mathematical meaning and are kernel-checked.
[The finite-model theorem](ModalDistribution/Examples/ThyLive/FiniteModel.lean)
exhibits a model of the restricted shared theory containing a live performed
event. It establishes nonvacuity of `ThyLive`, not of every full protocol theory.
[The finite-history investigation](HBB4_FINITE_HISTORIES.md) records the obstruction
for unrestricted Knowledge.

**HBB4 CM and VM:** `MaxDepth(l)`
counts row *changes* along a causal chain, so it can be `0`. Both theories
deliver from a certificate at rank `MaxDepth(l)` (there is no separate round
cap on votes), and justify a round-zero transfer by a single observed vote, at
any rank, for some learner `l'` correlated with `l` at the voting world (not a
quorum). Votes carry no source learner (`Vote(l, v, n)`). A delivery may also
be justified by the fast path — an echo for `v` from every participant not yet
seen to equivocate (every participant sequential in the delivering world's
past), together with the end-of-time guarantee that the learner, if then
correlated with itself, has a quorum sequential at the end of time — whose
safety rests on that guarantee rather than on depth. No separate axiom is
needed: the guarantee is part of the delivery rule. Decision ranks are the
realized `maxDepth` of the completed model (HBB4 is a specification;
`ThyAgreement` below is the implementable variant with a static budget). Two
coherence conditions are formalized: CM (causal monotonicity) and VM (vote
monotonicity: the observer's correlations of a learner hold at that learner's
round-zero votes and same-round switch votes; implied by CM, and exactly
what the proofs use). Agreement, Liveness 1 and Liveness 2 are proved
for both, with no `sorry` anywhere. The proofs require no three-quorum
intersection axiom; see PAPER_MAPPING.md.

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

**ThyHBB4C** ([`Examples/ThyHBB4C`](ModalDistribution/Examples/ThyHBB4C.lean),
paper-style presentation in [`docs/hbb4c.tex`](docs/hbb4c.tex)) is HBB4 with a
static depth budget, its axioms grouped into `BackwardRules`, `EnvRules` and
`ForwardRules`, and two delivery events. Slow deliveries satisfy agreement and
both liveness properties outright; fast deliveries agree with each other and
with slow ones for learners `l` with `⊨ l ⋈ l ⇒ □[l] seq` (`agreementFast_modal`).
`LowerBound/HBB4Analysis/HBB4Protocol.lean` uses the three groups directly as the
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
`Examples/ThyHBB4B` is an ungrouped budgeted copy that nothing uses.
`MaxDepth` is the attained maximum of row changes along causal chains, not a
separate budget. The rules are semantic schemata over the existing model because
legality quantifies over natural-number ranks, while the formula syntax quantifies
over values. Neither histories nor satisfaction semantics change.
[The finite-model theorem](ModalDistribution/Examples/ThyHBB4/FiniteModel.lean)
checks a common four-event live execution for CM and VM with both liveness
premises. CM implies VM by a kernel-checked proof (`ProtocolCM.toVM`). No separating model shows the implication is strict. The separate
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
│   └── ThyHBB4/                # Capped CM/VM protocols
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
└── LowerBound/        # Delivery-depth bounds, protocol constructions and optimal-depth computation (see docs/depth-gap.md)
    ├── FuseLowerBound/      # Framework and the fuse-topology lower bound; its HBB4 special case
    ├── HBB4Analysis/        # Original HBB4 rules: budget depth, completion counterexample, stable and last-tuple fairness
    ├── FiniteHistories/     # Shared finite-history constructions: saturation, observation layers, quorum rounds, environments
    ├── SyntaxTransport/     # Relabelings and automorphisms of histories, event labels and payloads
    ├── EarlyDelivery/       # B + 3 under full observation: early delivery and the globally causal compilers
    ├── Recovery/            # B + 3 recovery protocols: own-vote, frozen-row, heterogeneous, pooled, universal
    ├── Clocks/              # Hiding and matching clocks and the environment filter: correlation that reads deliveries
    ├── TopologyOptimum/     # The optimum of one topology: finite-history criterion and exact small instances
    ├── Uncomputability/     # Halting reductions showing the optimum is not computable in general
    ├── ExposureCorrelation/ # Exposure-based correlation: profile environments, fixed rows, row codes
    ├── ContinuationKernel/  # Finite continuation guard deciding seed safety under unbounded continuations
    ├── SeedCompiler/        # Seed-ready and seed-class compilers for total correlation and fixed rows
    ├── SeedSearch/          # Finite seed search, witness extraction and the protected optimum
    ├── GuardedRecovery/     # Guarded learner-indexed recovery compiler for changing exposure rows
    ├── ExposureOptimum/     # Exact optimum search for finite changing exposure tables
    ├── PayloadCutoff/       # Computable payload cutoff for the exposure-table search
    └── ConstantTotal/       # Constant total correlation: the quorum formula and its optimal compilers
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
- Automatically install the Lean version pinned in `lean-toolchain`
- Build and verify all formalized proofs: the correctness of ThyHBB1–ThyHBB4 and every delivery-depth result in `ModalDistribution/LowerBound/`

**What to expect during the build:**
- The project has no external dependencies beyond Lean itself
- You'll see messages like "✔ [13/38] Built ModalDistribution.Logic.Properties.Modalities (842ms)" as modules are being processed
- When you see modules from `ModalDistribution.Examples.ThyHBB1`, `ThyHBB2`, and `ThyHBB3` being processed, that's when the correctness properties (Agreement, Liveness 1, and Liveness 2) for each protocol are being verified
- Subsequent builds are much faster

**If the build completes without errors, all proofs are mechanically verified correct.**

Then check that no proof depends on `sorry` or on an axiom beyond Lean's standard ones:

```bash
lake exe axiom-audit
```

This checks that every declaration in the library depends only on `propext`, `Classical.choice` and `Quot.sound`.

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
