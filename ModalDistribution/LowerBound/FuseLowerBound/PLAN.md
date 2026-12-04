# Depth lower bound — statement and plan

Two results live here.

* **The HBB4 special case is proved** (`HBB4.lean`, `hbb4_depth_lower_bound`,
  no `sorry`, standard axioms only — see `lake exe axiom-audit`). For every `D`
  there are a topology, an *exposure-based* correlation relation
  (a function of the pair of learners and of the set of participants exposed as
  non-sequential in the observed prehistory), a learner `L` and a proper
  `L`-quorum `Q` such that
  - (`Depth.lean`, `delivery_depth_of_usesOnly`) in every `BaseProtocol` model —
    on *any* topology and correlation — every `L`-delivery whose causal history
    lies inside `Q` has `worldDepth ≥ maxDepth(L) + 4`, hence `≥ D + 4` when
    `maxDepth(L) ≥ D`: a rank-`r` vote is at least `r+3` deep (`vote_depth`),
    the certificate clause of `Deliver?` sits above a rank-`maxDepth(L)` vote,
    and the fast path is closed because a participant outside `Q` is vacuously
    sequential in the delivering world's past without having echoed there
    (`no_fast_path_of_usesOnly`);
  - (`Witness.lean`, `hbb4_witness`) a causally monotone HBB4 model on that
    topology and correlation realizes `maxDepth(L) = D`, has `L ⋈ L` at every
    possible world, and `Q` `L`-delivers at `worldDepth = D + 4` exactly, so the
    bound is tight. (The `ThyAgreement` version, `LowerBoundAgreement/`, reads
    the vocabulary with the static budget `depthBound L = D`.)

  The witness: participants are `ℕ`; `a₀ = 0` is the only live participant and
  `Q = {0}`; `e₁, …, e_D` each have two causally incomparable `propose` events
  (values `0`, `1`, empty pasts). `a₀` runs `propose, echo, vote 0 … vote D,
  deliver` seeing only its own past (depth `D+4`, `Q`-only), then has `D+2`
  silent worlds, the `i`-th of which (for `i ≤ D`) first sees both proposals of
  `eᵢ`. Learner `l`'s quorums are the sets containing `0` and `l`; learners
  `a, b ≤ D` are correlated iff both are sequential in the observed prehistory
  (and every learner is self-correlated). The row of `L = 0` loses learner `i`
  at the `i`-th exposure, giving a chain with `D` row changes; no chain has more
  because rows are a function of the exposure level, which is monotone along
  `≪` and bounded by `D` (`depthChain_le`). The silent worlds after the
  delivery also make `L` correlated only with itself at the end of time, which
  is what keeps `Vote0!`-by-transfer from obliging `a₀` to vote for other
  learners.

* **Statement repaired (December 2026).** The general theorems used to assume
  infinitely many participants and values (`hP`, `hV`) and to ask that `env`
  cover all topologies. With infinitely many values no correct protocol exists
  (Liveness 1 would need infinitely many deliveries in a finite history;
  `Vacuity.lean`), so the theorems were vacuous. Now `Params` asks for `D + 1`
  distinct participants and `D + 2` distinct learners (`InjUpTo`); the theorems
  are stated on the fuse topology with the environment hypothesis local to it
  (`fuse_depth_lower_bound`, `fuse_depth_lower_bound_proposal`), with
  `depth_lower_bound(_proposal)` as existential repackagings; and the HBB4
  instance is a protocol on a given `(T, κ)` with `Completion σ T κ` assumed
  there only. The argument did not change. Remaining gap: no correct protocol
  has been exhibited, so non-vacuity rests on fair completion for HBB4 on the
  fuse topology. The bullets below predate the repair where they mention
  `hP`, `hV`, a global `henv`, or `Completion σ`; `docs/depth-gap.md` is the
  current account.

* **The general statement is proved too** (`Theorem.lean`, `depth_lower_bound`,
  no `sorry`, standard axioms only): for every correct protocol — a set of
  executions closed under locality (`local_closure`), free proposals
  (`propose_free`) and fair completion (`fair_completion`), with agreement on
  `EnvOK` executions and Liveness 1 and 2 on fair `EnvOK` ones — and every
  `D ≥ 2`, there are a topology and a causally monotone correlation relation on
  which every honest `Q`-only `L`-delivery (`HonestCone`: no member of `Q` has two
  incomparable events in the delivery's causal cone) has depth `≥ D`. The
  honesty hypothesis is necessary (see the docstring of `depth_lower_bound`).
  The protocol's environment assumptions `env` are abstract; the theorem needs
  them to follow from `EnvOK ∧ Coherent ∧ DepthLE D` and to imply `EnvOK`
  (`henv`, `henv'`).
  The construction (`Topology.lean`): hub `c`, fuses `q₁ … q_D` with
  `Q = {q₁, …, q_D}`, `Qᵢ = {qᵢ, c}`, `L ⋈ Lᵢ` iff `qᵢ` is sequential,
  `Lᵢ ⋈ Lⱼ` iff both fuses are; `EnvOK` reduces to "`c` and some fuse are
  sequential". The argument (`Proof.lean`): stage `1` fairly completes a lone
  proposal of `v₁ ≠ v` with `{q₁, c}` live, so `c` `L₁`-delivers `v₁`
  (Liveness 1); stage `j+1` fairly completes `E_j ∪ Y_{j+1}` with `{q_{j+1}, c}`
  live, where the schedule `Y` (`Schedule.lean`) adds the cone of `d` while never
  exposing the fuse that just became live, so Liveness 2 transfers `c`'s delivery
  to `L_{j+1}`; after `n+1 ≤ D` stages (`n` the depth of `d`) the whole cone has
  been added (an event outside `Y_{t+1}` sits above a chain of `t` fuse events)
  and `E_{n+1} ∪ d`'s cone is an `EnvOK` execution in which `L` delivers `v`,
  `L_{n+1}` delivers `v₁`, and `L ⋈ L_{n+1}` — contradicting agreement.

* **`ThyHBB4C` instantiates the protocol notion** (`HBB4Protocol.lean`), up to
  one assumption. The three groups of rules of `Examples/ThyHBB4C/Axioms.lean`
  are used as they stand: `executions := BackwardRules`, `env := EnvRules ∧
  CausalMonotonicity`, `fair := ThyLive ∧ ForwardRules`. Locality of the backward
  rules is one lemma, `backwardRules_of_cover`, from which `local_closure` and
  `propose_free` both follow. The protocol's delivery is `deliverSlow`;
  `Protocol.Correct` is `VM.agreementSlow/livenessOne/livenessTwoSlow` (agreement
  via `stripLive`). Fast deliveries are permitted events but outside the
  protocol's guarantees, since `seqQuorum` is not an environment the adversary
  provides. The one assumption is `Completion σ` (fair completion). Under it,
  `hbb4_protocol_depth_bound`: with budget `≥ B ≥ 2`, honest `Q`-only slow
  deliveries have depth `≥ B + 2` (`≥ B + 3` after a proposal).

* **The bound is `D + 1`, and why not more by this argument.** The adversary may
  number the fuses after seeing the execution (`Params.relabel`: the topology
  and `κ` are invariant). Putting the deliverer first saves a stage
  (`Y_covers_top`, `no_shallow_top`), which lifts the bound from `D` to `D + 1`.
  More generally the staged argument refutes a delivery `d` unless, for *every*
  ordering of the `D` fuses, `cone(d)` contains a causal chain visiting them in
  that order. `D` rounds in which every fuse acts, seeing the previous round,
  followed by the delivery, satisfy this at depth `D + 1`; so this topology and
  this argument cannot give more. HBB4's `D + 4` has, beyond that, the
  proposal, and two more quorum rounds (echo, and `D + 1` vote ranks rather than
  `D`): the cost of tolerating equivocation that changes no correlation row,
  which already at `D = 0` is Bracha's propose/echo/ready/deliver.

* **With a proposal: `D + 2`** (`depth_lower_bound_proposal`). For deliveries in
  branches where every event of the deliverer has a proposal strictly in its
  past (`AfterProposal`), the bound is `D + 2`: with the deliverer as first
  fuse, the chain the adversary waits for starts at depth `2` and ends strictly
  below the delivery. The proof uses only that the deliverer has no event of
  depth `1`. HBB4's remaining gap is then `2`.

* **One round of acceptors is not enough** (`OneRound.lean`,
  `one_round_impossible`). A separate argument, about equivocation that changes
  no correlation row. It assumes a stronger closure property,
  `Protocol.HidingCompletion` (fair completion in which the new events observe
  only a prescribed downward-closed set containing the live participants'
  events; compatible with `fair_observes`). On the topology of three acceptors
  with two-out-of-three quorums and all learners correlated, no correct protocol
  has, for two different values, deliveries backed by `{x, z}` and by `{y, z}`
  in which `x`, respectively `y`, acted without having heard from `z`. So
  "propose, a quorum echoes, deliver" cannot be available for two values.
  `one_round_depth` puts it in depth form: of two deliveries of different values,
  one has depth `≥ 4`. No row changes on this topology, so this is `D + 4` at
  `D = 0`, HBB4's own depth there, in a *both values fast* form. Since a
  protocol with budget `D` must also be correct on this topology, the bounds
  combine only as `max(D + 2, 4)`: one better than before at `D = 1`, nothing
  new for `D ≥ 2`.

* **Combining the two arguments did not work (attempted, no Lean).** The
  three-acceptor argument *drops* the shared acceptor's events from one side,
  which is possible only if the re-delivering quorum has not seen them: after a
  second round every member has seen every other's first-round event. The fuse
  argument instead *exposes* the shared participant, at one row change per
  round. A combined argument needs a quorum that can re-deliver after `D + 1`
  rounds while some shared, still-sequential participant's events are dropped;
  on every topology tried (fuses plus an anchor, two quorums for `L`, a chain of
  quorums, paired fuses) `correlationSeq` forces the two quorums to share a
  sequential participant whose later events carry the whole previous round.
  On the fuse topology itself the scheduling property gives nothing new: a
  blind re-delivery costs a fuse and saves a level.

* **Budget accounting: the gap to HBB4 is `1`, not `2`.** `D` is the number of
  fuses. Under `correlationSeq` one fuse always stays sequential, so the
  realized depth on the fuse topology is at most `D - 1`
  (`Params.depthLE_of_envOK`), and the theorems only need the protocol's
  environment assumptions to cover depth `D - 1`. For a protocol with budget
  `B` take `D = B + 1` fuses: the bounds are `B + 2`, and `B + 3` after a
  proposal (`hbb4_protocol_depth_bound`, `_proposal`). `ThyHBB4C` with budget
  `B` is correct on that topology and delivers at `B + 4` (propose, echo, ranks
  `0 … B`, deliver; not separately formalised as a witness there). So on the
  topology with `D` fuses HBB4 needs depth `D + 3`, against a bound of `D + 2`.

* **A protocol for the last round: not found.** Lowering HBB4's budget to
  `D - 2` on the `D`-fuse topology breaks Cascade Termination. For `D = 2`
  (budget `0`): `q₂` echoes both `v` and `w`; `L` delivers `v` from `q₁`, `q₂`;
  `c` and `q₂` deliver `w` for `L₂`; `c`, not yet seeing `q₂` exposed, votes
  `w` for `L₁` by transfer (allowed, not obliged). Now `L ⋈ L₁` and `{q₁, c}`
  is live, so `L₁` must deliver `v`, but `c` may switch only on a rank-`1` vote
  for `v`, which nobody is obliged to cast. A protocol saving the round would
  have to let a transferred vote be withdrawn once its source is exposed; no
  such protocol has been written down or checked.

## The statement, in words

For every protocol `Proto` over the HBB4 vocabulary `σ` that is *correct*
(agreement on all executions; Liveness 1 and 2 on fair executions), and every
`D ≥ 2`, there exist a topology `T` (quorum system per learner), a causally
monotone interpretation `ρ` (fixing `⋈` and `live` as functions of a
participant's local prehistory), a learner `L` and an `L`-quorum `Q`, such that in
every execution of `Proto` on `(T, ρ)`, every `L`-delivery whose event and
entire causal past are placed in `Q` has `worldDepth ≥ D`.

`worldDepth w = PreHistory.height w.time`: an event with empty past has depth 1;
otherwise depth is 1 + the maximum depth of the worlds in its past.

## Does this notion of protocol fit ThyHBB1–4?

Only after separating the three kinds of axiom the theories mix:

* *Local rules* — backward rules (`Echo?`, `Vote0?`, `VoteN?`, `Deliver?`'s
  certificate clause), `echoNonEquivocation`, `voteNonEquivocation`. Each is a
  property of an event and its own causal past, so "executions = histories all
  of whose events satisfy the backward rules" is closed under `local_closure`.
  (Whether an event is permitted does not depend on `live`, which is why locality
  is stated modulo `live`.)
* *Environment safety assumptions* — `correlationSeq`, causal/vote monotonicity,
  correlation symmetry/transitivity, and the fast path's end-of-time guarantee
  `⤒(l ⋈ l ⇒ □[[l]] seq)`. These are not local (they mention the whole history
  or all possible worlds). `correlationSeq` is `EnvOK`; monotonicity and
  symmetry/transitivity are properties of `κ`, which the theorem chooses; the
  fast-path guarantee would have to be folded into `EnvOK` or the fast path
  dropped for this exercise.
* *Liveness* — `ThyLive` (Knowledge, LiveAlways, LiveSeq) is `fair`; the forward
  rules are the protocol's *obligations*, i.e. what makes fair completions in
  which the protocol actually delivers exist. Showing `fair_completion` for
  HBB4 amounts to a general nonvacuity theorem (a fair execution extending any
  prefix, in which the forward rules are met) — plausible, in the spirit of
  `FiniteModel`, but a real theorem, not a triviality.

With that split, agreement is HBB4's agreement theorem on `EnvOK` executions and
the two liveness properties are its liveness theorems on fair `EnvOK` executions,
so ThyHBB4 (and, with their own rule sets, ThyHBB1–3) instantiate `Protocol`.
The statement has been adjusted accordingly: agreement and liveness are
required only of `EnvOK` (and fair) executions, and the theorem quantifies over
`EnvOK` executions on the chosen topology and correlation.

## Modelling decisions to assess

1. **What a protocol is.** `Protocol` is a set of complete executions plus two
   closure properties. Neither can be derived for an arbitrary set of models,
   and both are used by the intended proof:
   - `local_closure` (indistinguishability/grafting): a history whose events
     are each permitted — occur with the same participant and causal past in
     some execution on the same `(T, ρ)` — is an execution. This lets the
     adversary combine the `Q_a`-only branch and the `Q_i`-only branches, with
     shared participants acting on both (equivocating).
   - `fair_completion`: any execution plus a set `Live` of so-far-sequential
     participants (the ones `ρ` marks live) extends to a *fair* execution in
     which only `Live` acts further. This is how each "`Q_i` is obliged by
     liveness to deliver" step is invoked: complete the current prefix fairly
     with `Q_i`'s honest members live and everyone else silent, and apply
     Liveness 2 to the completion.
   `fair` is abstract. HBB4 itself encodes fairness through `ThyLive`
   (Knowledge, LiveAlways, LiveSeq); for an arbitrary protocol we only assume
   the liveness guarantees hold on whatever `fair` means. If you prefer a
   concrete protocol notion (e.g. a per-participant permission relation
   `allowed : P → PreHistory → Event → Prop` with executions = all locally
   permitted histories, and an explicit fairness definition), both closure
   properties become theorems rather than fields.

2. **Where `⋈` and `live` live.** Both are read off `Model.predInterp`, a function
   of `(participant, local prehistory)`. The theorem chooses only the correlation
   part `κ` (`Correlation`) and restricts to executions carrying it
   (`executionsOn`); the `live` designation is free, so auxiliary executions in
   the proof can have different live sets, and locality is required modulo
   `live`. Causal monotonicity of `κ` is `CausalMonotonicity M σ` for every
   model carrying `κ`. (Confirmed: `⋈` is a function of the observed prehistory.)

3. **The end-of-time subtlety.** Liveness 2 requires `a ⋈ b` at every *final*
   world, and final worlds see the whole history. The adversarial `⋈`
   ("`L_i` disconnects once an equivocation in `Q_i ∩ Q_a` has been observed")
   must therefore be arranged so that, in the completion used at step `i`, the
   equivocations that would disconnect `L_i` are *not yet in the history*. This
   forces the proof to build the `Q_a` branch layer by layer alongside the
   `L_i` branches rather than assuming the whole `a`-delivery is present from
   the start, and it is why the bound is on the depth of the `a`-delivery: an
   `a`-delivery of depth `d` exposes at most `d` layers of `Q_a`, and the
   argument shows a disagreeing `L_i`-delivery survives for some `i ≤ d` when
   `d < D`. The statement does not commit to this; it is a proof concern, but
   it is the one most likely to force a change of statement, so it is worth
   confirming now that the intended `⋈` really is a function of the observed
   prehistory in this sense.

4. **Cardinalities.** *Superseded.* The construction needs `D + 1` distinct
   participants and `D + 2` distinct learners/values (learners and values share
   `S.Value`), and the theorems now ask for exactly that (`InjUpTo`). The former
   hypotheses `hP`, `hV` (infinitely many of each) made the statement vacuous;
   see the note on the repair above.

5. **`D ≥ 2`.** Kept as in the informal statement; the construction may or may
   not need it (with `D = 1` the claim is that a `Q`-only `L`-delivery cannot be
   an initial event, which may hold for other reasons).

## Intended proof (sketch, following the informal argument)

Fix `D`. Learners `a, L_1, …, L_D`; quorums `Q_a` and `Q_i` with `Q_i ∩ Q_a`
pairwise disjoint across `i` and each `Q_i` having a private honest part.
`⋈` at prehistory `h`: `L_i ⋈ x` for `x ≠ L_i` iff no equivocation by a member of
`Q_j ∩ Q_a` with `j ≤ i` is visible in `h`; all `L_j` with `j > n` remain
correlated with each other and with `a` once layers `≤ n` are exposed.

Suppose an execution has an `a`-delivery of depth `d < D` using only `Q_a`.
Its causal past decomposes into layers by depth; the members of `Q_i ∩ Q_a`
act at layer `i`. Build, by grafting, an `L_1`-delivery of `v_1 ≠ v_0` using
only `Q_1` (Liveness 1 on a fair completion in which `Q_1` is live and `v_1` is
the only proposal *visible on that branch*; locality makes `Q_1`'s honest
members behave as in that completion). Then for `i = 2, …`: graft the layer
`i-1` of the `a`-branch and the `L_{i-1}`-delivery into a prefix in which
`Q_i` is live; at the end of its fair completion only layers `< i` are visible,
so only `L_j` with `j < i` are disconnected, `L_{i-1} ⋈ L_i` still holds, and
Liveness 2 obliges `Q_i` to `L_i`-deliver `v_1`. Since `d < D` the `a`-branch
runs out of layers before the `L_i` run out, so some `L_i ⋈ a` survives to the
end of a completion containing both the `a`-delivery of `v_0` and an
`L_i`-delivery of `v_1`, contradicting agreement.
