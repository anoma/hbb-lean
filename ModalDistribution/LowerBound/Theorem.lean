import ModalDistribution.LowerBound.Proof

/-!
# The depth lower bound

See `Statement.lean` for the notion of protocol, `Topology.lean` for the fuse
topology, and `Proof.lean` for the argument.

The theorems come in two forms.

* `fuse_depth_lower_bound` and `fuse_depth_lower_bound_proposal` are stated on the
  fuse topology `(π.T, π.κ)` of a given `π : Params S P`. They are the results.
* `depth_lower_bound` and `depth_lower_bound_proposal` package them existentially
  ("there are a topology, a correlation relation, a learner and a quorum such
  that …"), from the assumption that there are `D + 1` distinct participants and
  `D + 2` distinct values.

## Why the hypotheses are finite and local

Two features of the statements are deliberate.

*Finitely many participants and values.* `Params` asks for `D + 1` distinct
participants and `D + 2` distinct learners and nothing more. An earlier version
assumed infinitely many of each. Values double as learners and histories are
finite, so with infinitely many learners Liveness 1 obliges a live participant to
deliver for infinitely many of them, which is impossible: under that assumption
no correct protocol exists, and the theorem was vacuous (`Vacuity.lean`). For the
same reason the theorems say nothing when `P` or `S.Value` is infinite; they are
about finite sets of participants and values.

*The environment hypothesis is local to the topology.* The protocol is asked to
accept (`Proto.env`) the models **on `(π.T, π.κ)`** that satisfy
`correlationSeq`, coherence and the depth bound `D - 1`; nothing is asked about
other topologies or correlation relations. This is weaker than asking it of all
models, hence the theorem is stronger, and it matters: on the fuse topology the
realized depth is at most `D - 1` in every `EnvOK` model
(`Params.depthLE_of_envOK`), so a fair completion never leaves the budget, whereas
for an arbitrary correlation relation a completion may change rows further and a
budgeted protocol such as `ThyHBB4C` need not have fair completions at all.

Whether the theorems are non-vacuous comes down to whether some correct protocol
exists on the fuse topology with finitely many participants and values. None has
been exhibited. `ThyHBB4C` (`HBB4Protocol.lean`) is *not* one as things stand:
`Protocol.fair_completion` asks for a completion in which any chosen sequential
participants are live, and a sequential participant that has skipped an
obligation and then voted otherwise cannot be completed (see
`docs/depth-gap.md`, Section 8.6). The notion of protocol needs to ask this only
of participants that have followed the protocol so far, with `HonestCone`
strengthened to match; that restatement has not been made.
-/

namespace ModalDistribution.LowerBound
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]

omit [Nonempty P] in
/-- There is a value different from any given one (`g 0 ≠ g 1`). -/
theorem Params.exists_ne (π : Params S P) (v : S.Value) : ∃ v1 : S.Value, v1 ≠ v := by
  by_cases h : v = π.g 0
  · exact ⟨π.g 1, fun e =>
      π.g_ne (Nat.le_succ_of_le π.D_pos) (Nat.zero_le _) (by omega) (e.trans h)⟩
  · exact ⟨π.g 0, fun e => h e.symm⟩

/-! ## On the fuse topology -/

/-- **Depth lower bound on the fuse topology.** Let `π` be fuse parameters with
`D ≥ 2` fuses, and let `Proto` be a correct protocol whose environment
assumptions hold in every model on `(π.T, π.κ)` satisfying `correlationSeq`
(`EnvOK`), coherence, and the depth bound `D - 1` — a protocol with budget
`D - 1` on this topology. Then in every execution on `(π.T, π.κ)` meeting the
environment assumptions, every delivery for `L = π.g 0` that involves only
participants of the quorum `Q = π.Q` (`UsesOnly`), in a branch where those
participants behave honestly (`HonestCone`: every participant is sequential in the
delivery's causal cone), has causal depth at least `D + 1`.

Honesty of the branch is necessary: a `Q`-only branch in which all but one
member of `Q` equivocate disconnects, through `EnvOK`, every learner whose
quorums meet `Q`, and leaves no unique proposal, so a protocol may deliver
shallowly there without violating agreement or liveness. -/
theorem fuse_depth_lower_bound {σ : ProtocolSignature S} (Proto : Protocol S P σ)
    (hProto : Proto.Correct) (π : Params S P) (hD : 2 ≤ π.D)
    (henv : ∀ M : Model S P, M.learner = π.T → corrOf σ M = π.κ →
      EnvOK σ M → Coherent σ M → DepthLE σ M (π.D - 1) → Proto.env M)
    (henv' : ∀ M : Model S P, Proto.env M → EnvOK σ M) :
    ∀ M ∈ Proto.executionsOn π.T π.κ, ∀ d ∈ M.history.val, ∀ v : S.Value,
      (⟪d⟫ ⊨[M] σ.deliver (π.g 0) v) → UsesOnly π.Q d → HonestCone d →
      π.D + 1 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hHon
  obtain ⟨hexec, hpenv, hT, hκ⟩ := hM
  have hEnv : EnvOK σ M := henv' M hpenv
  refine Classical.byContradiction fun hlt => ?_
  -- a value different from the delivered one
  obtain ⟨v1, hv1⟩ := π.exists_ne v
  by_cases hlt' : worldDepth d < π.D
  · -- depth `< D`: the fuses in their given order
    let c : Ctx π Proto :=
      { henv := henv, henv' := henv', M := M, hM := hexec, hEnv := hEnv, hT := hT, hκ := hκ,
        d := d, hd := hd, v := v, hdel := hdel, hQ := hQ, hHon := hHon, v1 := v1, hv1 := hv1 }
    exact c.no_shallow hProto hlt'
  · -- depth `= D`: renumber the fuses so that the deliverer is the first
    obtain ⟨k, hk, hdk⟩ := π.mem_Q.mp hQ.1
    let c : Ctx (π.relabel k hk) Proto :=
      { henv := fun N hT' hκ' hE hC hDp =>
          henv N (hT'.trans (π.relabel_T hk)) (hκ'.trans (π.relabel_κ hk)) hE hC hDp
        henv' := henv', M := M, hM := hexec, hEnv := hEnv
        hT := hT.trans (π.relabel_T hk).symm
        hκ := hκ.trans (π.relabel_κ hk).symm
        d := d, hd := hd, v := v
        hdel := by rw [π.relabel_g_zero hk]; exact hdel
        hQ := by rw [π.relabel_Q hk]; exact hQ
        hHon := hHon, v1 := v1, hv1 := hv1 }
    exact c.no_shallow_top hProto
      (by show d.place = (π.relabel k hk).f 1; rw [π.relabel_f_one hk]; exact hdk)
      (by show 2 ≤ worldDepth d; omega) (by show worldDepth d ≤ π.D; omega)

/-- **Depth lower bound on the fuse topology, with a proposal.** As
`fuse_depth_lower_bound`, for deliveries in branches where everything the
deliverer does comes after a proposal (`AfterProposal`): such a delivery has
causal depth at least `D + 2`. The proposal accounts for one more level: the
deliverer's first event already has depth `2`. -/
theorem fuse_depth_lower_bound_proposal {σ : ProtocolSignature S} (Proto : Protocol S P σ)
    (hProto : Proto.Correct) (π : Params S P) (hD : 2 ≤ π.D)
    (henv : ∀ M : Model S P, M.learner = π.T → corrOf σ M = π.κ →
      EnvOK σ M → Coherent σ M → DepthLE σ M (π.D - 1) → Proto.env M)
    (henv' : ∀ M : Model S P, Proto.env M → EnvOK σ M) :
    ∀ M ∈ Proto.executionsOn π.T π.κ, ∀ d ∈ M.history.val, ∀ v : S.Value,
      (⟪d⟫ ⊨[M] σ.deliver (π.g 0) v) → UsesOnly π.Q d → HonestCone d → AfterProposal σ d →
      π.D + 2 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hHon hafter
  obtain ⟨hexec, hpenv, hT, hκ⟩ := hM
  have hEnv : EnvOK σ M := henv' M hpenv
  refine Classical.byContradiction fun hlt => ?_
  obtain ⟨v1, hv1⟩ := π.exists_ne v
  -- renumber the fuses so that the deliverer is the first
  obtain ⟨k, hk, hdk⟩ := π.mem_Q.mp hQ.1
  let c : Ctx (π.relabel k hk) Proto :=
    { henv := fun N hT' hκ' hE hC hDp =>
        henv N (hT'.trans (π.relabel_T hk)) (hκ'.trans (π.relabel_κ hk)) hE hC hDp
      henv' := henv', M := M, hM := hexec, hEnv := hEnv
      hT := hT.trans (π.relabel_T hk).symm
      hκ := hκ.trans (π.relabel_κ hk).symm
      d := d, hd := hd, v := v
      hdel := by rw [π.relabel_g_zero hk]; exact hdel
      hQ := by rw [π.relabel_Q hk]; exact hQ
      hHon := hHon, v1 := v1, hv1 := hv1 }
  exact c.no_shallow_proposal hProto hD
    (by show d.place = (π.relabel k hk).f 1; rw [π.relabel_f_one hk]; exact hdk) hafter
    (by show worldDepth d ≤ π.D + 1; omega)

/-! ## Existential packaging -/

/-- **Depth lower bound.** Let `D ≥ 2`, and suppose there are `D + 1` distinct
participants and `D + 2` distinct values. For every correct protocol there are a
topology, a causally monotone correlation relation, a learner `L` and an
`L`-quorum `Q` such that, if the protocol's environment assumptions cover that
topology with depth budget `D - 1`, then in every execution on it meeting the
environment assumptions, every honest `Q`-only `L`-delivery has causal depth at
least `D + 1`.

The topology is the fuse topology; see `fuse_depth_lower_bound`, of which this is
a repackaging, and the module docstring for why the cardinality hypotheses are
finite and the environment hypothesis is local to the topology. -/
theorem depth_lower_bound {σ : ProtocolSignature S} (Proto : Protocol S P σ)
    (hProto : Proto.Correct) (D : Nat) (hD : 2 ≤ D)
    (hP : ∃ f : Nat → P, InjUpTo D f)
    (hV : ∃ g : Nat → S.Value, InjUpTo (D + 1) g)
    (henv' : ∀ M : Model S P, Proto.env M → EnvOK σ M) :
    ∃ (T : Topology S P) (κ : Correlation S P),
      CausallyMonotone σ κ ∧
      ∃ (L : S.Value) (Q : Set P), Q ∈ (T L).quorums ∧
        ((∀ M : Model S P, M.learner = T → corrOf σ M = κ →
            EnvOK σ M → Coherent σ M → DepthLE σ M (D - 1) → Proto.env M) →
          ∀ M ∈ Proto.executionsOn T κ, ∀ d ∈ M.history.val, ∀ v : S.Value,
            (⟪d⟫ ⊨[M] σ.deliver L v) → UsesOnly Q d → HonestCone d →
            D + 1 ≤ worldDepth d) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hV
  let π : Params S P := ⟨f, g, D, hf, hg, by omega⟩
  exact ⟨π.T, π.κ, π.causallyMonotone, π.g 0, π.Q, π.Q_quorum,
    fun henv => fuse_depth_lower_bound Proto hProto π hD henv henv'⟩

/-- **Depth lower bound, with a proposal.** As `depth_lower_bound`, for deliveries
that come after a proposal (`AfterProposal`): the bound is `D + 2`. -/
theorem depth_lower_bound_proposal {σ : ProtocolSignature S} (Proto : Protocol S P σ)
    (hProto : Proto.Correct) (D : Nat) (hD : 2 ≤ D)
    (hP : ∃ f : Nat → P, InjUpTo D f)
    (hV : ∃ g : Nat → S.Value, InjUpTo (D + 1) g)
    (henv' : ∀ M : Model S P, Proto.env M → EnvOK σ M) :
    ∃ (T : Topology S P) (κ : Correlation S P),
      CausallyMonotone σ κ ∧
      ∃ (L : S.Value) (Q : Set P), Q ∈ (T L).quorums ∧
        ((∀ M : Model S P, M.learner = T → corrOf σ M = κ →
            EnvOK σ M → Coherent σ M → DepthLE σ M (D - 1) → Proto.env M) →
          ∀ M ∈ Proto.executionsOn T κ, ∀ d ∈ M.history.val, ∀ v : S.Value,
            (⟪d⟫ ⊨[M] σ.deliver L v) → UsesOnly Q d → HonestCone d → AfterProposal σ d →
            D + 2 ≤ worldDepth d) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hV
  let π : Params S P := ⟨f, g, D, hf, hg, by omega⟩
  exact ⟨π.T, π.κ, π.causallyMonotone, π.g 0, π.Q, π.Q_quorum,
    fun henv => fuse_depth_lower_bound_proposal Proto hProto π hD henv henv'⟩

/-! ## The parameters exist over finite sets -/

/-- A sanity check that nothing above needs infinitely many participants or values:
fuse parameters with `D = 2` over three participants and four values. -/
example : Params ⟨Nat, Nat, Fin 4⟩ (Fin 3) where
  f := fun i => ⟨i % 3, Nat.mod_lt _ (by omega)⟩
  g := fun i => (⟨i % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4)
  D := 2
  f_inj := by
    intro i j hi hj h
    have := congrArg Fin.val h
    simp only at this
    omega
  g_inj := by
    intro i j hi hj h
    have := congrArg Fin.val h
    simp only at this
    omega
  D_pos := by omega

end ModalDistribution.LowerBound
