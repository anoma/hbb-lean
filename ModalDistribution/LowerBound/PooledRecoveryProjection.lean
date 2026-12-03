import ModalDistribution.LowerBound.PooledRecoveryProtocol

/-! # Restricting the correlation read by protocol actions to a learner pool

The original model and restricted interpretation have identical histories,
quorum systems and live predicates. The complete original communication theory
is invariant, and restriction cannot increase any learner's correlation depth.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols PredSymbol)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def restrictCorr (Λ : Set V) (κ : Correlation (signature V) P) : Correlation (signature V) P :=
  fun p h a b => a ∈ Λ ∧ b ∈ Λ ∧ κ p h a b

def restrictModel (Λ : Set V) (M : Model (signature V) P) : Model (signature V) P :=
  { M with predInterp := fun p h atom =>
      match atom.sym, atom.args with
      | .correlation, [a,b] => a ∈ Λ ∧ b ∈ Λ ∧ M.predInterp p h atom
      | _, _ => M.predInterp p h atom }

theorem restrictModel_corr (Λ : Set V) (M : Model (signature V) P) (r : Nat) :
    corrOf (symbols r).toBase (restrictModel Λ M) = restrictCorr Λ (corrOf (symbols r).toBase M) := rfl

theorem restrictModel_live (Λ : Set V) (M : Model (signature V) P) (r : Nat) (p : P)
    (h : PreHistory P (signature V).EventType) :
    IsLive (symbols r).toBase (restrictModel Λ M) p h ↔ IsLive (symbols r).toBase M p h := Iff.rfl

theorem restrictModel_depth (Λ : Set V) (M : Model (signature V) P) (r : Nat) (a : V) :
    ThyHBB4.maxDepth (restrictModel Λ M)
      (Correlated (restrictModel Λ M) (symbols r).correlationSymb) a ≤
    ThyHBB4.maxDepth M (Correlated M (symbols r).correlationSymb) a := by
  obtain ⟨ws,hw,hlt,hrows⟩ := ThyHBB4.maxDepth_attained (restrictModel Λ M)
    (Correlated (restrictModel Λ M) (symbols r).correlationSymb) a
  apply ThyHBB4.le_maxDepth
  refine ⟨ws,hw,hlt,?_⟩
  intro i j ij heq
  apply hrows i j ij
  exact funext fun b => congrArg (fun x : Prop => a ∈ Λ ∧ b ∈ Λ ∧ x) (congrFun heq b)

/-- A variable budget function is preserved pointwise. -/
theorem restrictModel_envBudget (Λ : Set V) {B : V → Nat} {M : Model (signature V) P}
    (he : Env {symbols 0 with depthBound := B} M) :
    Env {symbols 0 with depthBound := B} (restrictModel Λ M) := by
  refine ⟨⟨fun a => Nat.le_trans (restrictModel_depth Λ M 0 a) (he.1.depthBound_dominates a),
    ?_,?_,?_,?_⟩,?_⟩
  · intro w hw a b hc
    apply (sat_diamond_pair_iff (restrictModel Λ M) w a b Formula.seq).mpr
    exact (sat_diamond_pair_iff M w a b Formula.seq).mp (he.1.correlationSeq hw hc.2.2)
  · intro w hw a b hc
    exact ⟨hc.2.1,hc.1,he.1.correlationSymm hw hc.2.2⟩
  · intro w hw a b c hx hy
    exact ⟨hx.1,hy.2.1,he.1.correlationTrans hw hx.2.2 hy.2.2⟩
  · intro w hw a b hx u hu hp
    exact ⟨hx.1,hx.2.1,he.1.correlationPast hw hx.2.2 hu hp⟩
  · intro w hw a b hx u hu
    exact ⟨hx.1,hx.2.1,he.2 hw hx.2.2 hu⟩

theorem restrictModel_env (Λ : Set V) {r : Nat} {M : Model (signature V) P}
    (he : Env (symbols r) M) : Env (symbols r) (restrictModel Λ M) :=
  restrictModel_envBudget Λ he

private theorem restrict_check (Λ : Set V) (M : Model (signature V) P) (Q : P → Prop)
    (ls : List V) (acc : Set P) :
    Sat.check (restrictModel Λ M) Q ls acc = Sat.check M Q ls acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons a ls ih => simp only [Sat.check,ih]; rfl

private theorem sat_live_axiom (Λ : Set V) (M : Model (signature V) P) (r : Nat)
    {φ : Formula (signature V)} (hφ : φ ∈ ThyLive (symbols r).liveSymb)
    (w : World P (signature V).EventType) :
    (⟪w⟫ ⊨[restrictModel Λ M] φ) ↔ (⟪w⟫ ⊨[M] φ) := by
  rcases hφ with rfl | rfl | ⟨ls,ψ,h,rfl⟩ | ⟨ls,ψ,h,rfl⟩
  · rfl
  · rfl
  all_goals
    cases h <;> simp only [knowledgeDiamondAxiom,knowledgeBoxAxiom,Formula.sometime,
      Formula.boxPast,Formula.diamondPast,Formula.box,Formula.and,Formula.not,
      Formula.ofEvent,Formula.predicate0,Sat,restrict_check] <;> rfl

theorem restrictModel_thyLive (Λ : Set V) (M : Model (signature V) P) (r : Nat) :
    Theory.Valid (M := restrictModel Λ M) (ThyLive (symbols r).liveSymb) ↔ (M ⊨ᵀ ThyLive (symbols r).liveSymb) :=
  ⟨fun h _ hφ _ hw => (sat_live_axiom Λ M r hφ _).mp (h hφ hw),
    fun h _ hφ _ hw => (sat_live_axiom Λ M r hφ _).mpr (h hφ hw)⟩

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled
