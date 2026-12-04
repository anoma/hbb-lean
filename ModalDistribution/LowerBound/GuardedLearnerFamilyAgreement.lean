import ModalDistribution.LowerBound.GuardedLearnerFamilyHandoff

/-! # Agreement of exact seeds and the guarded recovery layer -/

namespace ModalDistribution.LowerBound.GuardedLearnerFamily

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedFamilySafety ExposureSeedExtension
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}

/-- Exact agreement test on every pair of family seed cones. The full original
environment and budget function are used for each graft. -/
def SeedAgreement (family : SeedFamily P V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) : Prop :=
  ∀ d (hd : family.member d) e (he : family.member e) a b v u,
    d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    e.event = .some ⟨.deliverSlow,[b,u]⟩ →
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist (family.cone d hd) (family.cone e he))) →
    (∀ p, κ p (unionHist (family.cone d hd) (family.cone e he)).val a b) → v = u

theorem seedAgreement_ofHistory_iff (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) :
    SeedAgreement (SeedFamily.ofHistory F) T κ B ↔ SeedClass.OriginalSeedAgreement F T κ B := by
  constructor <;> intro agreement d hd e he a b v u dl el
  · have result := agreement d hd e he a b v u dl el
    rwa [(SeedFamily.ofHistory F).cone_eq hd F hd,
      (SeedFamily.ofHistory F).cone_eq he F he] at result
  · rw [(SeedFamily.ofHistory F).cone_eq hd F hd,
      (SeedFamily.ofHistory F).cone_eq he F he]
    exact agreement d hd e he a b v u dl el

theorem agreement
    (fresh : Fresh cfg)
    (early : SeedAgreement cfg.seed cfg.topology cfg.correlation cfg.budget)
    (exposure : ExposureBased cfg.correlation)
    (stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {M : Model (signature V) P} (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (left : Occurs M ((symbols 0).toBase.deliver a v))
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u := by
  obtain ⟨d,dM,dl⟩ := left
  obtain ⟨e,eM,el⟩ := right
  have dLabel := (ofEvent_iff.mp dl).1
  have eLabel := (ofEvent_iff.mp el).1
  have env : HBB4.Env cfg.symbols M := valid.1
  have corr (p : P) : cfg.correlation p M.history.val a b := by
    have old := edge p
    change corrOf (symbols 0).toBase M p M.history.val a b at old
    rwa [valid.2.2] at old
  have reverse (p : P) : cfg.correlation p M.history.val b a :=
    (correlated_iff valid.2.2 (finalWorld M p) b a).mp
      (env.1.correlationSymm (PreHistory.happensBeforeEq_refl _) (edge p))
  have envRun : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  rcases permitted_or_seed cfg rules dM (act := .deliver a v) dLabel with dSeed | ⟨_,dLate⟩ <;>
    rcases permitted_or_seed cfg rules eM (act := .deliver b u) eLabel with eSeed | ⟨_,eLate⟩
  · let G := unionHist (cfg.seed.cone d dSeed) (cfg.seed.cone e eSeed)
    have within : G.val ⊆ M.history.val := by
      intro w hw
      rcases mem_unionHist.mp hw with dw | ew
      · rcases (cfg.seed.mem_cone w).mp dw with rfl | before
        · exact dM
        · exact M.history.time_subset dM w before
      · rcases (cfg.seed.mem_cone w).mp ew with rfl | before
        · exact eM
        · exact M.history.time_subset eM w before
    have keep (p : P) : isSequential p M.history.val → isSequential p G.val :=
      isSequential_of_events_in (fun w hw _ => within w hw)
    apply early d dSeed e eSeed a b v u dLabel eLabel
    · exact ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
        rfl (PaddedEcho.run_corr ..) keep
    · intro p
      exact ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
        valid keep p p (corr p)
  · exact (safe_agrees_with_seed exposure stable participants allP
      (M.history.time_subset eM) envRun eLate.2.1 reverse dSeed dM dLabel).symm
  · exact safe_agrees_with_seed exposure stable participants allP
      (M.history.time_subset dM) envRun dLate.2.1 corr eSeed eM eLabel
  · exact LearnerEchoRecoverySafety.outcomes_agree
      (vote_rules fresh rules valid.2.1 valid.2.2 env) env
      (recoveryRules fresh rules valid.2.1)
      (w := finalWorld M d.place) (PreHistory.happensBeforeEq_refl _) (depth_bound env)
      (edge d.place)
      (cast_decision fresh rules valid.2.1 valid.2.2 dM dLate d.place)
      (cast_decision fresh rules valid.2.1 valid.2.2 eM eLate d.place)

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFamily.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreement

end ModalDistribution.LowerBound.GuardedLearnerFamily
