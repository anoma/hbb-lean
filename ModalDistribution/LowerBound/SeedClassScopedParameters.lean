import ModalDistribution.LowerBound.SeedClassScopedRows
import ModalDistribution.LowerBound.SeedClassParameters
import ModalDistribution.LowerBound.SeedClassExecutable

/-! # Finite early agreement in the original changing correlation relation

Early deliveries at uncoded learners remain subject to original global
agreement. Their finite test therefore uses the actual correlation on the
union of the two exact delivery cones, rather than their class keys.
-/

namespace ModalDistribution.LowerBound.SeedClass

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def OriginalSeedAgreement (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) : Prop :=
  ∀ d (hd : d ∈ F.val) e (he : e ∈ F.val) a b v u,
    d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    e.event = .some ⟨.deliverSlow,[b,u]⟩ →
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist (coneHist F d hd) (coneHist F e he))) →
    (∀ p, κ p (unionHist (coneHist F d hd) (coneHist F e he)).val a b) → v = u

theorem originalSeedAgreement_of_extension
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (agreement : Proto.Agreement) (environment : Proto.env = Environment B T κ 0)
    (F : History P (signature V).EventType) (seed : SeedPermissions Proto T κ F) :
    OriginalSeedAgreement F T κ B := by
  intro d hd e he a b v u dl el valid edge
  let H := unionHist (coneHist F d hd) (coneHist F e he)
  let M := PaddedEcho.run T κ ∅ H
  have within : H.val ⊆ F.val := by
    intro w hw
    rcases mem_unionHist.mp hw with left | right
    · rcases mem_coneHist.mp left with rfl | before
      · exact hd
      · exact F.time_subset hd w before
    · rcases mem_coneHist.mp right with rfl | before
      · exact he
      · exact F.time_subset he w before
  have exec : M ∈ Proto.executions := generated_execution Proto T κ F seed H
    (fun w hw _ _ => Or.inl (within w hw)) ∅
  have dM : d ∈ M.history.val := mem_unionHist.mpr (Or.inl (mem_coneHist.mpr (Or.inl rfl)))
  have eM : e ∈ M.history.val := mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inl rfl)))
  apply agreement M exec (environment ▸ valid) a b v u
  · intro p
    change corrOf (symbols 0).toBase M p M.history.val a b
    rw [show corrOf (symbols 0).toBase M = κ from PaddedEcho.run_corr ..]
    exact edge p
  · exact ⟨d,dM,ofEvent_iff.mpr ⟨dl,dM⟩⟩
  · exact ⟨e,eM,ofEvent_iff.mpr ⟨el,eM⟩⟩

theorem OriginalSeedAgreement.to_class
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {F : History P (signature V).EventType} {code : Code V}
    (early : OriginalSeedAgreement F T κ B) (rows : SoundRows T κ B code) :
    SeedAgreement F T κ B code := by
  intro d hd e he a b v u dl el related valid
  exact early d hd e he a b v u dl el valid (fun p => rows _ valid p a b related)

theorem originalSeedAgreement_iff_class
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {F : History P (signature V).EventType} {code : Code V}
    (rows : FixedRows T κ B code) :
    OriginalSeedAgreement F T κ B ↔ SeedAgreement F T κ B code := by
  constructor
  · exact fun early => early.to_class (rows.on ∅).sound
  · intro early d hd e he a b v u dl el valid edge
    let p : P := Classical.ofNonempty
    exact early d hd e he a b v u dl el ((rows _ valid p a b).mp (edge p)) valid

namespace Executable

open ExposureProfileEnvironment (Table QuorumBasis fromTable rowCheck environmentCheck environmentCheck_spec)
open SeedReady.Executable (labelCheck labelCheck_spec)

variable [DecidableEq P] [DecidableEq V]

def originalAgreementCheck (F : H P V) (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Bool :=
  F.val.toList.attach.all fun left => F.val.toList.attach.all fun right =>
    let D := coneHist F left.val (mem_toList.mp left.property)
    let E := coneHist F right.val (mem_toList.mp right.property)
    let G := unionHist D E
    decide (∀ a ∈ values, ∀ b ∈ values, ∀ v ∈ values, ∀ u ∈ values,
      labelCheck left.val ⟨.deliverSlow,[a,v]⟩ = true →
      labelCheck right.val ⟨.deliverSlow,[b,u]⟩ = true →
      environmentCheck participants values bases table B G = true →
      (∀ p ∈ participants, rowCheck table p G.val a b = true) → v = u)

theorem originalAgreementCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) :
    originalAgreementCheck F participants values bases table B = true ↔
      OriginalSeedAgreement F T (fromTable table) B := by
  simp only [originalAgreementCheck,List.all_eq_true,decide_eq_true_eq,labelCheck_spec]
  constructor
  · intro test d hd e he a b v u dl el valid edge
    have item := test ⟨d,mem_toList.mpr hd⟩ (List.mem_attach _ _)
      ⟨e,mem_toList.mpr he⟩ (List.mem_attach _ _)
      a (allV a) b (allV b) v (allV v) u (allV u) dl el
    exact item ((environmentCheck_spec T participants allP values allV bases basis table B stable
      (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mpr valid)
      (fun p _ => edge p)
  · intro agreement left _ right _ a _ b _ v _ u _ dl el valid edge
    exact agreement left.val (mem_toList.mp left.property) right.val (mem_toList.mp right.property)
      a b v u dl el ((environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mp valid)
      (fun p => edge p (allP p))

end Executable

/-- info: 'ModalDistribution.LowerBound.SeedClass.originalSeedAgreement_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originalSeedAgreement_of_extension

/-- info: 'ModalDistribution.LowerBound.SeedClass.Executable.originalAgreementCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Executable.originalAgreementCheck_spec

end ModalDistribution.LowerBound.SeedClass
