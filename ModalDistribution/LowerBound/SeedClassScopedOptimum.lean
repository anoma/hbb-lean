import ModalDistribution.LowerBound.SeedClassScopedOptimumSearch
import ModalDistribution.LowerBound.SeedClassParameters
import ModalDistribution.LowerBound.SeedClassScopedWitnessExtraction
import ModalDistribution.LowerBound.SeedProtectedOptimum

/-! # Exact finite optimization for fixed protected and active exposure rows

Completeness is against the original protocol class and target convention.
The original correlation program, individual budgets, hiding completion,
protected learners, and original ThyLive are retained. Uncoded unprotected rows may change. Global early agreement is checked
using the original correlation on each pair of exact seed cones.
-/

namespace ModalDistribution.LowerBound.SeedClassScopedOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedOptimumSearch (assignments Output)
open SeedClassScopedOptimumSearch (Accepted)
open SeedProtectedOptimum (RealizableOn firstOn)
open SeedClass (Code FixedRowsOn)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def CompleteOn (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (code : Code V) (participants : List P) (values learners : List V) (bases : V → List (List P)) : Prop :=
  ∀ cap, RealizableOn T (Environment B T κ 0) learners cap →
    ∃ seeds ∈ assignments participants values learners bases cap,
      Accepted T κ B code participants values learners cap seeds

theorem accepted_realizableOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    {cap : Nat} {seeds : List (SeedHistoryFinite.W P V)}
    (accepted : Accepted T (fromTable table) B code participants values learners cap seeds) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨F,_,input,agreement,checks,targets⟩ := accepted
  refine ⟨SeedClass.Scoped.protocol F T (fromTable table) B participants allP values allV learners code
      (ExposureProfileEnvironment.table_exposure table) stable rows checks input,
    SeedClass.Scoped.protocol_correct F T (fromTable table) B participants allP values allV learners code
      (ExposureProfileEnvironment.table_exposure table) stable rows checks input agreement,
    SeedClass.Scoped.protocol_hiding F T (fromTable table) B participants allP values allV learners code
      (ExposureProfileEnvironment.table_exposure table) stable rows checks input,
    rfl,fun _ fair => fair.1,?_⟩
  intro x member
  exact SeedClass.Scoped.seed_target_attained F T (fromTable table) B participants allP values allV learners
    code (ExposureProfileEnvironment.table_exposure table) stable rows checks input nonempty
    (targets x member)

theorem complete_two_values
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (code : Code V) (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code) (v u : V) (different : v ≠ u) :
    CompleteOn T κ B code participants values learners bases := by
  intro cap realized
  obtain ⟨Proto,correct,hide,env,_,targets⟩ := realized
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,_,serves⟩ :=
    SeedClassScopedWitnessExtraction.select_all_targets Proto T κ B participants allP values allV learners
      bases basis correct exposure stable env code rows.sound v u different cap targets
  obtain ⟨f,labels,fixed,candidates⟩ :=
    SeedHistoryFinite.normalized_assignments participants allP values allV seeds cap formed honest depth
  let e : EventLabelAutomorphism.Iso V := ⟨labels,fixed⟩
  let normalized := seeds.map (SeedNormalizationTransport.world f e)
  have normalizedFormed : ∀ d ∈ normalized, isHereditarilyTransitive d.time := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    exact SeedNormalizationTransport.hereditary f e s (formed s hs)
  obtain ⟨G,builtG⟩ := SeedHistoryFinite.build_complete normalized normalizedFormed
  have image : SeedNormalizationTransport.MemberImage f e F G :=
    SeedNormalizationTransport.image_of_covers f e
      (SeedHistoryFinite.build_sound built).1 (SeedHistoryFinite.build_sound builtG).1
  let Next := SeedNormalizationTransport.protocol f e Proto
  have nextCorrect : HBB4.Local.CorrectOn Next (fun a => a ∈ learners) :=
    SeedNormalizationTransport.correctOn f e Proto _ correct
  have nextHide : Next.HidingCompletion :=
    SeedNormalizationTransport.hiding_completion f e Proto hide
  have nextEnv : Next.env = Environment B T κ 0 :=
    SeedNormalizationTransport.environment_eq f e Proto T κ B exposure stable env
  have nextSeed : ExposureSeedProjection.SeedPermissions Next T κ G :=
    SeedNormalizationTransport.seedPermissions f e Proto T κ exposure image permissions
  refine ⟨normalized,?_,G,builtG,SeedClass.seedInput_of_image f e image input,
    SeedClass.originalSeedAgreement_of_extension Next T κ B nextCorrect.1 nextEnv G nextSeed,
    ExposureSeedFiniteTest.checks_of_extension Next T κ B exposure stable G participants values
      learners nextCorrect nextHide nextEnv nextSeed,?_⟩
  · change normalized ∈ SeedHistoryFinite.boundedAssignments participants values
      (SeedTargetEnumeration.enumerate participants values learners bases).length cap
    change normalized ∈ SeedHistoryFinite.boundedAssignments participants values seeds.length cap
      at candidates
    rwa [count] at candidates
  · intro x member
    exact SeedNormalizationTransport.seedTarget f e image (serves x member)

theorem complete_singleton [Subsingleton V]
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (code : Code V) :
    CompleteOn T κ B code participants values learners bases := by
  intro cap realized
  obtain ⟨seeds,member,F,built,input,agreement,checks,targets⟩ :=
    SeedProtectedOptimum.complete_singleton T κ B participants allP values allV learners bases basis
      cap realized
  refine ⟨seeds,member,F,built,?_,?_,checks,targets⟩
  · intro d hd a v label _
    exact input d hd a v label
  · intro d hd e he a b v u dl el valid _
    exact agreement d hd e he a b v u dl el valid

/-- Completeness is proved for the supplied protected list, without replacing
it by the payload list or requiring liveness at other learners. -/
theorem complete
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (code : Code V) (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code) : CompleteOn T κ B code participants values learners bases := by
  classical
  by_cases distinct : ∃ v u : V, v ≠ u
  · obtain ⟨v,u,ne⟩ := distinct
    exact complete_two_values T κ B participants allP values allV learners bases basis exposure stable code rows v u ne
  · letI : Subsingleton V := ⟨fun v u => Classical.byContradiction (fun ne => distinct ⟨v,u,ne⟩)⟩
    exact complete_singleton T κ B participants allP values allV learners bases basis code

/-- The terminating finite selector decides the protected original objective
for exposure tables with fixed protected and active admitted rows. -/
theorem select_iff_realizableOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (cap : Nat) :
    (SeedClassScopedOptimumSearch.select participants values learners bases table B code cap).isSome = true ↔
      RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  rw [SeedClassScopedOptimumSearch.select_spec T participants allP values allV learners bases basis table B stable]
  exact ⟨fun ⟨_,_,accepted⟩ => accepted_realizableOn T participants allP values allV learners
    table B stable code rows nonempty accepted,
    complete T (fromTable table) B participants allP values allV learners bases basis
      (ExposureProfileEnvironment.table_exposure table) stable code rows cap⟩

theorem firstCap_eq_firstOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    SeedClassScopedOptimumSearch.firstCap participants values learners bases table B code bound =
      firstOn T (Environment B T (fromTable table) 0) learners bound := by
  classical
  unfold SeedClassScopedOptimumSearch.firstCap firstOn
  congr 1
  funext cap
  have same := select_iff_realizableOn T participants allP values allV learners bases basis
    table B stable code rows nonempty cap
  cases h : (SeedClassScopedOptimumSearch.select participants values learners bases table B code cap).isSome <;>
    simp only [h,Bool.false_eq_true,Bool.true_eq] at same ⊢
  · exact (decide_eq_false_iff_not.mpr (fun yes => same.mpr yes)).symm
  · exact decide_eq_true (same.mp trivial)

theorem synthesized_depth_eq_firstOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    (SeedClassScopedOptimumSearch.synthesize participants values learners bases table B code bound).map
      SeedOptimumSearch.Output.depth =
      firstOn T (Environment B T (fromTable table) 0) learners bound :=
  (SeedClassScopedOptimumSearch.synthesize_depth participants values learners bases table B code bound).trans
    (firstCap_eq_firstOn T participants allP values allV learners bases basis table B
      stable code rows nonempty bound)

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimum.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimum.select_iff_realizableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_iff_realizableOn

end ModalDistribution.LowerBound.SeedClassScopedOptimum
