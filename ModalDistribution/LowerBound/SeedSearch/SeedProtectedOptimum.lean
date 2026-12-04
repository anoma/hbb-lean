import ModalDistribution.LowerBound.SeedSearch.SeedNormalizationTransport
import ModalDistribution.LowerBound.SeedSearch.SeedWitnessExtraction
import ModalDistribution.LowerBound.SeedSearch.SeedSingletonComplete

/-! # Exact finite synthesis with a designated protected learner list

Payloads still range over all of `V`. Only the Happy and Cascade obligations
and the scored target witnesses are restricted to the supplied learner list.
Agreement, hiding completion, the environment, and the original `ThyLive`
remain the original obligations. The all-protected special case is exactly
the existing `TopologyDepth.Synthesis.Realizable` objective.
-/

namespace ModalDistribution.LowerBound.SeedProtectedOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedOptimumSearch (Accepted assignments)
open TopologyDepth.Synthesis (Target Within Realizable)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- One protocol serves every target whose learner is protected. Its local
correctness retains global agreement and restricts only Happy and Cascade. -/
def RealizableOn (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners : List V) (cap : Nat) : Prop :=
  ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧
    Proto.HidingCompletion ∧ Proto.env = E ∧
    (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
    ∀ x : Target T, x.learner ∈ learners →
      ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M

theorem realizableOn_of_realizable (T : Topology (signature V) P)
    (E : Model (signature V) P → Prop) (learners : List V) {cap : Nat}
    (realized : Realizable E (Within (T := T) cap)) : RealizableOn T E learners cap := by
  obtain ⟨Proto,correct,hide,env,network,targets⟩ := realized
  exact ⟨Proto,⟨correct.1,
    fun M hx he hf l v _ => correct.2.1 M hx he hf l v,
    fun M hx he hf a b v _ => correct.2.2 M hx he hf a b v⟩,
    hide,env,network,fun x _ => targets x⟩

theorem realizableOn_mono (T : Topology (signature V) P)
    (E : Model (signature V) P → Prop) (learners more : List V)
    (included : ∀ a ∈ learners, a ∈ more) {cap : Nat}
    (realized : RealizableOn T E more cap) : RealizableOn T E learners cap := by
  obtain ⟨Proto,correct,hide,env,network,targets⟩ := realized
  exact ⟨Proto,⟨correct.1,
    fun M hx he hf l v hl => correct.2.1 M hx he hf l v (included l hl),
    fun M hx he hf a b v hb => correct.2.2 M hx he hf a b v (included b hb)⟩,
    hide,env,network,fun x hx => targets x (included x.learner hx)⟩

/-- When the protected list covers every value, the objective is literally
the original worst-target existential honest single-proposal objective. -/
theorem realizableOn_iff_original (T : Topology (signature V) P)
    (E : Model (signature V) P → Prop) (learners : List V)
    (allLearners : ∀ a, a ∈ learners) (cap : Nat) :
    RealizableOn T E learners cap ↔ Realizable E (Within (T := T) cap) := by
  constructor
  · rintro ⟨Proto,correct,hide,env,network,targets⟩
    have all : (fun a : V => a ∈ learners) = Set.univ :=
      funext fun a => propext ⟨fun _ => trivial,fun _ => allLearners a⟩
    exact ⟨Proto,HBB4.Local.correct_of_correctOn_univ (all ▸ correct),hide,env,network,
      fun x => targets x (allLearners x.learner)⟩
  · exact realizableOn_of_realizable T E learners

/-- Mathematical score for the protected objective. The executable search
below computes this value; this definition is not used by the executable. -/
noncomputable def firstOn (T : Topology (signature V) P)
    (E : Model (signature V) P → Prop) (learners : List V) (bound : Nat) : Option Nat := by
  classical
  exact (List.range (bound + 1)).find? fun cap => decide (RealizableOn T E learners cap)

theorem firstOn_spec (T : Topology (signature V) P)
    (E : Model (signature V) P → Prop) (learners : List V) (bound : Nat)
    (attained : RealizableOn T E learners bound) :
    ∃ n, firstOn T E learners bound = some n ∧ n ≤ bound ∧ RealizableOn T E learners n ∧
      ∀ k, RealizableOn T E learners k → n ≤ k := by
  classical
  cases found : firstOn T E learners bound with
  | none =>
    have impossible := List.find?_range_eq_none.mp found bound (Nat.lt_succ_self _)
    simp [attained] at impossible
  | some n =>
    obtain ⟨yes,member,minimal⟩ := List.find?_range_eq_some.mp found
    refine ⟨n,rfl,by have small := List.mem_range.mp member; omega,
      of_decide_eq_true yes,?_⟩
    intro k hk
    by_cases less : k < n
    · have no := minimal k less
      simp [hk] at no
    · omega

theorem firstOn_eq_original (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (E : Model (signature V) P → Prop)
    (fixed : ∀ M, E M → M.learner = T ∧ corrOf (symbols 0).toBase M = κ)
    (learners : List V) (allLearners : ∀ a, a ∈ learners) (bound : Nat) :
    firstOn T E learners bound = TopologyDepth.Synthesis.first E T bound := by
  classical
  unfold firstOn TopologyDepth.Synthesis.first
  congr 1
  funext cap
  have same := (realizableOn_iff_original T E learners allLearners cap).trans
    (TopologyDepth.Synthesis.iff_protocol T κ E fixed (Within (T := T) cap)).symm
  simp only [same]

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def CompleteOn (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (values learners : List V) (bases : V → List (List P)) : Prop :=
  ∀ cap, RealizableOn T (Environment B T κ 0) learners cap →
    ∃ seeds ∈ assignments participants values learners bases cap,
      Accepted T κ B participants values learners cap seeds

theorem completeOn_full_iff (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (participants : List P)
    (values : List V) (allV : ∀ v, v ∈ values) (bases : V → List (List P)) :
    CompleteOn T κ B participants values values bases ↔
      SeedOptimumSearch.Complete T κ B participants values bases := by
  constructor
  · intro complete cap realized
    exact complete cap (realizableOn_of_realizable T _ values realized)
  · intro complete cap realized
    exact complete cap ((realizableOn_iff_original T _ values allV cap).mp realized)

theorem accepted_realizableOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    {cap : Nat} {seeds : List (SeedHistoryFinite.W P V)}
    (accepted : Accepted T (fromTable table) B participants values learners cap seeds) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨F,_,input,agreement,checks,targets⟩ := accepted
  refine ⟨SeedReady.protocol F T (fromTable table) B participants allP values allV learners anchor
      (ExposureProfileEnvironment.table_exposure table) stable total checks input,
    SeedReady.protocol_correct F T (fromTable table) B participants allP values allV learners anchor
      (ExposureProfileEnvironment.table_exposure table) stable total checks input agreement,
    SeedReady.protocol_hiding F T (fromTable table) B participants allP values allV learners anchor
      (ExposureProfileEnvironment.table_exposure table) stable total checks input,
    rfl,fun _ fair => fair.1,?_⟩
  intro x member
  exact SeedReady.seed_target_attained F T (fromTable table) B participants allP values allV learners
    anchor (ExposureProfileEnvironment.table_exposure table) stable total checks input nonempty
    (targets x member)

theorem complete_two_values
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b) (v u : V) (different : v ≠ u) :
    CompleteOn T κ B participants values learners bases := by
  intro cap realized
  obtain ⟨Proto,correct,hide,env,_,targets⟩ := realized
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    SeedWitnessExtraction.select_all_targets Proto T κ B participants allP values allV learners
      bases basis correct exposure stable env total v u different cap targets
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
  refine ⟨normalized,?_,G,builtG,SeedNormalizationTransport.seedInput f e image input,
    SeedReady.seedAgreement_of_extension Next T κ B nextCorrect.1 nextEnv total G nextSeed,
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
    (bases : V → List (List P)) (basis : QuorumBasis T bases) :
    CompleteOn T κ B participants values learners bases := by
  intro cap realized
  apply SeedSingletonComplete.accepted_of_lower T κ B participants allP values allV learners bases basis cap
  intro k hk
  have eligible := SeedTargetEnumeration.enumerate_eligible T bases basis participants values learners hk
  have member := SeedTargetEnumeration.enumerate_learner participants values learners bases hk
  obtain ⟨_,_,_,_,_,targets⟩ := realized
  obtain ⟨_,_,_,_,within⟩ := targets (SeedTargetEnumeration.target T k eligible) member
  obtain ⟨_,_,_,d,_,_,_,_,_,after,depth⟩ := within
  exact Nat.le_trans (TopologyDepth.after_lower after) depth

/-- Completeness is proved for the supplied protected list, without replacing
it by the payload list or requiring liveness at other learners. -/
theorem complete
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b) : CompleteOn T κ B participants values learners bases := by
  classical
  by_cases distinct : ∃ v u : V, v ≠ u
  · obtain ⟨v,u,ne⟩ := distinct
    exact complete_two_values T κ B participants allP values allV learners bases basis exposure stable total v u ne
  · letI : Subsingleton V := ⟨fun v u => Classical.byContradiction (fun ne => distinct ⟨v,u,ne⟩)⟩
    exact complete_singleton T κ B participants allP values allV learners bases basis

/-- The terminating finite selector decides the protected original objective
for constant-total exposure tables. -/
theorem select_iff_realizableOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (cap : Nat) :
    (SeedOptimumSearch.select participants values learners bases table B cap).isSome = true ↔
      RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  rw [SeedOptimumSearch.select_spec T participants allP values allV learners bases basis table B stable]
  exact ⟨fun ⟨_,_,accepted⟩ => accepted_realizableOn T participants allP values allV learners anchor
    table B stable total nonempty accepted,
    complete T (fromTable table) B participants allP values allV learners bases basis
      (ExposureProfileEnvironment.table_exposure table) stable total cap⟩

theorem firstCap_eq_firstOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    SeedOptimumSearch.firstCap participants values learners bases table B bound =
      firstOn T (Environment B T (fromTable table) 0) learners bound := by
  classical
  unfold SeedOptimumSearch.firstCap firstOn
  congr 1
  funext cap
  have same := select_iff_realizableOn T participants allP values allV learners anchor bases basis
    table B stable total nonempty cap
  cases h : (SeedOptimumSearch.select participants values learners bases table B cap).isSome <;>
    simp only [h,Bool.false_eq_true,Bool.true_eq] at same ⊢
  · exact (decide_eq_false_iff_not.mpr (fun yes => same.mpr yes)).symm
  · exact decide_eq_true (same.mp trivial)

theorem synthesized_depth_eq_firstOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    (SeedOptimumSearch.synthesize participants values learners bases table B bound).map
      SeedOptimumSearch.Output.depth =
      firstOn T (Environment B T (fromTable table) 0) learners bound :=
  (SeedOptimumSearch.synthesize_depth participants values learners bases table B bound).trans
    (firstCap_eq_firstOn T participants allP values allV learners anchor bases basis table B
      stable total nonempty bound)

/-- info: 'ModalDistribution.LowerBound.SeedProtectedOptimum.complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete

/-- info: 'ModalDistribution.LowerBound.SeedProtectedOptimum.select_iff_realizableOn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_iff_realizableOn

end ModalDistribution.LowerBound.SeedProtectedOptimum
