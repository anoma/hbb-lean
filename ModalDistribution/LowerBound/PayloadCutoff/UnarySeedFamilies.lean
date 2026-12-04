import ModalDistribution.LowerBound.PayloadCutoff.UnarySeedSanitization
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationRestriction
import ModalDistribution.LowerBound.SeedSearch.SeedSearchSize

/-! # Ordered unary target families from one original realization

The target-slot list is fixed before a payload is chosen. Each payload has
one root at each slot, and the resulting history is exactly the union of
those root cones. Its root bound depends on participants and protected
learners, independently of the number of payloads. Every pair of selected
histories retains the original finite continuation parameters.
-/

namespace ModalDistribution.LowerBound.UnarySeedFamilies

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open InitialContinuationAnchors (anchors)
open SeedTargetEnumeration (Key Eligible Witness Matches target)
open SeedProtectedOptimum (RealizableOn)
open TopologyDepth.Synthesis (Target)
open scoped Formula PreHistory

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

def revalue (k : Key P V) (v : V) : Key P V := ⟨k.learner,v,k.quorum,k.deliverer⟩

def Clean (learners : List V) (v : V) (H : Hist P V) : Prop :=
  (∀ w ∈ H.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → u = v) ∧
  (∀ w ∈ H.val, ∀ a u, w.event = .some ⟨.deliverSlow,[a,u]⟩ → a ∈ learners ∧ u = v)

structure Family (P V : Type) (keys : List (Key P V)) where
  root : {k : Key P V // k ∈ keys} → W P V
  history : Hist P V

def Family.roots {keys : List (Key P V)} (family : Family P V keys) : List (W P V) :=
  keys.attach.map family.root

theorem Family.roots_length {keys : List (Key P V)} (family : Family P V keys) :
    family.roots.length = keys.length := by
  simp only [Family.roots,List.length_map,List.length_attach]

structure Spec (T : Topology (signature V) P) (F : Hist P V) (learners : List V)
    (cap : Nat) (v : V) {keys : List (Key P V)} (family : Family P V keys) : Prop where
  within : family.history.val ⊆ F.val
  members : ∀ entry, family.root entry ∈ F.val
  witness : ∀ entry, Witness cap (revalue entry.val v) (family.root entry)
  covers : SeedHistoryFinite.Covers family.roots family.history
  clean : Clean learners v family.history
  targets : ∀ x : Target T, x.learner ∈ learners → x.value = v →
    SeedReady.SeedTarget family.history cap x

theorem Spec.formed {T : Topology (signature V) P} {F : Hist P V} {learners : List V}
    {cap : Nat} {v : V} {keys : List (Key P V)} {family : Family P V keys}
    (good : Spec T F learners cap v family) :
    ∀ d ∈ family.roots, isHereditarilyTransitive d.time := by
  intro d member
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp member
  exact F.time_hered (good.members entry)

theorem Spec.honest {T : Topology (signature V) P} {F : Hist P V} {learners : List V}
    {cap : Nat} {v : V} {keys : List (Key P V)} {family : Family P V keys}
    (good : Spec T F learners cap v family) : ∀ d ∈ family.roots, HonestCone d := by
  intro d member
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp member
  exact (good.witness entry).2.2.2.1

theorem Spec.depth {T : Topology (signature V) P} {F : Hist P V} {learners : List V}
    {cap : Nat} {v : V} {keys : List (Key P V)} {family : Family P V keys}
    (good : Spec T F learners cap v family) : ∀ d ∈ family.roots, worldDepth d ≤ cap := by
  intro d member
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp member
  exact (good.witness entry).2.2.2.2.2.1

def targetCount (participants learners : Nat) : Nat := learners * (2^participants * participants)

variable [DecidableEq P]

/-- A single reference payload fixes the ordered target slots. Eligibility
depends only on the learner, quorum, and designated deliverer. -/
def keys (participants : List P) (learners : List V) (bases : V → List (List P)) (reference : V) :
    List (Key P V) := SeedTargetEnumeration.enumerate participants [reference] learners bases

theorem keys_length (participants : List P) (learners : List V)
    (bases : V → List (List P)) (reference : V) :
    (keys participants learners bases reference).length ≤ targetCount participants.length learners.length := by
  simpa only [keys,targetCount,List.length_singleton,Nat.one_mul] using
    SeedSearchSize.targets_length_le participants [reference] learners bases

theorem complete_at (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (payloads learners : List V) (x : Target T)
    (learner : x.learner ∈ learners) (payload : x.value ∈ payloads) :
    ∃ k ∈ SeedTargetEnumeration.enumerate participants payloads learners bases, Matches k x := by
  obtain ⟨quorum,listed,same⟩ := ExposureSeedFiniteTest.liveLists_complete participants allP x.quorum
  let k : Key P V := ⟨x.learner,x.value,quorum,x.deliverer⟩
  have matching : Matches k x := ⟨rfl,rfl,same,rfl⟩
  refine ⟨k,List.mem_filter.mpr ⟨?_,(SeedTargetEnumeration.eligibleCheck_spec T bases basis k).mpr
    (SeedTargetEnumeration.matches_eligible matching)⟩,matching⟩
  exact List.mem_flatMap.mpr ⟨x.learner,learner,List.mem_flatMap.mpr
    ⟨x.value,payload,List.mem_flatMap.mpr ⟨quorum,listed,
      List.mem_map.mpr ⟨x.deliverer,allP x.deliverer,rfl⟩⟩⟩⟩

variable [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem choose_family (T : Topology (signature V) P) (F : Hist P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (reference v : V) (cap : Nat)
    (input : SeedReady.SeedInput F)
    (only : ∀ w ∈ F.val, ∀ a u, w.event = .some ⟨.deliverSlow,[a,u]⟩ → a ∈ learners)
    (targets : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x) :
    ∃ family : Family P V (keys participants learners bases reference),
      Spec T F learners cap v family := by
  classical
  let slots := keys participants learners bases reference
  have eligible (entry : {k : Key P V // k ∈ slots}) : Eligible T (revalue entry.val v) :=
    SeedTargetEnumeration.enumerate_eligible T bases basis participants [reference] learners
      (k := entry.val) entry.property
  have available (entry : {k : Key P V // k ∈ slots}) :
      ∃ d ∈ F.val, Witness cap (revalue entry.val v) d :=
    targets (target T (revalue entry.val v) (eligible entry))
      (SeedTargetEnumeration.enumerate_learner participants [reference] learners bases
        (k := entry.val) entry.property)
  let picked := fun entry : {k : Key P V // k ∈ slots} => Classical.choose (available entry)
  have pickedSpec (entry : {k : Key P V // k ∈ slots}) :
      picked entry ∈ F.val ∧ Witness cap (revalue entry.val v) (picked entry) :=
    Classical.choose_spec (available entry)
  let roots := slots.attach.map picked
  have formed : ∀ d ∈ roots, isHereditarilyTransitive d.time := by
    intro d member
    obtain ⟨entry,_,rfl⟩ := List.mem_map.mp member
    exact F.time_hered (pickedSpec entry).1
  obtain ⟨H,built⟩ := SeedHistoryFinite.build_complete roots formed
  have cover := (SeedHistoryFinite.build_sound built).1
  have within : H.val ⊆ F.val := by
    intro w member
    obtain ⟨d,listed,before⟩ := (cover w).mp member
    obtain ⟨entry,_,rfl⟩ := List.mem_map.mp listed
    exact (mem_cone.mp before).elim
      (fun equal => equal ▸ (pickedSpec entry).1) (F.time_subset (pickedSpec entry).1 w)
  refine ⟨⟨picked,H⟩,⟨within,fun entry => (pickedSpec entry).1,
    fun entry => (pickedSpec entry).2,cover,?_,?_⟩⟩
  · constructor
    · intro w member u label
      obtain ⟨d,listed,before⟩ := (cover w).mp member
      obtain ⟨entry,_,rfl⟩ := List.mem_map.mp listed
      obtain ⟨s,_,proposal,unique⟩ := (pickedSpec entry).2.2.2.2.2.2.2
      have equal := unique w before u label
      subst w
      simpa [revalue] using
        congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans proposal))
    · intro w member a u label
      obtain ⟨d,listed,before⟩ := (cover w).mp member
      obtain ⟨entry,_,rfl⟩ := List.mem_map.mp listed
      exact ⟨only w (within w member) a u label,
        UnarySeedSanitization.slow_payload_of_unique input (pickedSpec entry).1
          (pickedSpec entry).2.2.2.2.2.2.2 before label⟩
  · intro x learner value
    let x₀ : Target T := ⟨x.learner,reference,x.quorum,x.quorum_ok,x.deliverer,x.member,x.other⟩
    obtain ⟨k,listed,matching⟩ := complete_at T bases basis participants allP [reference] learners
      x₀ learner (List.mem_singleton.mpr rfl)
    let entry : {k : Key P V // k ∈ slots} := ⟨k,listed⟩
    have matching' : Matches (revalue k v) x :=
      ⟨matching.1,value.symm,matching.2.2.1,matching.2.2.2⟩
    have rootMember : picked entry ∈ H.val :=
      SeedHistoryFinite.seed_mem cover (List.mem_map.mpr ⟨entry,List.mem_attach ..,rfl⟩)
    have witness : SeedReady.SeedTarget H cap (target T (revalue k v) (eligible entry)) :=
      ⟨picked entry,rootMember,(pickedSpec entry).2⟩
    exact SeedTargetEnumeration.target_eq matching' (eligible entry) ▸ witness

variable [Nonempty P]

theorem parameters_subset
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (F G : Hist P V) (within : G.val ⊆ F.val)
    (parameters : Parameters T table B participants values learners bases F) :
    Parameters T table B participants values learners bases G := by
  refine ⟨fun d member a v label relevant => parameters.1 d (within d member) a v label relevant,?_,?_⟩
  · intro d hd e he a b v u dl el valid edge
    exact parameters.2.1 d (within d hd) e (within e he) a b v u dl el valid edge
  · exact FiniteContinuationRestriction.restrict_checks T participants allP values allV learners bases basis
      table B stable (anchors participants values F) F G
      (InitialContinuationAnchors.seed_subset participants values F) within
      (InitialContinuationAnchors.null_initial participants allP values F) parameters.2.2

/-- The selections for all payloads come from one accepted seed. Therefore
every pair has the exact continuation parameters on its own anchors, rather
than merely having separately chosen compatible witnesses. -/
theorem from_realizable
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : RealizableOn T (Environment B T (fromTable table) 0) learners cap) :
    ∃ F : Hist P V, ∃ families : V → Family P V (keys participants learners bases v₀),
      GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values learners bases F ∧
      (∀ v, Spec T F learners cap v (families v)) ∧
      (∀ v u, GuardedLearnerFast.Compiler.NormalizedSeed
        (unionHist (families v).history (families u).history) ∧
        Parameters T table B participants values learners bases
          (unionHist (families v).history (families u).history)) := by
  classical
  obtain ⟨F,normal,parameters,input,only,targets⟩ :=
    UnarySeedSanitization.full_seed T table B participants allP values allV learners bases basis
      stable nonempty v₀ v₁ different realized
  have available (v : V) := choose_family T F participants allP learners bases basis v₀ v cap input only targets
  let families := fun v => Classical.choose (available v)
  have good (v : V) : Spec T F learners cap v (families v) := Classical.choose_spec (available v)
  refine ⟨F,families,normal,parameters,good,?_⟩
  intro v u
  have within : (unionHist (families v).history (families u).history).val ⊆ F.val := by
    intro w member
    exact (mem_unionHist.mp member).elim ((good v).within w) ((good u).within w)
  exact ⟨fun w member => normal w (within w member),
    parameters_subset T table B participants allP values allV learners bases basis stable F _ within parameters⟩

/-- info: 'ModalDistribution.LowerBound.UnarySeedFamilies.from_realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_realizable

end ModalDistribution.LowerBound.UnarySeedFamilies
