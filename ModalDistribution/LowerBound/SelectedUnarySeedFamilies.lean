import ModalDistribution.LowerBound.SelectedUnarySeedSanitization

/-! # Ordered unary families for scored payloads only

Each scored payload obtains one root per original learner/quorum/deliverer
slot. The total family function uses one of these actual families outside
the scored set; no target or unary claim is made there. Every history used
by that total function remains a subset of the same accepted seed.
-/

namespace ModalDistribution.LowerBound.SelectedUnarySeedFamilies

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open TopologyDepth.Synthesis (Target)
open SeedTargetEnumeration (Key Eligible Witness Matches target)
open UnarySeedFamilies (Family Spec keys revalue complete_at)
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

/-- This selection requires target witnesses only at the specified payload. -/
theorem choose_family (T : Topology (signature V) P) (F : Hist P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (reference v : V) (cap : Nat) (input : SeedReady.SeedInput F)
    (only : ∀ w ∈ F.val, ∀ a u, w.event = .some ⟨.deliverSlow,[a,u]⟩ → a ∈ learners)
    (targets : ∀ x : Target T, x.learner ∈ learners → x.value = v → SeedReady.SeedTarget F cap x) :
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
        (k := entry.val) entry.property) rfl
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

theorem from_realizable
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (inhabited : ∃ v, v ∈ payloads)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap) :
    ∃ F : Hist P V, ∃ families : V → Family P V (keys participants learners bases v₀),
      GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values learners bases F ∧
      (∀ v ∈ payloads, Spec T F learners cap v (families v)) ∧
      (∀ v u, GuardedLearnerFast.Compiler.NormalizedSeed
        (unionHist (families v).history (families u).history) ∧
        Parameters T table B participants values learners bases
          (unionHist (families v).history (families u).history)) := by
  classical
  obtain ⟨F,normal,parameters,input,only,targets⟩ := SelectedUnarySeedSanitization.full_seed T table B
    participants allP values allV learners payloads bases basis stable nonempty v₀ v₁ different realized
  have available (v : V) (member : v ∈ payloads) := choose_family T F participants allP learners bases
    basis v₀ v cap input only (fun x learner equal => targets x learner (equal.symm ▸ member))
  obtain ⟨fallback,fallbackMember⟩ := inhabited
  let backup := Classical.choose (available fallback fallbackMember)
  have backupGood : Spec T F learners cap fallback backup := Classical.choose_spec (available fallback fallbackMember)
  let families := fun v => if member : v ∈ payloads then Classical.choose (available v member) else backup
  have good (v : V) (member : v ∈ payloads) : Spec T F learners cap v (families v) := by
    dsimp only [families]
    rw [dif_pos member]
    exact Classical.choose_spec (available v member)
  have within (v : V) : (families v).history.val ⊆ F.val := by
    by_cases member : v ∈ payloads
    · exact (good v member).within
    · dsimp only [families]
      rw [dif_neg member]
      exact backupGood.within
  refine ⟨F,families,normal,parameters,good,?_⟩
  intro v u
  have pairWithin : (unionHist (families v).history (families u).history).val ⊆ F.val := by
    intro w member
    exact (mem_unionHist.mp member).elim (within v w) (within u w)
  exact ⟨fun w member => normal w (pairWithin w member),
    UnarySeedFamilies.parameters_subset T table B participants allP values allV learners bases basis
      stable F _ pairWithin parameters⟩

/-- info: 'ModalDistribution.LowerBound.SelectedUnarySeedFamilies.from_realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_realizable

end ModalDistribution.LowerBound.SelectedUnarySeedFamilies
