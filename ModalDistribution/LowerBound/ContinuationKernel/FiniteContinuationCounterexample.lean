import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationKernel
import ModalDistribution.LowerBound.ContinuationKernel.FiniteSafetyCounterexample

/-! # The endpoint of a rejected finite continuation guard

Every successor of a represented node is represented, and transitions preserve
its proposed value. Consequently a rejected guard has a finite path to one
actual conflicting seed decision. Intermediate transitions may still mention
other seed families; this theorem does not erase those dependencies.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationKernel

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open FiniteContinuationRepresentatives ExposureSeedSafety ExposureSeedExtension
open FiniteSafetyCounterexample (Path)
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem node_lookup (participants : List P) (values : List V) (A : Hist P V)
    {n : Node V} (member : n ∈ nodes participants values A) :
    ∃ H, lookup participants A n.state = some H := by
  obtain ⟨H,represented,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨a,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp rest
  exact lookup_of_represented participants A ⟨H,represented,rfl⟩

theorem lookup_node_mem (participants : List P) (values : List V) (allV : ∀ v, v ∈ values)
    (A : Hist P V) {n : Node V} {H : Hist P V}
    (found : lookup participants A n.state = some H) : n ∈ nodes participants values A := by
  obtain ⟨member,same⟩ := lookup_sound participants A found
  rw [← atHistory_eq participants A H n same]
  exact node_mem participants values A H member (allV _) (allV _)

theorem successors_closed (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (A : Hist P V)
    {n target : Node V} (member : n ∈ nodes participants values A)
    (edge : target ∈ successors participants values learners bases table B A n) :
    target ∈ nodes participants values A := by
  obtain ⟨H,found⟩ := node_lookup participants values A member
  have represented := (lookup_sound participants A found).1
  simp only [successors,found] at edge
  rcases List.mem_append.mp edge with extension | normalization
  · obtain ⟨N,step,_,rfl⟩ :=
      (extensionNext_spec participants values bases table B A H _ _ target).mp extension
    obtain ⟨J,lookupJ⟩ := next_covered participants allP A represented step
    exact lookup_node_mem participants values allV A lookupJ
  · obtain ⟨nonempty,live,_,kind⟩ :=
      (normalizationNext_spec participants learners bases table A H _ _ target).mp normalization
    obtain ⟨J,lookupJ⟩ := normalized_representative participants allP A represented nonempty live
    rcases kind with rfl | ⟨b,_,_,rfl⟩ <;>
      exact lookup_node_mem participants values allV A lookupJ

theorem successor_value (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (A : Hist P V)
    {n target : Node V}
    (edge : target ∈ successors participants values learners bases table B A n) :
    target.value = n.value := by
  cases found : lookup participants A n.state with
  | none => simp only [successors,found,List.not_mem_nil] at edge
  | some H =>
    simp only [successors,found] at edge
    rcases List.mem_append.mp edge with extension | normalization
    · obtain ⟨_,_,_,rfl⟩ :=
        (extensionNext_spec participants values bases table B A H _ _ target).mp extension
      rfl
    · obtain ⟨_,_,_,kind⟩ :=
        (normalizationNext_spec participants learners bases table A H _ _ target).mp normalization
      rcases kind with rfl | ⟨_,_,_,rfl⟩ <;> rfl

theorem path_value (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (A : Hist P V)
    {n target : Node V} {length : Nat}
    (path : Path (successors participants values learners bases table B A) length n target) :
    target.value = n.value := by
  induction path with
  | refl => rfl
  | step edge _ ih => exact ih.trans (successor_value participants values learners bases table B A edge)

variable [Nonempty P]

theorem rejected_seed (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) (n : Node V) (member : n ∈ nodes participants values A)
    (rejected : kernelCheck participants values learners bases table B A F n = false) :
    ∃ length ≤ (nodes participants values A).length, ∃ target,
      Path (successors participants values learners bases table B A) length n target ∧
      target.value = n.value ∧
      ∃ H, lookup participants A target.state = some H ∧
      ∃ d, ∃ hd : d ∈ F.val, ∃ a u : V,
        d.event = .some ⟨.deliverSlow,[a,u]⟩ ∧ n.value ≠ u ∧
        Environment B T (fromTable table) 0
          (PaddedEcho.run T (fromTable table) ∅ (unionHist H (coneHist F d hd))) ∧
        ∀ p, fromTable table p (unionHist H (coneHist F d hd)).val target.learner a := by
  classical
  have closed := fun s hs t ht =>
    successors_closed participants allP values allV learners bases table B A (n := s) (target := t) hs ht
  obtain ⟨length,bound,target,path,badSafe⟩ :=
    (FiniteSafetyCounterexample.check_false_iff_unsafe (nodes participants values A)
      (baseSafe participants values bases table B A F)
      (successors participants values learners bases table B A) closed n member).mp rejected
  have targetMember := path.closed closed member
  obtain ⟨H,found⟩ := node_lookup participants values A targetMember
  have same := path_value participants values learners bases table B A path
  refine ⟨length,bound,target,path,same,H,found,?_⟩
  have notSafe : ¬ Safe F H T (fromTable table) B target.learner target.value := by
    intro safe
    have yes := (baseSafe_spec T participants allP values allV bases basis table B stable A F found).mpr safe
    exact Bool.noConfusion (yes.symm.trans badSafe)
  apply Classical.byContradiction
  intro none
  apply notSafe
  intro d hd a u label
  dsimp only
  intro valid edge
  apply Classical.byContradiction
  intro different
  exact none ⟨d,hd,a,u,label,(fun equal => different (same.trans equal)),valid,
    fun p => by
      have original := edge p
      change corrOf (symbols 0).toBase _ p _ _ _ at original
      simp only [PaddedEcho.run_corr] at original; exact original⟩

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationKernel.rejected_seed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejected_seed

end ModalDistribution.LowerBound.FiniteContinuationKernel
