import ModalDistribution.LowerBound.SeedSearch.SeedOptimumSearch
import ModalDistribution.LowerBound.SeedCompiler.SeedStartupSafety

/-! # Executable pruning to actual target witnesses

An accepted seed assignment can have extra, unused cones. This procedure
selects one checked target witness for every enumerated target and keeps
exactly their cones. Proposal provenance then implies that every retained
slow delivery cone has only its delivered proposal value. The original seed
compiler proves the continuation tests for the smaller history.
-/

namespace ModalDistribution.LowerBound.SeedWitnessPruning

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (QuorumBasis)
open ExposureSeedProjection (SeedPermissions)
open SeedTargetEnumeration (Key Witness enumerate witnessCheck target)
open SeedHistoryFinite (W H build)
open TopologyDepth.Synthesis (Target)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

def pick (participants : List P) (values : List V) (F : H P V) (cap : Nat) (k : Key P V) :
    Option (W P V) := F.val.toList.find? (witnessCheck participants values cap k)

def selected (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) : List (W P V) :=
  (enumerate participants values learners bases).filterMap (pick participants values F cap)

omit [Nonempty P] in
theorem selected_mem (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) {d : W P V}
    (member : d ∈ selected participants values learners bases F cap) : d ∈ F.val := by
  obtain ⟨k,_,found⟩ := List.mem_filterMap.mp member
  exact mem_toList.mp (List.mem_of_find?_eq_some found)

omit [Nonempty P] in
theorem selected_witness (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) {d : W P V}
    (member : d ∈ selected participants values learners bases F cap) :
    ∃ k ∈ enumerate participants values learners bases, Witness cap k d := by
  obtain ⟨k,hk,found⟩ := List.mem_filterMap.mp member
  exact ⟨k,hk,(SeedTargetEnumeration.witnessCheck_spec participants allP values allV cap k d).mp
    (List.find?_some found)⟩

def prune (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) : H P V :=
  (build (selected participants values learners bases F cap)).getD emptyHist

omit [Nonempty P] in
theorem built (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) :
    build (selected participants values learners bases F cap) =
      some (prune participants values learners bases F cap) := by
  obtain ⟨G,eq⟩ := SeedHistoryFinite.build_complete
    (selected participants values learners bases F cap)
    (fun d hd => F.time_hered (selected_mem participants values learners bases F cap hd))
  simp only [prune,eq,Option.getD_some]

omit [Nonempty P] in
theorem subset (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) :
    (prune participants values learners bases F cap).val ⊆ F.val := by
  intro w hw
  obtain ⟨d,hd,wd⟩ := (SeedHistoryFinite.build_sound
    (built participants values learners bases F cap)).1 w |>.mp hw
  have dF := selected_mem participants values learners bases F cap hd
  exact (mem_cone.mp wd).elim (fun eq => eq ▸ dF) (F.time_subset dF w)

omit [Nonempty P] in
theorem targets (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (F : H P V) (cap : Nat)
    (serves : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x) :
    ∀ x : Target T, x.learner ∈ learners →
      SeedReady.SeedTarget (prune participants values learners bases F cap) cap x := by
  intro x member
  obtain ⟨k,hk,matching⟩ := SeedTargetEnumeration.enumerate_complete T bases basis
    participants allP values allV learners x member
  have eligible := SeedTargetEnumeration.enumerate_eligible T bases basis participants values learners hk
  have targetEqual := SeedTargetEnumeration.target_eq matching eligible
  have old := serves (target T k eligible)
    (SeedTargetEnumeration.enumerate_learner participants values learners bases hk)
  change ∃ d ∈ F.val, Witness cap k d at old
  obtain ⟨d,hd,witness⟩ := old
  have existsPick : (pick participants values F cap k).isSome = true := by
    rw [pick,List.find?_isSome]
    exact ⟨d,mem_toList.mpr hd,
      (SeedTargetEnumeration.witnessCheck_spec participants allP values allV cap k d).mpr witness⟩
  cases found : pick participants values F cap k with
  | none => rw [found] at existsPick; cases existsPick
  | some e =>
    have listed : e ∈ selected participants values learners bases F cap :=
      List.mem_filterMap.mpr ⟨k,hk,found⟩
    have memberG := SeedHistoryFinite.seed_mem
      (SeedHistoryFinite.build_sound (built participants values learners bases F cap)).1 listed
    have checked : Witness cap k e :=
      (SeedTargetEnumeration.witnessCheck_spec participants allP values allV cap k e).mp
        (List.find?_some found)
    rw [← targetEqual]
    exact ⟨e,memberG,checked⟩

omit [Nonempty P] in
theorem input (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) (original : SeedReady.SeedInput F) :
    SeedReady.SeedInput (prune participants values learners bases F cap) :=
  fun d hd => original d (subset participants values learners bases F cap d hd)

omit [Nonempty P] in
theorem unary (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) (original : SeedReady.SeedInput F) :
    SeedReady.Startup.Unary (prune participants values learners bases F cap) := by
  intro d hd a u label s sd v sl
  obtain ⟨root,listed,dr⟩ := (SeedHistoryFinite.build_sound
    (built participants values learners bases F cap)).1 d |>.mp hd
  have rootF := selected_mem participants values learners bases F cap listed
  obtain ⟨k,_,_,_,_,_,_,_,p,_,_,one⟩ :=
    selected_witness participants allP values allV learners bases F cap listed
  have within (w : W P V) (wd : w ∈ cone d) : w ∈ cone root := by
    rcases mem_cone.mp dr with rfl | before
    · exact wd
    · rcases mem_cone.mp wd with rfl | prior
      · exact mem_cone.mpr (Or.inr before)
      · exact mem_cone.mpr (Or.inr ((F.time_hered rootF).trans d.time
          ⟨d.place,d.event,before⟩ w prior))
  have dF := subset participants values learners bases F cap d hd
  obtain ⟨t,td,tl⟩ := original d dF a u label
  have same : s = t := (one s (within s sd) v sl).trans
    (one t (within t (mem_cone.mpr (Or.inr td))) u tl).symm
  subst s
  have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (sl.symm.trans tl))
  simp at hs
  exact hs

theorem permissions (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) (old : SeedPermissions Proto T κ F) :
    SeedPermissions Proto T κ (prune participants values learners bases F cap) :=
  fun d hd => old d (subset participants values learners bases F cap d hd)

/-- All compiler conditions survive executable pruning. This uses the
already proved explicit seed-ready protocol, not an unknown optimizer. -/
theorem conditions (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B) (total : ∀ p h a b, κ p h a b)
    (F : H P V) (cap : Nat) (seedInput : SeedReady.SeedInput F)
    (early : SeedReady.SeedAgreement F T κ B)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (serves : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x) :
    let G := prune participants values learners bases F cap
    SeedReady.SeedInput G ∧ SeedReady.Startup.Unary G ∧ SeedReady.SeedAgreement G T κ B ∧
      ExposureSeedFiniteTest.Checks G participants values learners T κ B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget G cap x := by
  let Proto := SeedReady.protocol F T κ B participants allP values allV learners anchor
    exposure stable total checks seedInput
  have correct := SeedReady.protocol_correct F T κ B participants allP values allV learners anchor
    exposure stable total checks seedInput early
  have hide := SeedReady.protocol_hiding F T κ B participants allP values allV learners anchor
    exposure stable total checks seedInput
  have permitted := permissions Proto T κ participants values learners bases F cap
    (SeedReady.protocol_preserves_seed F T κ B participants allP values allV learners anchor
      exposure stable total checks seedInput)
  exact ⟨input participants values learners bases F cap seedInput,
    unary participants allP values allV learners bases F cap seedInput,
    SeedReady.seedAgreement_of_extension Proto T κ B correct.1 rfl total _ permitted,
    ExposureSeedFiniteTest.checks_of_extension Proto T κ B exposure stable _ participants values learners
      correct hide rfl permitted,
    targets T participants allP values allV learners bases basis F cap serves⟩

/-- info: 'ModalDistribution.LowerBound.SeedWitnessPruning.conditions' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conditions

end ModalDistribution.LowerBound.SeedWitnessPruning
