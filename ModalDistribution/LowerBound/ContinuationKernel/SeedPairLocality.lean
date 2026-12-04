import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedFiniteTest

/-! # Pair locality of the finite seed extension tests

The tests on each union of two slow-delivery cones imply the tests on the
whole finite seed history. The transfer uses the original exposure program,
full budget function, protected learner list, and exact environment.

This theorem concerns compatibility of already selected seed tuples. It does
not select compatible witnesses for a third payload from witnesses for two
payloads, and does not assert binary-payload sufficiency.
-/

namespace ModalDistribution.LowerBound.SeedPairLocality

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection ExposureSeedFiniteTest
open scoped Formula PreHistory

variable {P V : Type}

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def pair (F : H P V) (d : W P V) (hd : d ∈ F.val) (e : W P V) (he : e ∈ F.val) : H P V :=
  unionHist (coneHist F d hd) (coneHist F e he)

theorem pair_subset (F : H P V) (d : W P V) (hd : d ∈ F.val) (e : W P V) (he : e ∈ F.val) :
    (pair F d hd e he).val ⊆ F.val := by
  intro w hw
  rcases mem_unionHist.mp hw with left | right
  · rcases mem_coneHist.mp left with rfl | before
    · exact hd
    · exact F.time_subset hd w before
  · rcases mem_coneHist.mp right with rfl | before
    · exact he
    · exact F.time_subset he w before

theorem left_mem (F : H P V) (d : W P V) (hd : d ∈ F.val) (e : W P V) (he : e ∈ F.val) :
    d ∈ (pair F d hd e he).val := mem_unionHist.mpr (Or.inl (mem_coneHist.mpr (Or.inl rfl)))

theorem right_mem (F : H P V) (d : W P V) (hd : d ∈ F.val) (e : W P V) (he : e ∈ F.val) :
    e ∈ (pair F d hd e he).val := mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inl rfl)))

theorem seals_of_subset {F G K : H P V} {Live : Set P}
    (subset : G.val ⊆ F.val) (seals : DeepSeals F.val.toList K Live) :
    DeepSeals G.val.toList K Live := by
  intro p live
  obtain ⟨s,hs,author,deep⟩ := seals p live
  exact ⟨s,hs,author,fun w hw => deep w (mem_toList.mpr (subset w (mem_toList.mp hw)))⟩

variable [Nonempty P] [DecidableEq P] [DecidableEq (W P V)]

/-- A finite family of finite tests, with one family for each ordered pair of
proper slow-delivery tuples in the given finite seed history. -/
def PairChecks (F : H P V) (participants : List P) (values learners : List V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) : Prop :=
  ∀ d (hd : d ∈ F.val) a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    ∀ e (he : e ∈ F.val) b u, e.event = .some ⟨.deliverSlow,[b,u]⟩ →
      Checks (pair F d hd e he) participants values learners T κ B

/-- Compatibility tests on pairs imply the global finite test. The argument
applies each pair's semantic transfer theorem directly to the same visible
history; its seals are already deeper than every tuple in that pair. -/
theorem checks_of_pairs
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (pairs : PairChecks F participants values learners T κ B) :
    Checks F participants values learners T κ B := by
  constructor
  · intro E _ rs _ r _ d hd a v decision b learner K C valid seq visible edge quorum
    intro e he c u label
    dsimp only
    intro targetValid targetEdge
    let G := pair F d hd e he
    have dG : d ∈ G.val := left_mem F d hd e he
    have eG : e ∈ G.val := right_mem F d hd e he
    have seals : DeepSeals G.val.toList K (fun p => p ∈ rs) :=
      seals_of_subset (pair_subset F d hd e he) (sealed_has_deep_seals F.val.toList E r rs)
    have safe := cascade_of_checks T κ B exposure stable G participants allP values learners
      (pairs d hd a v decision e he c u label) K (fun p => p ∈ rs) seals dG decision learner
      valid seq (fun w hw live => sealed_subset _ _ _ _ w (visible w hw live)) edge quorum
    exact safe e eG c u label targetValid targetEdge
  · intro E _ rs _ r _ b learner v _ K valid seq quorum unique seen
    intro e he c u label
    dsimp only
    intro targetValid targetEdge
    let G := pair F e he e he
    have eG : e ∈ G.val := left_mem F e he e he
    have seals : DeepSeals G.val.toList K (fun p => p ∈ rs) :=
      seals_of_subset (pair_subset F e he e he) (sealed_has_deep_seals F.val.toList E r rs)
    have proposed : PaddedEcho.Proposed K.val v := by
      obtain ⟨w,hw,_,s,hs,sl⟩ := seen
      exact ⟨s,K.time_subset hw s hs,sl⟩
    have safe := happy_of_checks T κ B exposure stable G participants allP values allV learners
      (pairs e he c u label e he c u label) K (fun p => p ∈ rs) seals learner valid seq quorum unique proposed
    exact safe e eG c u label targetValid targetEdge

/-- Every pair test is necessary for a correct hiding protocol admitting the
specified seed tuples. Its environment and all budget entries are unchanged. -/
theorem pairs_of_extension
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (values learners : List V)
    (correct : HBB4.Local.CorrectOn Proto (fun b => b ∈ learners))
    (hide : Proto.HidingCompletion) (environment : Proto.env = Environment B T κ 0)
    (seed : SeedPermissions Proto T κ F) :
    PairChecks F participants values learners T κ B := by
  intro d hd _ _ _ e he _ _ _
  apply checks_of_extension Proto T κ B exposure stable (pair F d hd e he)
    participants values learners correct hide environment
  intro w hw A label
  exact seed w (pair_subset F d hd e he w hw) A label

/-- info: 'ModalDistribution.LowerBound.SeedPairLocality.checks_of_pairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_of_pairs

/-- info: 'ModalDistribution.LowerBound.SeedPairLocality.pairs_of_extension' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairs_of_extension

end ModalDistribution.LowerBound.SeedPairLocality
