import ModalDistribution.LowerBound.PayloadCutoff.UnarySeedFamilies
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationPairEquivalence

/-! # Assemble one accepted protocol from a fixed pair-compatible seed family

All pair tests use the same full ambient value list, original learner
identifiers, topology, exposure table, and budgets. Every pair uses its own
initial anchors. Diagonal pairs are included. The complete finite parameters,
not only their continuation-check conjunct, pass to the family union.

The payload-indexed wrapper distinguishes a supplied payload list from the
ambient value type. It yields target witnesses only for listed payloads;
the original all-target objective additionally requires that list to cover
the ambient value type. No change of learner universe is made.
-/

namespace ModalDistribution.LowerBound.FiniteSeedAcceptanceAssembly

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open InitialContinuationAnchors (anchors)
open InactiveLearnerSeeds (unions mem_unions)
open SeedProtectedOptimum (RealizableOn)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem member_subset (family : List (Hist P V)) {G : Hist P V} (listed : G ∈ family) :
    G.val ⊆ (unions family).val :=
  fun w member => (mem_unions family w).mpr ⟨G,listed,member⟩

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem pair_subset (family : List (Hist P V)) {G K : Hist P V}
    (left : G ∈ family) (right : K ∈ family) :
    (unionHist G K).val ⊆ (unions family).val := by
  intro w member
  exact (mem_unionHist.mp member).elim (member_subset family left w) (member_subset family right w)

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem normalized (family : List (Hist P V))
    (normal : ∀ G ∈ family, GuardedLearnerFast.Compiler.NormalizedSeed G) :
    GuardedLearnerFast.Compiler.NormalizedSeed (unions family) := by
  intro w member
  obtain ⟨G,listed,inside⟩ := (mem_unions family w).mp member
  exact normal G listed w inside

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem full_input (family : List (Hist P V))
    (input : ∀ G ∈ family, SeedReady.SeedInput G) : SeedReady.SeedInput (unions family) := by
  intro w member a v label
  obtain ⟨G,listed,inside⟩ := (mem_unions family w).mp member
  exact input G listed w inside a v label

theorem parameters_of_pairs
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (family : List (Hist P V))
    (pairs : ∀ G ∈ family, ∀ K ∈ family,
      Parameters T table B participants values learners bases (unionHist G K)) :
    Parameters T table B participants values learners bases (unions family) := by
  let F := unions family
  refine ⟨?_,?_,?_⟩
  · intro d member a v label relevant
    obtain ⟨G,listed,inside⟩ := (mem_unions family d).mp member
    exact (pairs G listed G listed).1 d (mem_unionHist.mpr (Or.inl inside)) a v label relevant
  · intro d hd e he a b v u dl el valid edge
    obtain ⟨G,left,inG⟩ := (mem_unions family d).mp hd
    obtain ⟨K,right,inK⟩ := (mem_unions family e).mp he
    exact (pairs G left K right).2.1 d (mem_unionHist.mpr (Or.inl inG))
      e (mem_unionHist.mpr (Or.inr inK)) a b v u dl el valid edge
  · apply (FiniteContinuationPairChecks.checks_iff_pairs T participants allP values allV learners
      bases basis table B stable (anchors participants values F) F
      (InitialContinuationAnchors.seed_subset participants values F)
      (InitialContinuationAnchors.null_initial participants allP values F) family
      (fun _ listed => member_subset family listed)
      (fun d member _ _ _ => (mem_unions family d).mp member)).mpr
    exact fun G left K right => (pairs G left K right).2.2

theorem parameters_iff_pairs
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) (family : List (Hist P V)) :
    Parameters T table B participants values learners bases (unions family) ↔
      ∀ G ∈ family, ∀ K ∈ family,
        Parameters T table B participants values learners bases (unionHist G K) := by
  constructor
  · intro accepted G left K right
    exact UnarySeedFamilies.parameters_subset T table B participants allP values allV learners bases basis
      stable (unions family) (unionHist G K) (pair_subset family left right) accepted
  · exact parameters_of_pairs T table B participants allP values allV learners bases basis stable family

theorem diagonal_parameters
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) (F : Hist P V)
    (accepted : Parameters T table B participants values learners bases F) :
    Parameters T table B participants values learners bases (unionHist F F) :=
  UnarySeedFamilies.parameters_subset T table B participants allP values allV learners bases basis stable
    F (unionHist F F) (fun _ member => (mem_unionHist.mp member).elim id id) accepted

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem seed_target (family : List (Hist P V)) {G : Hist P V} (listed : G ∈ family)
    {T : Topology (signature V) P} {cap : Nat} {x : Target T}
    (witness : SeedReady.SeedTarget G cap x) : SeedReady.SeedTarget (unions family) cap x := by
  obtain ⟨d,member,properties⟩ := witness
  exact ⟨d,member_subset family listed d member,properties⟩

/-- One concrete compiler output serves every target covered by the fixed
family. Ordinary completion, hiding, the original live theory, and the fast
contracts all come from that same protocol. -/
theorem compiled
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (family : List (Hist P V))
    (normal : ∀ G ∈ family, GuardedLearnerFast.Compiler.NormalizedSeed G)
    (pairs : ∀ G ∈ family, ∀ K ∈ family,
      Parameters T table B participants values learners bases (unionHist G K))
    (Selected : Target T → Prop) (cap : Nat)
    (covered : ∀ x, Selected x → ∃ G ∈ family, SeedReady.SeedTarget G cap x) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x, Selected x → ∃ M ∈ Proto.executions,
        Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  let F := unions family
  have normalF := normalized family normal
  have parameters := parameters_of_pairs T table B participants allP values allV learners bases basis
    stable family pairs
  let h := GuardedLearnerFast.Compiler.assumptions F T participants allP values allV learners bases basis
    table B stable normalF parameters
  refine ⟨GuardedLearnerFast.protocol h,GuardedLearnerFast.protocol_correct h parameters.2.1,
    GuardedLearnerFast.protocol_hiding h,GuardedLearnerFast.protocol_fastGuarantees h,rfl,
    fun _ fair => fair.1,?_⟩
  intro x selected
  obtain ⟨G,listed,witness⟩ := covered x selected
  exact GuardedLearnerFast.seed_target_attained h nonempty (seed_target family listed witness)

theorem realizable
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (family : List (Hist P V))
    (normal : ∀ G ∈ family, GuardedLearnerFast.Compiler.NormalizedSeed G)
    (pairs : ∀ G ∈ family, ∀ K ∈ family,
      Parameters T table B participants values learners bases (unionHist G K))
    (cap : Nat) (covered : ∀ x : Target T, x.learner ∈ learners →
      ∃ G ∈ family, SeedReady.SeedTarget G cap x) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨Proto,correct,hidden,_,environment,network,targets⟩ :=
    compiled T table B participants allP values allV learners bases basis stable nonempty
      family normal pairs (fun x => x.learner ∈ learners) cap covered
  exact ⟨Proto,correct,hidden,environment,network,targets⟩

/-- Listed payloads are scored without modifying the ambient payload or
learner type. Correctness and the finite pair checks still use all ambient
values; only this theorem's good-case target conclusion is restricted. -/
theorem compiled_payloads
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (payloads : List V) (family : V → Hist P V)
    (normal : ∀ v ∈ payloads, GuardedLearnerFast.Compiler.NormalizedSeed (family v))
    (pairs : ∀ v ∈ payloads, ∀ u ∈ payloads,
      Parameters T table B participants values learners bases (unionHist (family v) (family u)))
    (cap : Nat) (targets : ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
      SeedReady.SeedTarget (family x.value) cap x) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  have normalized : ∀ G ∈ payloads.map family, GuardedLearnerFast.Compiler.NormalizedSeed G := by
    intro G member
    obtain ⟨v,listed,rfl⟩ := List.mem_map.mp member
    exact normal v listed
  have accepted : ∀ G ∈ payloads.map family, ∀ K ∈ payloads.map family,
      Parameters T table B participants values learners bases (unionHist G K) := by
    intro G left K right
    obtain ⟨v,listedV,rfl⟩ := List.mem_map.mp left
    obtain ⟨u,listedU,rfl⟩ := List.mem_map.mp right
    exact pairs v listedV u listedU
  obtain ⟨Proto,correct,hidden,fast,environment,network,serves⟩ :=
    compiled T table B participants allP values allV learners bases basis stable nonempty
      (payloads.map family) normalized accepted (fun x => x.learner ∈ learners ∧ x.value ∈ payloads) cap
      (fun x member => ⟨family x.value,List.mem_map.mpr ⟨x.value,member.2,rfl⟩,
        targets x member.1 member.2⟩)
  exact ⟨Proto,correct,hidden,fast,environment,network,fun x learner value => serves x ⟨learner,value⟩⟩

/-- The original all-target objective is obtained only with explicit full
payload coverage. The ambient value list used in all pair tests is unchanged. -/
theorem realizable_payloads
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (payloads : List V) (allPayloads : ∀ v, v ∈ payloads) (family : V → Hist P V)
    (normal : ∀ v ∈ payloads, GuardedLearnerFast.Compiler.NormalizedSeed (family v))
    (pairs : ∀ v ∈ payloads, ∀ u ∈ payloads,
      Parameters T table B participants values learners bases (unionHist (family v) (family u)))
    (cap : Nat) (targets : ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
      SeedReady.SeedTarget (family x.value) cap x) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨Proto,correct,hidden,_,environment,network,serves⟩ :=
    compiled_payloads T table B participants allP values allV learners bases basis stable nonempty
      payloads family normal pairs cap targets
  exact ⟨Proto,correct,hidden,environment,network,fun x member => serves x member (allPayloads x.value)⟩

/-- Accepted singles discharge diagonal pairs. This is the form used when
fresh-copy compatibility is proved only for two distinct payloads. -/
theorem realizable_payloads_of_distinct_pairs
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (payloads : List V) (allPayloads : ∀ v, v ∈ payloads) (family : V → Hist P V)
    (normal : ∀ v ∈ payloads, GuardedLearnerFast.Compiler.NormalizedSeed (family v))
    (singles : ∀ v ∈ payloads, Parameters T table B participants values learners bases (family v))
    (pairs : ∀ v ∈ payloads, ∀ u ∈ payloads, v ≠ u →
      Parameters T table B participants values learners bases (unionHist (family v) (family u)))
    (cap : Nat) (targets : ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
      SeedReady.SeedTarget (family x.value) cap x) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  apply realizable_payloads T table B participants allP values allV learners bases basis stable nonempty
    payloads allPayloads family normal _ cap targets
  intro v listedV u listedU
  by_cases same : v = u
  · subst u
    exact diagonal_parameters T table B participants allP values allV learners bases basis stable
      (family v) (singles v listedV)
  · exact pairs v listedV u listedU same

/-- info: 'ModalDistribution.LowerBound.FiniteSeedAcceptanceAssembly.parameters_iff_pairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameters_iff_pairs

/-- info: 'ModalDistribution.LowerBound.FiniteSeedAcceptanceAssembly.realizable_payloads' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable_payloads

end ModalDistribution.LowerBound.FiniteSeedAcceptanceAssembly
