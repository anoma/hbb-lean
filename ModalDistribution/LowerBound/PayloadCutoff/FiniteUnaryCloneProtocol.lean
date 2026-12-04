import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryCloneAcceptance
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryCloneTargets
import ModalDistribution.LowerBound.PayloadCutoff.FiniteSeedAcceptanceAssembly
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryProtocolExtraction

/-! # One original-environment protocol from a cloneable unary pair

The two prototype histories have distinct payloads, equal finite diagram
codes, and aligned cross equalities. Their accepted union yields one accepted
union of copies for any finite payload list. Equal payloads in the constructed
copy list identify the same copy, so diagonal acceptance uses a single seed.
The ambient value and learner type is unchanged throughout.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryCloneProtocol

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open FiniteUnaryDiagram FiniteUnaryCopies
open FiniteUnarySharedCore (AlignedSlots)
open TopologyDepth.Synthesis (Target Within)
open SeedProtectedOptimum (RealizableOn)
open scoped Formula PreHistory

theorem equal_of_map_nodup {A C : Type} (f : A → C) (xs : List A)
    (distinct : (xs.map f).Nodup) {a b : A} (left : a ∈ xs) (right : b ∈ xs)
    (equal : f a = f b) : a = b := by
  induction xs with
  | nil => cases left
  | cons x rest ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp left with rfl | leftRest
    · rcases List.mem_cons.mp right with rfl | rightRest
      · rfl
      · exact (absent (equal.symm ▸ List.mem_map.mpr ⟨b,rightRest,rfl⟩)).elim
    · rcases List.mem_cons.mp right with rfl | rightRest
      · exact (absent (equal ▸ List.mem_map.mpr ⟨a,leftRest,rfl⟩)).elim
      · exact ih tail leftRest rightRest

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

/-- The same concrete protocol retains all ambient correctness obligations
and serves each listed payload at the prototype's original depth cap. -/
theorem compiled_payloads
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (source target : H P V) (sourceRoots targetRoots : List (W P V)) (bound : Nat)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    (sourceSlow : OnlyProtectedSlow source learners) (targetSlow : OnlyProtectedSlow target learners)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed (unionHist source target))
    (accepted : Parameters T table B participants values learners bases (unionHist source target))
    (cap : Nat) (targets : ∀ x : Target T, x.learner ∈ learners → x.value = sourceValue →
      SeedReady.SeedTarget source cap x) (payloads : List V) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  have sourceNormal : GuardedLearnerFast.Compiler.NormalizedSeed source :=
    fun w member => normal w (mem_unionHist.mpr (Or.inl member))
  have sourceAccepted : Parameters T table B participants values learners bases source :=
    UnarySeedFamilies.parameters_subset T table B participants allP values allV learners bases basis stable
      (unionHist source target) source (fun _ member => mem_unionHist.mpr (Or.inl member)) accepted
  obtain ⟨copies,copiedValues,coherent⟩ := FiniteUnaryCopies.finite_family participants allP learners
    source target sourceRoots targetRoots bound same aligned sourceBound sourceValue targetValue
    sourceUnary targetUnary different sourceSlow sourceNormal (FiniteUnaryDiagram.distinct payloads)
    (distinct_nodup payloads)
  have distinctCopies : (copies.map Clone.value).Nodup := copiedValues.symm ▸ distinct_nodup payloads
  let family := copies.map Clone.history
  have normalized : ∀ G ∈ family, GuardedLearnerFast.Compiler.NormalizedSeed G := by
    intro G member
    obtain ⟨copy,_,rfl⟩ := List.mem_map.mp member
    exact copy.normalized sourceNormal
  have pairs : ∀ G ∈ family, ∀ K ∈ family,
      Parameters T table B participants values learners bases (unionHist G K) := by
    intro G left K right
    obtain ⟨leftCopy,leftMember,rfl⟩ := List.mem_map.mp left
    obtain ⟨rightCopy,rightMember,rfl⟩ := List.mem_map.mp right
    by_cases sameValue : leftCopy.value = rightCopy.value
    · have identical := equal_of_map_nodup Clone.value copies distinctCopies leftMember rightMember sameValue
      subst rightCopy
      exact FiniteSeedAcceptanceAssembly.diagonal_parameters T table B participants allP values allV
        learners bases basis stable leftCopy.history
        (FiniteUnaryCloneTargets.parameters leftCopy T table B participants allP values allV learners
          bases basis stable sourceNormal sourceAccepted)
    · exact FiniteUnaryCloneAcceptance.parameters T table B allP values allV bases basis stable
        same aligned sourceBound targetValue sourceUnary targetUnary sourceSlow targetSlow different
        leftCopy rightCopy sameValue (coherent leftCopy leftMember rightCopy rightMember sameValue)
        normal accepted
  obtain ⟨Proto,correct,hidden,fast,environment,network,served⟩ :=
    FiniteSeedAcceptanceAssembly.compiled T table B participants allP values allV learners bases basis
      stable nonempty family normalized pairs (fun x => x.learner ∈ learners ∧ x.value ∈ payloads) cap (by
        intro x selected
        have listed : x.value ∈ copies.map Clone.value :=
          copiedValues.symm ▸ (mem_distinct x.value payloads).mpr selected.2
        obtain ⟨copy,member,value⟩ := List.mem_map.mp listed
        exact ⟨copy.history,List.mem_map.mpr ⟨copy,member,rfl⟩,
          FiniteUnaryCloneTargets.serves copy T learners cap targets x selected.1 value.symm⟩)
  exact ⟨Proto,correct,hidden,fast,environment,network,fun x learner value => served x ⟨learner,value⟩⟩

/-- Full payload coverage gives the original all-target objective. -/
theorem realizable
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (source target : H P V) (sourceRoots targetRoots : List (W P V)) (bound : Nat)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    (sourceSlow : OnlyProtectedSlow source learners) (targetSlow : OnlyProtectedSlow target learners)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed (unionHist source target))
    (accepted : Parameters T table B participants values learners bases (unionHist source target))
    (cap : Nat) (targets : ∀ x : Target T, x.learner ∈ learners → x.value = sourceValue →
      SeedReady.SeedTarget source cap x) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨Proto,correct,hidden,_,environment,network,served⟩ :=
    compiled_payloads T table B participants allP values allV learners bases basis stable nonempty
      source target sourceRoots targetRoots bound same aligned sourceBound sourceValue targetValue
      sourceUnary targetUnary different sourceSlow targetSlow normal accepted cap targets values
  exact ⟨Proto,correct,hidden,environment,network,fun x learner => served x learner (allV x.value)⟩

/-- Only the candidate payloads need witness families. The coherent triple
extracted from them supplies one prototype pair, whose copies serve any
requested finite payload list in the unchanged ambient value type. -/
theorem compiled_of_coherent
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (F : H P V) (reference : V) (cap : Nat)
    (families : V → UnarySeedFamilies.Family P V (UnarySeedFamilies.keys participants learners bases reference))
    (candidates : List V)
    (good : ∀ v ∈ candidates, UnarySeedFamilies.Spec T F learners cap v (families v))
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed F)
    (accepted : Parameters T table B participants values learners bases F)
    {a b c : V}
    (coherent : FiniteUnaryProtocolExtraction.CoherentTriple participants learners bases reference cap
      families candidates a b c) (payloads : List V) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun u => u ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun u => u ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  obtain ⟨memberA,memberB,_,different,_,_,same,_,slots⟩ := coherent
  have sourceSpec := good a memberA
  have targetSpec := good b memberB
  have bound : (nodes (families a).history).length ≤
      FiniteUnaryProtocolExtraction.nodeBound participants.length learners.length cap := by
    have count := nodes_bound_of_roots participants allP (families a).history (families a).roots cap
      sourceSpec.covers sourceSpec.honest sourceSpec.depth
    have roots : (families a).roots.length ≤ UnarySeedFamilies.targetCount participants.length learners.length := by
      rw [(families a).roots_length]
      exact UnarySeedFamilies.keys_length participants learners bases reference
    exact Nat.le_trans count (Nat.mul_le_mul_right (participants.length * cap) roots)
  have subset : (unionHist (families a).history (families b).history).val ⊆ F.val := by
    intro w member
    exact (mem_unionHist.mp member).elim (sourceSpec.within w) (targetSpec.within w)
  have pairNormal : GuardedLearnerFast.Compiler.NormalizedSeed
      (unionHist (families a).history (families b).history) := fun w member => normal w (subset w member)
  have pairAccepted := UnarySeedFamilies.parameters_subset T table B participants allP values allV
    learners bases basis stable F _ subset accepted
  have sourceUnary : Unary (families a).history a :=
    ⟨sourceSpec.clean.1,fun w member learner value label => (sourceSpec.clean.2 w member learner value label).2⟩
  have targetUnary : Unary (families b).history b :=
    ⟨targetSpec.clean.1,fun w member learner value label => (targetSpec.clean.2 w member learner value label).2⟩
  exact compiled_payloads T table B participants allP values allV learners bases basis stable nonempty
    (families a).history (families b).history (families a).roots (families b).roots
    (FiniteUnaryProtocolExtraction.nodeBound participants.length learners.length cap) same
    (FiniteUnarySharedCore.aligned_of_coherent slots) bound a b sourceUnary targetUnary different
    (fun w member learner value label => (sourceSpec.clean.2 w member learner value label).1)
    (fun w member learner value label => (targetSpec.clean.2 w member learner value label).1)
    pairNormal pairAccepted cap sourceSpec.targets payloads

theorem realizable_of_coherent
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (F : H P V) (reference : V) (cap : Nat)
    (families : V → UnarySeedFamilies.Family P V (UnarySeedFamilies.keys participants learners bases reference))
    (candidates : List V)
    (good : ∀ v ∈ candidates, UnarySeedFamilies.Spec T F learners cap v (families v))
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed F)
    (accepted : Parameters T table B participants values learners bases F)
    {a b c : V}
    (coherent : FiniteUnaryProtocolExtraction.CoherentTriple participants learners bases reference cap
      families candidates a b c) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨Proto,correct,hidden,_,environment,network,served⟩ :=
    compiled_of_coherent T table B participants allP values allV learners bases basis stable nonempty F
      reference cap families candidates good normal accepted coherent values
  exact ⟨Proto,correct,hidden,environment,network,fun x learner => served x learner (allV x.value)⟩

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCloneProtocol.compiled_payloads' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_payloads

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCloneProtocol.realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCloneProtocol.realizable_of_coherent' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable_of_coherent

end ModalDistribution.LowerBound.FiniteUnaryCloneProtocol
