import ModalDistribution.LowerBound.FiniteContinuationChecks
import ModalDistribution.LowerBound.InitialContinuationAnchors
import ModalDistribution.LowerBound.HonestExposureProvenance

/-! # Continuation guards above an initial announcement layer

If every conflicting seed cone omits an initial tuple at each participant,
the layer is safe for every protected learner. Preserving the exact initial
anchor tuples is a postfixed invariant of the continuation graph. This proves
the full guard, including changing-row continuation obligations, rather than
only the pointwise seed-safety predicate.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationStartup

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ExposureSeedSafety ExposureSeedExtension
open FiniteContinuationGuard FiniteContinuationKernel FiniteContinuationRepresentatives
open FiniteContinuationReachability FiniteFrontierExtension
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem normalized_subset (A H : Hist P V) (live : List P) :
    H.val ⊆ (normalized A H live).val := by
  intro w hw
  exact ObservationClosure.subset_layer _ live w
    (ObservationClosure.subset_layer _ live w ((rebase_members A H w).mpr hw))

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem normalized_sequential (A H : Hist P V) (live : List P) {p : P}
    (seq : isSequential p H.val) : isSequential p (normalized A H live).val := by
  apply ObservationClosure.sequential_twice_iff.mpr
  exact isSequential_of_events_in (fun w hw _ => (rebase_members A H w).mp hw) seq

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem initial_avoider_no_author {H C : Hist P V} {z : World P (signature V).EventType}
    (initial : z.time = PreHistory.empty) (present : z ∈ H.val) (absent : z ∉ C.val)
    (seq : isSequential z.place (unionHist H C).val) :
    ∀ w ∈ C.val, w.place = z.place → False := by
  intro w hw author
  rcases seq w z (mem_unionHist.mpr (Or.inr hw)) (mem_unionHist.mpr (Or.inl present))
      author rfl with before | after | equal
  · change w ∈ z.time at before
    rw [initial] at before
    cases before
  · exact absent (C.time_subset hw z after)
  · exact absent (equal ▸ hw)

theorem safe_of_initial_avoiders
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (A F H : Hist P V) (within : F.val ⊆ A.val)
    (proposals : ∀ p v, (p,.some ⟨.propose,[v]⟩,PreHistory.empty) ∈ A.val)
    (checks : FiniteContinuationChecks.Checks T table B participants values learners bases A F)
    {b v : V} (learner : b ∈ learners)
    (avoid : ∀ d (hd : d ∈ F.val) a u,
      d.event = .some ⟨.deliverSlow,[a,u]⟩ → v ≠ u →
      (∃ c ∈ learners, HonestExposureProvenance.EmptyRelated (fromTable table) a c) → ∀ p,
        ∃ z ∈ H.val, z.place = p ∧ z.time = PreHistory.empty ∧
          z ∉ (coneHist F d hd).val) :
    Safe F H T (fromTable table) B b v := by
  intro d hd a u label
  dsimp only
  intro valid edge
  by_cases equal : v = u
  · exact equal
  let C := coneHist F d hd
  let r : P := Classical.ofNonempty
  let S : Hist P V := singleHist r (.some ⟨.propose,[v]⟩)
  let J := normalized A S participants
  have seqS (p : P) : isSequential p S.val := by
    intro x y hx hy _ _
    exact Or.inr (Or.inr ((mem_singleHist.mp hx).trans (mem_singleHist.mp hy).symm))
  have seqJ (p : P) : isSequential p J.val := normalized_sequential A S participants (seqS p)
  have initialS : InitialAnchors A emptyHist S := by
    refine ⟨fun w hw => (mem_emptyHist w hw).elim,?_⟩
    intro w hw _
    obtain rfl := mem_singleHist.mp hw
    exact Or.inl (proposals r v)
  have nonemptyS : ∃ w, w ∈ S.val := ⟨_,mem_singleHist.mpr rfl⟩
  have validS : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ S) :=
    ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
      rfl (PaddedEcho.run_corr ..) (fun p _ => seqS p)
  obtain ⟨Q,quorum⟩ := (T b).nonempty
  have listedParticipants : participants ∈ ExposureSeedFiniteTest.liveLists participants := by
    apply List.mem_map.mpr
    refine ⟨fun _ => true,ExposureProfileEnvironment.profiles_complete participants allP (fun _ => true),?_⟩
    simp
  have guardJ : Guard participants values learners bases table B A F J b v := by
    apply checks.happy_of_history allP stable initialS nonemptyS participants
      listedParticipants learner validS
      (fun p _ => seqS p) ⟨Q,quorum,fun p _ => allP p⟩
    intro w hw z proposal
    obtain rfl := mem_singleHist.mp hw
    have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj proposal)).symm
    simp at hs
    exact hs
  have safeJ := guardJ.safe T allP allV basis stable within
  have relevant : ∃ c ∈ learners, HonestExposureProvenance.EmptyRelated (fromTable table) a c := by
    refine ⟨b,learner,?_⟩
    apply HonestExposureProvenance.emptyRelated_of_edge (table_exposure table) stable participants allP valid
      (p := r)
    have opposite := valid.1.1.correlationSymm (PreHistory.happensBeforeEq_refl _) (edge r)
    change corrOf (symbols 0).toBase _ r _ a b at opposite
    simp only [PaddedEcho.run_corr] at opposite; exact opposite
  have keep (p : P) : isSequential p (unionHist H C).val →
      isSequential p (unionHist J C).val := by
    intro seq
    obtain ⟨z,hz,author,initial,absent⟩ := avoid d hd a u label equal relevant p
    have noAuthor := initial_avoider_no_author initial hz absent (author.symm ▸ seq)
    apply isSequential_of_events_in (H' := J.val) _ (seqJ p)
    intro w hw same
    rcases mem_unionHist.mp hw with old | seed
    · exact old
    · exact (noAuthor w seed (same.trans author.symm)).elim
  have validJ : Environment B T (fromTable table) 0
      (PaddedEcho.run T (fromTable table) ∅ (unionHist J C)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
      rfl (PaddedEcho.run_corr ..) keep
  apply safeJ d hd a u label validJ
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T (fromTable table) ∅ (unionHist J C))
    p (unionHist J C).val b a
  rw [PaddedEcho.run_corr]
  apply ExposureProfileOrder.correlation_of_sequential_mono (table_exposure table) stable
    participants allP valid keep p p
  have original := edge p
  change corrOf (symbols 0).toBase _ p _ _ _ at original
  simp only [PaddedEcho.run_corr] at original; exact original

/-- Every represented history extending an exact anchor history survives the
kernel if all such extensions are safe for all protected learners. -/
theorem guard_of_anchor_floor
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (A F I H : Hist P V) (anchor : I.val ⊆ A.val)
    (initial : InitialAnchors A emptyHist H) (included : I.val ⊆ H.val)
    {a v : V} (learner : a ∈ learners)
    (safeAbove : ∀ J : Hist P V, I.val ⊆ J.val → ∀ b ∈ learners,
      Safe F J T (fromTable table) B b v) :
    Guard participants values learners bases table B A F H a v := by
  let X : Set (Node V) := fun n => ∃ R, lookup participants A n.state = some R ∧
    I.val ⊆ R.val ∧ n.learner ∈ learners ∧ n.value = v
  have ofHistory {N : Hist P V} {b u : V}
      (initialN : InitialAnchors A emptyHist N) (sub : I.val ⊆ N.val)
      (member : b ∈ learners) (equal : u = v) : X (atHistory participants A N b u) := by
    obtain ⟨R,found⟩ := lookup_complete participants allP A N initialN
    have same := lookup_same_state participants allP A N found
    exact ⟨R,found,fun w hw => (same.summary.member w (anchor w hw)).mp (sub w hw),member,equal⟩
  have subset : ∀ n ∈ X, n ∈ nodes participants values A := by
    rintro n ⟨R,found,_⟩
    obtain ⟨represented,key⟩ := lookup_sound participants A found
    rw [← atHistory_eq participants A R n key]
    exact node_mem participants values A R represented (allV _) (allV _)
  have postfixed : FiniteSafetyKernel.Postfixed
      (baseSafe participants values bases table B A F)
      (successors participants values learners bases table B A) X := by
    rintro n ⟨R,found,sub,member,equal⟩
    have represented := (lookup_sound participants A found).1
    have initialR := reps_initial participants A represented
    constructor
    · apply (baseSafe_spec T participants allP values allV bases basis table B stable A F found).mpr
      simpa only [equal] using safeAbove R sub n.learner member
    · intro target edge
      simp only [successors,found] at edge
      rcases List.mem_append.mp edge with extension | normalization
      · obtain ⟨N,step,_,rfl⟩ :=
          (extensionNext_spec participants values bases table B A R _ _ target).mp extension
        have extensionN := step_initialAnchors (FiniteContinuationTransitions.next_sound participants A R N step).1
        exact ofHistory (initialR.trans extensionN) (fun w hw => extensionN.1 w (sub w hw)) member equal
      · obtain ⟨nonempty,live,_,kind⟩ :=
          (normalizationNext_spec participants learners bases table A R _ _ target).mp normalization
        have initialN := normalized_initial initialR nonempty live
        have subN : I.val ⊆ (normalized A R live).val :=
          fun w hw => normalized_subset A R live w (sub w hw)
        rcases kind with rfl | ⟨b,protectedLearner,_,rfl⟩
        · exact ofHistory initialN subN member equal
        · exact ofHistory initialN subN protectedLearner equal
  apply decide_eq_true
  exact FiniteSafetyKernel.greatest (nodes participants values A)
    (baseSafe participants values bases table B A F)
    (successors participants values learners bases table B A) X subset postfixed
    (atHistory participants A H a v) (ofHistory initial included learner rfl)

/-- An anchored initial layer excluding every opposing seed cone admits
public echoes for every protected learner, including with changing rows. -/
theorem guard_of_initial_avoiders
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (A F I : Hist P V) (within : F.val ⊆ A.val) (anchor : I.val ⊆ A.val)
    (proposals : ∀ p v, (p,.some ⟨.propose,[v]⟩,PreHistory.empty) ∈ A.val)
    (checks : FiniteContinuationChecks.Checks T table B participants values learners bases A F)
    {a v : V} (learner : a ∈ learners)
    (avoid : ∀ d (hd : d ∈ F.val) b u,
      d.event = .some ⟨.deliverSlow,[b,u]⟩ → v ≠ u →
      (∃ c ∈ learners, HonestExposureProvenance.EmptyRelated (fromTable table) b c) → ∀ p,
        ∃ z ∈ I.val, z.place = p ∧ z.time = PreHistory.empty ∧
          z ∉ (coneHist F d hd).val) :
    Guard participants values learners bases table B A F I a v := by
  apply guard_of_anchor_floor T table B participants allP values allV learners bases basis stable
    A F I I anchor ⟨fun w hw => (mem_emptyHist w hw).elim,fun w hw _ => Or.inl (anchor w hw)⟩
    (fun _ hw => hw) learner
  intro J sub b member
  apply safe_of_initial_avoiders T table B participants allP values allV learners bases basis stable
    A F J within proposals checks member
  intro d hd c u label different relevant p
  obtain ⟨z,hz,author,initial,absent⟩ := avoid d hd c u label different relevant p
  exact ⟨z,sub z hz,author,initial,absent⟩

end ModalDistribution.LowerBound.FiniteContinuationStartup
