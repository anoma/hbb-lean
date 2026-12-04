import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierExecutable
import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierSimulation

/-! # An exact executable finite continuation state

The state combines the seed/frontier type support, the seed-graft summary,
and one outside-seed author bit per participant. Equality is exactly the
`SameState` relation used by the checked continuation simulation.

The finite enumeration includes every bit pattern of the prescribed widths;
it does not assert that every enumerated pattern has a realizing history.
The width depends only on the participant list and fixed seed history.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationState

open FiniteFrontierTypes FiniteFrontierExtension FiniteSeedSummary
open scoped PreHistory

variable {P E : Type} [DecidableEq P] [DecidableEq (World P E)]

private theorem bool_eq {a b : Bool} (same : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem map_eq_at {A B : Type} {f g : A → B} {xs : List A}
    (same : xs.map f = xs.map g) {a : A} (member : a ∈ xs) : f a = g a :=
  (List.map_inj_left.mp same) a member

/-- The existing semantic world match determines all encoded world bits. -/
theorem worldBits_eq_of_match (participants : List P) {F H J : History P E}
    (sequential : ∀ p, isSequential p H.val ↔ isSequential p J.val)
    {w z : World P E} (matching : Match F H J w z) :
    FiniteFrontierTypes.Executable.worldBits participants F H w =
      FiniteFrontierTypes.Executable.worldBits participants F J z := by
  unfold FiniteFrontierTypes.Executable.worldBits
  congr 1
  · exact matching.1
  · apply List.map_congr_left
    intro u uf
    apply bool_eq
    simpa only [decide_eq_true_eq,mem_toList] using matching.2.1 u (mem_toList.mp uf)
  · apply List.map_congr_left
    intro p _
    apply bool_eq
    simp only [FiniteFrontierTypes.Executable.frontierCheck,Bool.and_eq_true,
      FiniteSeedSummary.Executable.sequentialCheck_spec,
      FiniteFrontierTypes.Executable.coversCheck_spec]
    constructor
    · rintro ⟨seq,covered⟩
      exact ⟨(sequential p).mp seq,(matching.2.2 p seq).mp covered⟩
    · rintro ⟨seq,covered⟩
      have old := (sequential p).mpr seq
      exact ⟨old,(matching.2.2 p old).mpr covered⟩

/-- Converse to the existing finite-frontier summary theorem. -/
theorem frontier_summary_eq (participants : List P) {F H J : History P E}
    (same : SameTypes F H J) :
    FiniteFrontierTypes.Executable.summary participants F H =
      FiniteFrontierTypes.Executable.summary participants F J := by
  unfold FiniteFrontierTypes.Executable.summary
  congr 1
  · apply List.map_congr_left
    intro p _
    exact bool_eq ((FiniteSeedSummary.Executable.sequentialCheck_spec p H.val).trans
      ((same.sequential p).trans (FiniteSeedSummary.Executable.sequentialCheck_spec p J.val).symm))
  · apply List.map_congr_left
    intro bits _
    apply bool_eq
    rw [FiniteFrontierTypes.Executable.present_spec,FiniteFrontierTypes.Executable.present_spec]
    constructor
    · rintro ⟨w,hw,label⟩
      obtain ⟨z,hz,matching⟩ := same.forward w hw
      exact ⟨z,hz,(worldBits_eq_of_match participants same.sequential matching).symm.trans label⟩
    · rintro ⟨z,hz,label⟩
      obtain ⟨w,hw,matching⟩ := same.backward z hz
      exact ⟨w,hw,(worldBits_eq_of_match participants same.sequential matching).trans label⟩

theorem frontier_summary_eq_iff (participants : List P) (allP : ∀ p, p ∈ participants)
    (F H J : History P E) :
    FiniteFrontierTypes.Executable.summary participants F H =
      FiniteFrontierTypes.Executable.summary participants F J ↔ SameTypes F H J :=
  ⟨FiniteFrontierTypes.Executable.summary_spec participants allP,frontier_summary_eq participants⟩

/-- Converse to the existing seed-graft summary theorem. -/
theorem seed_summary_eq (participants : List P) {F H J : History P E}
    (same : SameSummary F H J) :
    FiniteSeedSummary.Executable.summary participants F H =
      FiniteSeedSummary.Executable.summary participants F J := by
  unfold FiniteSeedSummary.Executable.summary
  congr 1
  · apply List.map_congr_left
    intro p _
    exact bool_eq ((FiniteSeedSummary.Executable.sequentialCheck_spec p H.val).trans
      ((same.sequential p).trans (FiniteSeedSummary.Executable.sequentialCheck_spec p J.val).symm))
  · apply List.map_congr_left
    intro u uf
    exact bool_eq ((FiniteSeedSummary.Executable.memberCheck_spec u H.val).trans
      ((same.member u (mem_toList.mp uf)).trans (FiniteSeedSummary.Executable.memberCheck_spec u J.val).symm))
  · apply List.map_congr_left
    intro u uf
    exact bool_eq ((FiniteSeedSummary.Executable.barrierCheck_spec F H u).trans
      ((same.barrier u (mem_toList.mp uf)).trans (FiniteSeedSummary.Executable.barrierCheck_spec F J u).symm))

theorem seed_summary_eq_iff (participants : List P) (allP : ∀ p, p ∈ participants)
    (F H J : History P E) :
    FiniteSeedSummary.Executable.summary participants F H =
      FiniteSeedSummary.Executable.summary participants F J ↔ SameSummary F H J :=
  ⟨FiniteSeedSummary.Executable.summary_spec participants allP F H J,seed_summary_eq participants⟩

def outsideCheck (F H : History P E) (p : P) : Bool :=
  H.val.toList.any fun w => decide (w.place = p ∧ w ∉ F.val.toList)

theorem outsideCheck_spec (F H : History P E) (p : P) :
    outsideCheck F H p = true ↔ HasOutside F H p := by
  simp only [outsideCheck,List.any_eq_true,decide_eq_true_eq,mem_toList,HasOutside]

structure State where
  frontier : FiniteFrontierTypes.Executable.Summary
  seed : FiniteSeedSummary.Executable.Bits
  outside : List Bool
  deriving DecidableEq

def summary (participants : List P) (F H : History P E) : State :=
  ⟨FiniteFrontierTypes.Executable.summary participants F H,
    FiniteSeedSummary.Executable.summary participants F H,
    participants.map (outsideCheck F H)⟩

theorem summary_eq_iff (participants : List P) (allP : ∀ p, p ∈ participants)
    (F H J : History P E) :
    summary participants F H = summary participants F J ↔ SameState F H J := by
  constructor
  · intro same
    refine ⟨FiniteFrontierTypes.Executable.summary_spec participants allP (congrArg State.frontier same),
      FiniteSeedSummary.Executable.summary_spec participants allP F H J (congrArg State.seed same),?_⟩
    intro p
    have bit : outsideCheck F H p = outsideCheck F J p :=
      map_eq_at (congrArg State.outside same) (allP p)
    exact (outsideCheck_spec F H p).symm.trans
      ((Iff.of_eq (congrArg (fun b => b = true) bit)).trans (outsideCheck_spec F J p))
  · intro same
    have frontier := frontier_summary_eq participants same.types
    have seed := seed_summary_eq participants same.summary
    have outside : participants.map (outsideCheck F H) = participants.map (outsideCheck F J) := by
      apply List.map_congr_left
      intro p _
      exact bool_eq ((outsideCheck_spec F H p).trans
        ((same.outside p).trans (outsideCheck_spec F J p).symm))
    unfold summary
    rw [frontier,seed,outside]

def typeCount (participantCount seedCount : Nat) : Nat :=
  participantCount * (2^seedCount * 2^participantCount)

def width (participantCount seedCount : Nat) : Nat :=
  3*participantCount + 2*seedCount + typeCount participantCount seedCount

def encode (s : State) : List Bool :=
  s.frontier.sequential ++ s.frontier.types ++ s.seed.sequential ++
    s.seed.member ++ s.seed.barrier ++ s.outside

def Shape (participantCount seedCount : Nat) (s : State) : Prop :=
  s.frontier.sequential.length = participantCount ∧
  s.frontier.types.length = typeCount participantCount seedCount ∧
  s.seed.sequential.length = participantCount ∧
  s.seed.member.length = seedCount ∧
  s.seed.barrier.length = seedCount ∧
  s.outside.length = participantCount

theorem summary_shape (participants : List P) (F H : History P E) :
    Shape participants.length F.val.toList.length (summary participants F H) := by
  simp only [Shape,summary,FiniteFrontierTypes.Executable.summary,
    FiniteSeedSummary.Executable.summary,List.length_map,
    FiniteFrontierTypes.Executable.allTypes_length,typeCount,true_and]

theorem encode_length {n f : Nat} {s : State} (shape : Shape n f s) :
    (encode s).length = width n f := by
  obtain ⟨fs,ft,ss,sm,sb,so⟩ := shape
  simp only [encode,List.length_append,fs,ft,ss,sm,sb,so,width]
  omega

theorem summary_width (participants : List P) (F H : History P E) :
    (encode (summary participants F H)).length = width participants.length F.val.toList.length :=
  encode_length (summary_shape participants F H)

/-- Every bit pattern with the prescribed six field lengths. Some patterns
may not be realized by a hereditary history; enumeration does not test that. -/
def allStates (participantCount seedCount : Nat) : List State :=
  (FiniteFrontierTypes.Executable.words participantCount).flatMap fun fs =>
  (FiniteFrontierTypes.Executable.words (typeCount participantCount seedCount)).flatMap fun ft =>
  (FiniteFrontierTypes.Executable.words participantCount).flatMap fun ss =>
  (FiniteFrontierTypes.Executable.words seedCount).flatMap fun sm =>
  (FiniteFrontierTypes.Executable.words seedCount).flatMap fun sb =>
  (FiniteFrontierTypes.Executable.words participantCount).map fun so =>
    ⟨⟨fs,ft⟩,⟨ss,sm,sb⟩,so⟩

theorem allStates_spec (n f : Nat) (s : State) : s ∈ allStates n f ↔ Shape n f s := by
  simp only [allStates,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨fs,hfs,ft,hft,ss,hss,sm,hsm,sb,hsb,so,hso,rfl⟩
    exact ⟨(FiniteFrontierTypes.Executable.words_mem _ _).mp hfs,
      (FiniteFrontierTypes.Executable.words_mem _ _).mp hft,
      (FiniteFrontierTypes.Executable.words_mem _ _).mp hss,
      (FiniteFrontierTypes.Executable.words_mem _ _).mp hsm,
      (FiniteFrontierTypes.Executable.words_mem _ _).mp hsb,
      (FiniteFrontierTypes.Executable.words_mem _ _).mp hso⟩
  · rintro ⟨fs,ft,ss,sm,sb,so⟩
    exact ⟨s.frontier.sequential,(FiniteFrontierTypes.Executable.words_mem _ _).mpr fs,
      s.frontier.types,(FiniteFrontierTypes.Executable.words_mem _ _).mpr ft,
      s.seed.sequential,(FiniteFrontierTypes.Executable.words_mem _ _).mpr ss,
      s.seed.member,(FiniteFrontierTypes.Executable.words_mem _ _).mpr sm,
      s.seed.barrier,(FiniteFrontierTypes.Executable.words_mem _ _).mpr sb,
      s.outside,(FiniteFrontierTypes.Executable.words_mem _ _).mpr so,rfl⟩

theorem summary_mem (participants : List P) (F H : History P E) :
    summary participants F H ∈ allStates participants.length F.val.toList.length :=
  (allStates_spec _ _ _).mpr (summary_shape participants F H)

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationState.summary_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summary_eq_iff

end ModalDistribution.LowerBound.FiniteContinuationState
