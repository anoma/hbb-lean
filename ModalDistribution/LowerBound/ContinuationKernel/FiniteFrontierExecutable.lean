import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierTypes

/-! # Executable finite support of seed/frontier world types

The summary has a fixed width determined only by the participant list and
the finite seed history. Equal summaries imply the hereditary-cut transfer
theorem. This does not establish an abstraction of protocol continuation.
-/

namespace ModalDistribution.LowerBound.FiniteFrontierTypes.Executable

open scoped PreHistory

variable {P E : Type} [DecidableEq P] [DecidableEq (World P E)]

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_mem (n : Nat) (bits : List Bool) : bits ∈ words n ↔ bits.length = n := by
  induction n generalizing bits with
  | zero => simp [words]
  | succ n ih =>
    cases bits with
    | nil => simp [words]
    | cons b bs => cases b <;> simp [words,ih]

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

structure Bits (P : Type) where
  author : P
  seed : List Bool
  covered : List Bool
  deriving DecidableEq

def coversCheck (H : History P E) (p : P) (w : World P E) : Bool :=
  decide (∀ u ∈ H.val.toList, u.place = p → u ∈ (cone w).toList)

theorem coversCheck_spec (H : History P E) (p : P) (w : World P E) :
    coversCheck H p w = true ↔ Covers H p (cone w) := by
  simp only [coversCheck,decide_eq_true_eq,mem_toList,Covers]

def frontierCheck (H : History P E) (p : P) (w : World P E) : Bool :=
  FiniteSeedSummary.Executable.sequentialCheck p H.val && coversCheck H p w

theorem frontierCheck_spec (H : History P E) (p : P) (w : World P E)
    (seq : isSequential p H.val) : frontierCheck H p w = true ↔ Covers H p (cone w) := by
  simp only [frontierCheck,Bool.and_eq_true,
    FiniteSeedSummary.Executable.sequentialCheck_spec,coversCheck_spec,seq,true_and]

def worldBits (participants : List P) (F H : History P E) (w : World P E) : Bits P :=
  ⟨w.place,F.val.toList.map (fun u => decide (u ∈ (cone w).toList)),
    participants.map (fun p => frontierCheck H p w)⟩

def allTypes (participants : List P) (seedCount : Nat) : List (Bits P) :=
  participants.flatMap fun p => (words seedCount).flatMap fun seed =>
    (words participants.length).map fun covered => ⟨p,seed,covered⟩

theorem worldBits_mem (participants : List P) (allP : ∀ p, p ∈ participants)
    (F H : History P E) (w : World P E) :
    worldBits participants F H w ∈ allTypes participants F.val.toList.length := by
  apply List.mem_flatMap.mpr
  refine ⟨w.place,allP w.place,List.mem_flatMap.mpr ?_⟩
  refine ⟨(worldBits participants F H w).seed,?_,List.mem_map.mpr ?_⟩
  · apply (words_mem _ _).mpr
    simp [worldBits]
  · refine ⟨(worldBits participants F H w).covered,?_,rfl⟩
    apply (words_mem _ _).mpr
    simp [worldBits]

private theorem map_eq_at {A B : Type} {f g : A → B} {xs : List A}
    (same : xs.map f = xs.map g) {a : A} (member : a ∈ xs) : f a = g a := by
  induction xs with
  | nil => cases member
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.cons.inj same
    rcases List.mem_cons.mp member with rfl | member
    · exact head
    · exact ih tail member

theorem match_of_bits (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H J : History P E} (sequential : ∀ p, isSequential p H.val ↔ isSequential p J.val)
    {w z : World P E} (same : worldBits participants F H w = worldBits participants F J z) :
    Match F H J w z := by
  refine ⟨congrArg Bits.author same,?_,?_⟩
  · intro u uf
    have sameBit := map_eq_at (congrArg Bits.seed same) (mem_toList.mpr uf)
    have eqTrue := congrArg (fun b => b = true) sameBit
    simpa only [decide_eq_true_eq,mem_toList] using Iff.of_eq eqTrue
  · intro p seqH
    have sameBit := map_eq_at (congrArg Bits.covered same) (allP p)
    exact (frontierCheck_spec H p w seqH).symm.trans
      ((Iff.of_eq (congrArg (fun b => b = true) sameBit)).trans
        (frontierCheck_spec J p z ((sequential p).mp seqH)))

def present (participants : List P) (F H : History P E) (bits : Bits P) : Bool :=
  H.val.toList.any fun w => decide (worldBits participants F H w = bits)

theorem present_spec (participants : List P) (F H : History P E) (bits : Bits P) :
    present participants F H bits = true ↔
      ∃ w ∈ H.val, worldBits participants F H w = bits := by
  simp only [present,List.any_eq_true,decide_eq_true_eq,mem_toList]

structure Summary where
  sequential : List Bool
  types : List Bool
  deriving DecidableEq

def summary (participants : List P) (F H : History P E) : Summary :=
  ⟨participants.map (fun p => FiniteSeedSummary.Executable.sequentialCheck p H.val),
    (allTypes participants F.val.toList.length).map (present participants F H)⟩

theorem summary_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H J : History P E} (same : summary participants F H = summary participants F J) :
    SameTypes F H J := by
  have sequential (p : P) : isSequential p H.val ↔ isSequential p J.val := by
    have bit := map_eq_at (congrArg Summary.sequential same) (allP p)
    exact (FiniteSeedSummary.Executable.sequentialCheck_spec p H.val).symm.trans
      ((Iff.of_eq (congrArg (fun b => b = true) bit)).trans
        (FiniteSeedSummary.Executable.sequentialCheck_spec p J.val))
  refine ⟨sequential,?_,?_⟩
  · intro w hw
    have bit := map_eq_at (congrArg Summary.types same) (worldBits_mem participants allP F H w)
    have yes : present participants F H (worldBits participants F H w) = true :=
      (present_spec ..).mpr ⟨w,hw,rfl⟩
    rw [bit] at yes
    obtain ⟨z,hz,equal⟩ := (present_spec ..).mp yes
    exact ⟨z,hz,match_of_bits participants allP sequential equal.symm⟩
  · intro z hz
    have bit := map_eq_at (congrArg Summary.types same) (worldBits_mem participants allP F J z)
    have yes : present participants F J (worldBits participants F J z) = true :=
      (present_spec ..).mpr ⟨z,hz,rfl⟩
    rw [← bit] at yes
    obtain ⟨w,hw,equal⟩ := (present_spec ..).mp yes
    exact ⟨w,hw,match_of_bits participants allP sequential equal⟩

private theorem flatMap_length {A B : Type} (xs : List A) (f : A → List B)
    (k : Nat) (fixed : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,
      fixed x (List.mem_cons_self ..),ih (fun y hy => fixed y (List.mem_cons_of_mem _ hy)),
      Nat.add_mul,Nat.one_mul]
    omega

omit [DecidableEq P] in
theorem allTypes_length (participants : List P) (seedCount : Nat) :
    (allTypes participants seedCount).length =
      participants.length * (2^seedCount * 2^participants.length) := by
  unfold allTypes
  apply flatMap_length
  intro p _
  rw [← words_length seedCount]
  apply flatMap_length
  intro seed _
  simp only [List.length_map,words_length]

/-- Fixed bit width, independent of the size and causal depth of `H`. -/
theorem summary_width (participants : List P) (F H : History P E) :
    (summary participants F H).sequential.length + (summary participants F H).types.length =
      participants.length + participants.length *
        (2^F.val.toList.length * 2^participants.length) := by
  simp only [summary,List.length_map,allTypes_length]

theorem transfer_of_summary (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H J : History P E} (same : summary participants F H = summary participants F J)
    (K : History P E) (within : K.val ⊆ H.val) :
    ∃ L : History P E, L.val ⊆ J.val ∧ SameCut F H J K L :=
  transfer_cut (summary_spec participants allP same) K within

theorem transfer_nonempty_of_summary (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H J : History P E} (same : summary participants F H = summary participants F J)
    (K : History P E) (within : K.val ⊆ H.val) (nonempty : ∃ w, w ∈ K.val) :
    ∃ L : History P E, L.val ⊆ J.val ∧ SameCut F H J K L ∧ ∃ z, z ∈ L.val :=
  transfer_cut_nonempty (summary_spec participants allP same) K within nonempty

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierTypes.Executable.transfer_of_summary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transfer_of_summary

end ModalDistribution.LowerBound.FiniteFrontierTypes.Executable
