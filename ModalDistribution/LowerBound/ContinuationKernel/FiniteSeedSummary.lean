import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # A finite summary for grafting fixed early histories

Let `F` be a fixed finite hereditary history of seed tuples. An arbitrary
history `H` is summarized by its sequential participants, the members of `F`
that belong to `H`, and one barrier bit for each `u ∈ F`: every non-`F` tuple
of `u`'s author in `H` has `u` in its past. These bits determine the exact
sequential profile of `H ∪ C` for every hereditary `C ⊆ F`.

This is an exact finite abstraction of seed-graft profiles. It is not a
finite abstraction of arbitrary protocol completions.
-/

namespace ModalDistribution.LowerBound.FiniteSeedSummary

open scoped PreHistory

variable {P E : Type}

def Barrier (F H : History P E) (u : World P E) : Prop :=
  ∀ z ∈ H.val, z.place = u.place → z ∉ F.val → u ≪ z

structure SameSummary (F H J : History P E) : Prop where
  sequential : ∀ p, isSequential p H.val ↔ isSequential p J.val
  member : ∀ u ∈ F.val, u ∈ H.val ↔ u ∈ J.val
  barrier : ∀ u ∈ F.val, Barrier F H u ↔ Barrier F J u

def Compatible (H : History P E) (u : World P E) : Prop :=
  ∀ z ∈ H.val, z.place = u.place → z ≪ u ∨ u ≪ z ∨ z = u

theorem compatible_iff (F H : History P E) {u : World P E} (uf : u ∈ F.val) :
    Compatible H u ↔
      (∀ z ∈ F.val, z ∈ H.val → z.place = u.place → z ≪ u ∨ u ≪ z ∨ z = u) ∧
      Barrier F H u := by
  constructor
  · intro compatible
    refine ⟨fun z _ zh zp => compatible z zh zp, ?_⟩
    intro z zh zp outside
    rcases compatible z zh zp with before | after | same
    · exact (outside (F.time_subset uf z before)).elim
    · exact after
    · exact (outside (same ▸ uf)).elim
  · rintro ⟨inside, outside⟩ z zh zp
    by_cases zf : z ∈ F.val
    · exact inside z zf zh zp
    · exact Or.inr (Or.inl (outside z zh zp zf))

theorem compatible_of_summary {F H J : History P E} (same : SameSummary F H J)
    {u : World P E} (uf : u ∈ F.val) : Compatible H u ↔ Compatible J u := by
  rw [compatible_iff F H uf, compatible_iff F J uf]
  apply and_congr _ (same.barrier u uf)
  constructor
  · intro old z zf zj zp
    exact old z zf ((same.member z zf).mpr zj) zp
  · intro old z zf zh zp
    exact old z zf ((same.member z zf).mp zh) zp

theorem sequential_union_characterization (H C : History P E) (p : P) :
    isSequential p (unionHist H C).val ↔
      isSequential p H.val ∧ isSequential p C.val ∧
        ∀ u ∈ C.val, u.place = p → Compatible H u := by
  constructor
  · intro seq
    refine ⟨isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inl hw)) seq,
      isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inr hw)) seq, ?_⟩
    intro u uc up z zh zp
    exact seq z u (mem_unionHist.mpr (Or.inl zh)) (mem_unionHist.mpr (Or.inr uc))
      (zp.trans up) up
  · rintro ⟨hs, cs, cross⟩ z u hz hu zp up
    rcases mem_unionHist.mp hz with zh | zc <;>
      rcases mem_unionHist.mp hu with uh | uc
    · exact hs z u zh uh zp up
    · exact cross u uc up z zh (zp.trans up.symm)
    · rcases cross z zc zp u uh (up.trans zp.symm) with before | after | same
      · exact Or.inr (Or.inl before)
      · exact Or.inl after
      · exact Or.inr (Or.inr same.symm)
    · exact cs z u zc uc zp up

/-- Exact preservation of every fixed-seed graft profile, with no depth or
length restriction on the two histories being summarized. -/
theorem sequential_union_iff {F H J C : History P E} (same : SameSummary F H J)
    (within : C.val ⊆ F.val) (p : P) :
    isSequential p (unionHist H C).val ↔ isSequential p (unionHist J C).val := by
  rw [sequential_union_characterization, sequential_union_characterization]
  apply and_congr (same.sequential p)
  apply and_congr Iff.rfl
  exact forall_congr' fun u => imp_congr_ctx Iff.rfl fun uc =>
    imp_congr_ctx Iff.rfl fun _ => compatible_of_summary same (within u uc)

namespace Executable

variable [DecidableEq P] [DecidableEq (World P E)]

def memberCheck (u : World P E) (H : PreHistory P E) : Bool := decide (u ∈ H.toList)

omit [DecidableEq P] in
theorem memberCheck_spec (u : World P E) (H : PreHistory P E) :
    memberCheck u H = true ↔ u ∈ H := by
  simp only [memberCheck, decide_eq_true_eq, mem_toList]

def sequentialCheck (p : P) (H : PreHistory P E) : Bool :=
  decide (∀ z ∈ H.toList, ∀ u ∈ H.toList, z.place = p → u.place = p →
    z ∈ u.time.toList ∨ u ∈ z.time.toList ∨ z = u)

theorem sequentialCheck_spec (p : P) (H : PreHistory P E) :
    sequentialCheck p H = true ↔ isSequential p H := by
  simp only [sequentialCheck, decide_eq_true_eq, mem_toList, isSequential, World.accessible]
  exact ⟨fun h z u hz hu => h z hz u hu, fun h z hz u hu => h z u hz hu⟩

def barrierCheck (F H : History P E) (u : World P E) : Bool :=
  decide (∀ z ∈ H.val.toList, z.place = u.place → z ∉ F.val.toList → u ∈ z.time.toList)

theorem barrierCheck_spec (F H : History P E) (u : World P E) :
    barrierCheck F H u = true ↔ Barrier F H u := by
  simp only [barrierCheck, decide_eq_true_eq, mem_toList, Barrier, World.accessible]

structure Bits where
  sequential : List Bool
  member : List Bool
  barrier : List Bool
  deriving DecidableEq

/-- Exactly `participants.length + 2 * F.val.toList.length` bits. Equality of
world tuples is an explicit decidable input to this generic evaluator. -/
def summary (participants : List P) (F H : History P E) : Bits :=
  ⟨participants.map (fun p => sequentialCheck p H.val),
   F.val.toList.map (fun u => memberCheck u H.val),
   F.val.toList.map (barrierCheck F H)⟩

theorem summary_width (participants : List P) (F H : History P E) :
    (summary participants F H).sequential.length +
      (summary participants F H).member.length +
      (summary participants F H).barrier.length =
        participants.length + 2 * F.val.toList.length := by
  simp only [summary, List.length_map]
  omega

private theorem map_eq_at {A B : Type} {f g : A → B} {xs : List A}
    (same : xs.map f = xs.map g) {a : A} (member : a ∈ xs) : f a = g a := by
  induction xs with
  | nil => cases member
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.cons.inj same
    rcases List.mem_cons.mp member with rfl | inside
    · exact head
    · exact ih tail inside

/-- Equality of finite bit vectors suffices for all seed-graft profiles. -/
theorem summary_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (F H J : History P E) (same : summary participants F H = summary participants F J) :
    SameSummary F H J := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have eq : sequentialCheck p H.val = sequentialCheck p J.val :=
      map_eq_at (congrArg Bits.sequential same) (allP p)
    exact (sequentialCheck_spec p H.val).symm.trans
      ((Iff.of_eq (congrArg (fun x => x = true) eq)).trans (sequentialCheck_spec p J.val))
  · intro u uf
    have eq : memberCheck u H.val = memberCheck u J.val :=
      map_eq_at (congrArg Bits.member same) (mem_toList.mpr uf)
    exact (memberCheck_spec u H.val).symm.trans
      ((Iff.of_eq (congrArg (fun x => x = true) eq)).trans (memberCheck_spec u J.val))
  · intro u uf
    have eq : barrierCheck F H u = barrierCheck F J u :=
      map_eq_at (congrArg Bits.barrier same) (mem_toList.mpr uf)
    exact (barrierCheck_spec F H u).symm.trans
      ((Iff.of_eq (congrArg (fun x => x = true) eq)).trans (barrierCheck_spec F J u))

end Executable
end ModalDistribution.LowerBound.FiniteSeedSummary
