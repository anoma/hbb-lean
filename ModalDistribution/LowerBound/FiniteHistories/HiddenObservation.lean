import ModalDistribution.LowerBound.FiniteHistories.ObservationClosure
import ModalDistribution.LowerBound.HBB4Analysis.StableCompletion

/-!
# Observation closure with a retained hidden history

Only worlds of live participants must occur in the visible extension. The old
history may retain other worlds which no new observer sees.
-/

namespace ModalDistribution.LowerBound.HiddenObservation

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open HBB4.Stable.Construction (append mem_append append_subset)
open scoped PreHistory Formula

variable {P E : Type}

/-- Appending above the visible history preserves sequentiality in the retained
union when the acting participant's old worlds are all visible. -/
theorem union_append_sequential_iff {A H : History P E} {p q : P} {e : MaybeEvent E}
    (hvisible : ∀ t ∈ A.val, t.place = p → t ∈ H.val) :
    isSequential (Event := E) q (unionHist A (append H p e)).val ↔
      isSequential (Event := E) q (unionHist A H).val := by
  have hsub : (unionHist A H).val ⊆ (unionHist A (append H p e)).val := by
    intro t ht
    rcases mem_unionHist.mp ht with ht | ht
    · exact mem_unionHist.mpr (Or.inl ht)
    · exact mem_unionHist.mpr (Or.inr (append_subset H p e t ht))
  constructor
  · intro hs
    exact isSequential_of_events_in (fun t ht _ => hsub t ht) hs
  · intro hs t u ht hu htp hup
    have split : ∀ x ∈ (unionHist A (append H p e)).val,
        x = (p, e, H.val) ∨ x ∈ (unionHist A H).val := by
      intro x hx
      rcases mem_unionHist.mp hx with hx | hx
      · exact Or.inr (mem_unionHist.mpr (Or.inl hx))
      · rcases mem_append.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (mem_unionHist.mpr (Or.inr hx))
    have old_visible : ∀ x ∈ (unionHist A H).val, x.place = p → x ∈ H.val := by
      intro x hx hp
      rcases mem_unionHist.mp hx with hx | hx
      · exact hvisible x hx hp
      · exact hx
    rcases split t ht with rfl | ht
    · rcases split u hu with rfl | hu
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (old_visible u hu (hup.trans htp.symm)))
    · rcases split u hu with rfl | hu
      · exact Or.inl (old_visible t ht (htp.trans hup.symm))
      · exact hs t u ht hu htp hup

theorem union_layer_sequential_iff {A H : History P E} {ps : List P} {q : P}
    (hvisible : ∀ t ∈ A.val, t.place ∈ ps → t ∈ H.val) :
    isSequential (Event := E) q (unionHist A (ObservationClosure.layer H ps)).val ↔
      isSequential (Event := E) q (unionHist A H).val := by
  have hsub : (unionHist A H).val ⊆ (unionHist A (ObservationClosure.layer H ps)).val := by
    intro t ht
    rcases mem_unionHist.mp ht with ht | ht
    · exact mem_unionHist.mpr (Or.inl ht)
    · exact mem_unionHist.mpr (Or.inr (ObservationClosure.subset_layer H ps t ht))
  constructor
  · exact fun hs => isSequential_of_events_in (fun t ht _ => hsub t ht) hs
  · intro hs t u ht hu htp hup
    have split : ∀ x ∈ (unionHist A (ObservationClosure.layer H ps)).val,
        (∃ p ∈ ps, x = ObservationClosure.tick H p) ∨ x ∈ (unionHist A H).val := by
      intro x hx
      rcases mem_unionHist.mp hx with hx | hx
      · exact Or.inr (mem_unionHist.mpr (Or.inl hx))
      · rcases ObservationClosure.mem_layer.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (mem_unionHist.mpr (Or.inr hx))
    have old_visible : ∀ x ∈ (unionHist A H).val, x.place ∈ ps → x ∈ H.val := by
      intro x hx hp
      rcases mem_unionHist.mp hx with hx | hx
      · exact hvisible x hx hp
      · exact hx
    rcases split t ht with ⟨p, hp, rfl⟩ | ht
    · rcases split u hu with ⟨r, _, rfl⟩ | hu
      · exact Or.inr (Or.inr (by
          have heq : p = r := htp.trans hup.symm
          rw [heq]))
      · have hup' : u.place = p := hup.trans htp.symm
        exact Or.inr (Or.inl (old_visible u hu (hup' ▸ hp)))
    · rcases split u hu with ⟨r, hr, rfl⟩ | hu
      · have htp' : t.place = r := htp.trans hup.symm
        exact Or.inl (old_visible t ht (htp' ▸ hr))
      · exact hs t u ht hu htp hup

theorem union_twice_sequential_iff {A H : History P E} {ps : List P} {q : P}
    (hvisible : ∀ t ∈ A.val, t.place ∈ ps → t ∈ H.val) :
    isSequential (Event := E) q (unionHist A (ObservationClosure.twice H ps)).val ↔
      isSequential (Event := E) q (unionHist A H).val :=
  (union_layer_sequential_iff (fun t ht hp =>
    ObservationClosure.subset_layer H ps t (hvisible t ht hp))).trans
      (union_layer_sequential_iff hvisible)

variable {S : Signature} [Nonempty P]
variable {H : History P S.EventType} {ps : List P} {M : Model S P}
variable {liveSymb : S.PredSymb}

/-- A restricted Knowledge witness at a live participant can be replaced in the
first observation layer even when silent worlds remain in the full history. -/
theorem body_witness
    (_hsub : (ObservationClosure.twice H ps).val ⊆ M.history.val)
    (hlive : ∀ w : World P S.EventType,
      (⟪w⟫ ⊨[M] Formula.predicate0 liveSymb) ↔ w.place ∈ ps)
    (hvisible : ∀ t ∈ M.history.val, t.place ∈ ps →
      t ∈ (ObservationClosure.twice H ps).val)
    {φ : Formula S} (ha : KnowledgeBody φ) (q : P)
    (h : ⟪finalWorld M q⟫ ⊨[M] ↓ᶠ ((Formula.predicate0 liveSymb) ∧ᶠ φ)) :
    ⟪(q, †, (ObservationClosure.layer H ps).val)⟫ ⊨[M] ↓ᶠ φ := by
  obtain ⟨t, ht, htp, hs⟩ := (Sat.past M (finalWorld M q) _).mp h
  obtain ⟨hl, hb⟩ := (Sat.and ..).mp hs
  have htp' : t.place = q := htp
  have hq : q ∈ ps := htp' ▸ (hlive t).mp hl
  have htvis := hvisible t ht ((hlive t).mp hl)
  have atom_before {u : World P S.EventType} {e : S.EventType}
      (hu : u ≪ t) (he : ⟪u⟫ ⊨[M] Formula.ofEvent e) : u ∈ H.val :=
    ObservationClosure.twice_atom_original
      ((ObservationClosure.twice H ps).time_subset htvis u hu) (ofEvent_iff.mp he).1
  cases ha with
  | event e =>
    exact (Sat.past ..).mpr ⟨t, ObservationClosure.subset_layer H ps t
      (ObservationClosure.twice_atom_original htvis (ofEvent_iff.mp hb).1), htp, hb⟩
  | known e =>
    obtain ⟨u, hu, he⟩ := observedAt_iff.mpr hb
    have hk : ⟪ObservationClosure.tick H q⟫ ⊨[M] ♢ᶠ↓[[]] (Formula.ofEvent e) :=
      observedAt_iff.mp ⟨u, atom_before hu he, he⟩
    exact (Sat.past ..).mpr ⟨ObservationClosure.tick H q,
      ObservationClosure.tick_mem hq, rfl, hk⟩
  | quorum l e =>
    obtain ⟨Q, hQ, hAll⟩ := quorum_exists_iff.mp hb
    have hk : ⟪ObservationClosure.tick H q⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent e) := by
      apply quorum_exists_iff.mpr
      refine ⟨Q, hQ, fun r hr => ?_⟩
      obtain ⟨u, hu, hup, he⟩ := hAll r hr
      exact ⟨u, atom_before hu he, hup, he⟩
    exact (Sat.past ..).mpr ⟨ObservationClosure.tick H q,
      ObservationClosure.tick_mem hq, rfl, hk⟩

/-- Two visible null layers establish all original restricted Knowledge axioms.
No observation of retained hidden worlds is required. -/
theorem thyLive
    (hsub : (ObservationClosure.twice H ps).val ⊆ M.history.val)
    (hlive : ∀ w : World P S.EventType,
      (⟪w⟫ ⊨[M] Formula.predicate0 liveSymb) ↔ w.place ∈ ps)
    (hvisible : ∀ t ∈ M.history.val, t.place ∈ ps →
      t ∈ (ObservationClosure.twice H ps).val)
    (hseq : ∀ p ∈ ps, isSequential (Event := S.EventType) p M.history.val) :
    M ⊨ᵀ ThyLive liveSymb := by
  intro ax hax w hw
  rcases hax with rfl | rfl | ⟨ls, φ, ha, rfl⟩ | ⟨ls, φ, ha, rfl⟩
  · apply Sat.and_intro
    · exact fun hl => (hlive (finalWorld M w.place)).mpr ((hlive w).mp hl)
    · exact fun hl => (hlive w).mpr ((hlive (finalWorld M w.place)).mp hl)
  · intro hl
    have hs := hseq w.place ((hlive w).mp hl)
    rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with ht | ht
    · exact History.sequentiality_of_predecessor (H := M.history) ht hs
    · rw [ht]; exact hs
  · intro hknown hl
    have hp : w.place ∈ ps := (hlive w).mp hl
    apply (Sat.sometime ..).mpr
    refine ⟨ObservationClosure.tick (ObservationClosure.layer H ps) w.place,
      hsub _ (ObservationClosure.tick_mem hp), rfl, ?_⟩
    change Sat.check M (fun q =>
      ⟪(q, †, (ObservationClosure.layer H ps).val)⟫ ⊨[M] ↓ᶠ φ) ls Set.univ
    exact Sat.check_of_imp (body_witness hsub hlive hvisible ha) hknown
  · intro hknown hl
    have hp : w.place ∈ ps := (hlive w).mp hl
    apply (Sat.sometime ..).mpr
    refine ⟨ObservationClosure.tick (ObservationClosure.layer H ps) w.place,
      hsub _ (ObservationClosure.tick_mem hp), rfl, ?_⟩
    change (Sat.check M (fun q =>
      (⟪(q, †, (ObservationClosure.layer H ps).val)⟫ ⊨[M] ↓ᶠ φ) → False) ls Set.univ) → False
    intro hnot
    apply hknown
    exact Sat.check_of_imp (fun q hn hv => hn (body_witness hsub hlive hvisible ha q hv)) hnot

end ModalDistribution.LowerBound.HiddenObservation
