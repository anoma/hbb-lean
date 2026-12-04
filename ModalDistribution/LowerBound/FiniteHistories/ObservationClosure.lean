import ModalDistribution.LowerBound.FuseLowerBound.Histories
import ModalDistribution.Examples.ThyLive

/-!
# Finite observation closure for restricted Knowledge

Two layers of null worlds suffice for the three permitted Knowledge bodies.
Every world in a layer has the entire preceding history as its time. The
construction adds no event atom and preserves every participant's sequentiality.
-/

namespace ModalDistribution.LowerBound.ObservationClosure

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open scoped PreHistory Formula

variable {P : Type} {E : Type}

def tick (H : History P E) (p : P) : World P E := (p, †, H.val)

def layer (H : History P E) (ps : List P) : History P E :=
  ⟨.mk (ps.map (tick H) ++ H.val.toList), by
    apply hered_of_closed
    · intro t ht u hu
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
        exact List.mem_append.mpr (Or.inr (mem_toList.mpr hu))
      · exact List.mem_append.mpr (Or.inr (mem_toList.mpr
          (H.time_subset (mem_toList.mp ht) u hu)))
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
        exact H.hered
      · exact H.time_hered (mem_toList.mp ht)⟩

theorem mem_layer {H : History P E} {ps : List P} {t : World P E} :
    t ∈ (layer H ps).val ↔ (∃ p ∈ ps, t = tick H p) ∨ t ∈ H.val := by
  change t ∈ ps.map (tick H) ++ H.val.toList ↔ _
  simp only [List.mem_append, List.mem_map, mem_toList]
  constructor
  · rintro (⟨p, hp, he⟩ | ht)
    · exact Or.inl ⟨p, hp, he.symm⟩
    · exact Or.inr ht
  · rintro (⟨p, hp, he⟩ | ht)
    · exact Or.inl ⟨p, hp, he.symm⟩
    · exact Or.inr ht

theorem subset_layer (H : History P E) (ps : List P) : H.val ⊆ (layer H ps).val :=
  fun _ ht => mem_layer.mpr (Or.inr ht)

theorem tick_mem {H : History P E} {ps : List P} {p : P} (hp : p ∈ ps) :
    tick H p ∈ (layer H ps).val := mem_layer.mpr (Or.inl ⟨p, hp, rfl⟩)

theorem atom_original {H : History P E} {ps : List P} {t : World P E} {e : E}
    (ht : t ∈ (layer H ps).val) (he : t.event = .some e) : t ∈ H.val := by
  rcases mem_layer.mp ht with ⟨p, _, rfl⟩ | ht
  · cases he
  · exact ht

theorem sequential_layer {H : History P E} {ps : List P} {p : P}
    (hs : isSequential (Event := E) p H.val) :
    isSequential (Event := E) p (layer H ps).val := by
  intro t u ht hu htp hup
  rcases mem_layer.mp ht with ⟨q, _, rfl⟩ | ht
  · rcases mem_layer.mp hu with ⟨r, _, rfl⟩ | hu
    · exact Or.inr (Or.inr (by
        have hqr : q = r := htp.trans hup.symm
        rw [hqr]))
    · exact Or.inr (Or.inl hu)
  · rcases mem_layer.mp hu with ⟨r, _, rfl⟩ | hu
    · exact Or.inl ht
    · exact hs t u ht hu htp hup

theorem sequential_layer_iff {H : History P E} {ps : List P} {p : P} :
    isSequential (Event := E) p (layer H ps).val ↔ isSequential (Event := E) p H.val := by
  constructor
  · intro hs t u ht hu htp hup
    exact hs t u (subset_layer H ps t ht) (subset_layer H ps u hu) htp hup
  · exact sequential_layer

def twice (H : History P E) (ps : List P) : History P E := layer (layer H ps) ps

theorem subset_twice (H : History P E) (ps : List P) : H.val ⊆ (twice H ps).val :=
  fun t ht => subset_layer (layer H ps) ps t (subset_layer H ps t ht)

theorem twice_atom_original {H : History P E} {ps : List P} {t : World P E} {e : E}
    (ht : t ∈ (twice H ps).val) (he : t.event = .some e) : t ∈ H.val :=
  atom_original (atom_original ht he) he

theorem sequential_twice_iff {H : History P E} {ps : List P} {p : P} :
    isSequential (Event := E) p (twice H ps).val ↔ isSequential (Event := E) p H.val :=
  sequential_layer_iff.trans sequential_layer_iff

theorem layer_new {H : History P E} {ps : List P} {t : World P E}
    (ht : t ∈ (layer H ps).val) (hold : t ∉ H.val) :
    t.place ∈ ps ∧ t.event = † := by
  rcases mem_layer.mp ht with ⟨p, hp, rfl⟩ | ht
  · exact ⟨hp, rfl⟩
  · exact (hold ht).elim

theorem twice_new {H : History P E} {ps : List P} {t : World P E}
    (ht : t ∈ (twice H ps).val) (hold : t ∉ H.val) :
    t.place ∈ ps ∧ t.event = † := by
  rcases mem_layer.mp ht with ⟨p, hp, rfl⟩ | ht
  · exact ⟨hp, rfl⟩
  · exact layer_new ht hold

variable {S : Signature} [Nonempty P]
variable {H : History P S.EventType} {ps : List P} {M : Model S P}
variable {liveSymb : S.PredSymb}

/-- An atom satisfied anywhere in the extension already occurs in the original
history. Its satisfaction is still evaluated in the completed model. -/
theorem satisfied_atom_original (hM : M.history.val = (twice H ps).val)
    {t : World P S.EventType} {e : S.EventType}
    (he : ⟪t⟫ ⊨[M] Formula.ofEvent e) : t ∈ H.val := by
  have hev : t.event = .some e := he.1
  have ht : t ∈ M.history.val := by
    rcases t with ⟨p, ev, h⟩
    change ev = .some e at hev
    subst ev
    exact he.2
  rw [hM] at ht
  exact twice_atom_original ht hev

/-- Each final-history live witness of an allowed body can be replaced by a
witness in the first layer, at the same participant. -/
theorem body_witness (hM : M.history.val = (twice H ps).val)
    (hlive : ∀ w : World P S.EventType,
      (⟪w⟫ ⊨[M] Formula.predicate0 liveSymb) ↔ w.place ∈ ps)
    {φ : Formula S} (ha : KnowledgeBody φ) (q : P)
    (h : ⟪finalWorld M q⟫ ⊨[M] ↓ᶠ ((Formula.predicate0 liveSymb) ∧ᶠ φ)) :
    ⟪(q, †, (layer H ps).val)⟫ ⊨[M] ↓ᶠ φ := by
  obtain ⟨t, ht, htp, hs⟩ := (Sat.past M (finalWorld M q) _).mp h
  obtain ⟨hl, hb⟩ := (Sat.and ..).mp hs
  have htp' : t.place = q := htp
  have hq : q ∈ ps := htp' ▸ (hlive t).mp hl
  cases ha with
  | event e =>
    exact (Sat.past ..).mpr ⟨t, subset_layer H ps t
      (satisfied_atom_original hM hb), htp, hb⟩
  | known e =>
    obtain ⟨u, _, hu⟩ := observedAt_iff.mpr hb
    have hk : ⟪tick H q⟫ ⊨[M] ♢ᶠ↓[[]] (Formula.ofEvent e) :=
      observedAt_iff.mp ⟨u, satisfied_atom_original hM hu, hu⟩
    exact (Sat.past ..).mpr ⟨tick H q, tick_mem hq, rfl, hk⟩
  | quorum l e =>
    obtain ⟨Q, hQ, hAll⟩ := quorum_exists_iff.mp hb
    have hk : ⟪tick H q⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent e) := by
      apply quorum_exists_iff.mpr
      refine ⟨Q, hQ, fun r hr => ?_⟩
      obtain ⟨u, _, hup, hu⟩ := hAll r hr
      exact ⟨u, satisfied_atom_original hM hu, hup, hu⟩
    exact (Sat.past ..).mpr ⟨tick H q, tick_mem hq, rfl, hk⟩

/-- Two observation layers satisfy the entire restricted liveness theory.
There is no bound on the list of learners in an outer Knowledge modality. -/
theorem thyLive (hM : M.history.val = (twice H ps).val)
    (hlive : ∀ w : World P S.EventType,
      (⟪w⟫ ⊨[M] Formula.predicate0 liveSymb) ↔ w.place ∈ ps)
    (hseq : ∀ p ∈ ps, isSequential (Event := S.EventType) p H.val) :
    M ⊨ᵀ ThyLive liveSymb := by
  intro ax hax w hw
  rcases hax with rfl | rfl | ⟨ls, φ, ha, rfl⟩ | ⟨ls, φ, ha, rfl⟩
  · apply Sat.and_intro
    · intro hl
      exact (hlive (finalWorld M w.place)).mpr ((hlive w).mp hl)
    · intro hl
      exact (hlive w).mpr ((hlive (finalWorld M w.place)).mp hl)
  · intro hl
    have hs : isSequential (Event := S.EventType) w.place M.history.val := by
      rw [hM]
      exact sequential_twice_iff.mpr (hseq _ ((hlive w).mp hl))
    rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with ht | ht
    · exact History.sequentiality_of_predecessor (H := M.history) ht hs
    · rw [ht]; exact hs
  · intro hknown hl
    have hp : w.place ∈ ps := (hlive w).mp hl
    apply (Sat.sometime ..).mpr
    refine ⟨tick (layer H ps) w.place, ?_, rfl, ?_⟩
    · rw [hM]; exact tick_mem hp
    · change Sat.check M (fun q =>
          ⟪(q, †, (layer H ps).val)⟫ ⊨[M] ↓ᶠ φ) ls Set.univ
      exact Sat.check_of_imp (body_witness hM hlive ha) hknown
  · intro hknown hl
    have hp : w.place ∈ ps := (hlive w).mp hl
    apply (Sat.sometime ..).mpr
    refine ⟨tick (layer H ps) w.place, ?_, rfl, ?_⟩
    · rw [hM]; exact tick_mem hp
    · change (Sat.check M (fun q =>
          (⟪(q, †, (layer H ps).val)⟫ ⊨[M] ↓ᶠ φ) → False) ls Set.univ) → False
      intro hnot
      apply hknown
      exact Sat.check_of_imp (fun q hn hv => hn (body_witness hM hlive ha q hv)) hnot

end ModalDistribution.LowerBound.ObservationClosure
