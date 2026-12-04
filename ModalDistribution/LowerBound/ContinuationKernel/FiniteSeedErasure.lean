import ModalDistribution.LowerBound.ContinuationKernel.FiniteSeedSummary

/-! # Injective erasure outside a finite seed history

The event vocabulary may be erased to null without identifying distinct
world tuples. For every noninitial world outside the fixed seed history,
the length of its predecessor list records its finite ambient index. Extra
copies of an existing predecessor change no membership or accessibility
relation. Seed worlds remain literally equal to their original tuples.

Initial worlds outside the seed must have retained labels. This is the one
necessary restriction: an empty predecessor list has no alternative list
with the same members.
-/

namespace ModalDistribution.LowerBound.FiniteSeedErasure

open scoped PreHistory

variable {P E : Type}

def pad (xs : List (World P E)) (n : Nat) : List (World P E) :=
  match xs with
  | [] => []
  | x :: rest => (x :: rest) ++ List.replicate (n - (x :: rest).length) x

theorem mem_pad (xs : List (World P E)) (n : Nat) (u : World P E) :
    u ∈ pad xs n ↔ u ∈ xs := by
  cases xs with
  | nil => simp [pad]
  | cons x xs =>
    simp only [pad, List.mem_append, List.mem_replicate]
    exact ⟨fun h => h.elim id (fun h => h.2 ▸ List.Mem.head _), Or.inl⟩

theorem length_pad {xs : List (World P E)} (nonempty : xs ≠ [])
    {n : Nat} (bound : xs.length ≤ n) : (pad xs n).length = n := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons x xs => simp only [pad, List.length_append, List.length_replicate]; omega

section Construction

variable [DecidableEq (World P E)]

structure Params (P E : Type) [DecidableEq (World P E)] where
  seed : History P E
  ambient : History P E
  seed_sub : seed.val ⊆ ambient.val
  index : World P E → Nat
  index_injective : ∀ u ∈ ambient.val, ∀ v ∈ ambient.val, index u = index v → u = v
  width : Nat
  width_positive : 0 < width
  width_bound : ∀ w ∈ ambient.val, w.time.toList.length < width
  retain : MaybeEvent E → Bool
  initial : ∀ w ∈ ambient.val, w ∉ seed.val → w.time.toList = [] → retain w.event = true

def label (keep : MaybeEvent E → Bool) (e : MaybeEvent E) : MaybeEvent E :=
  if keep e then e else †

def encode (cfg : Params P E) (w : World P E) : World P E :=
  if w ∈ cfg.seed.val.toList then w else
    (w.place, label cfg.retain w.event,
      .mk (pad (w.time.toList.attach.map (fun t => encode cfg t.val))
        (cfg.width * (cfg.index w + 1))))
termination_by PreHistory.height w.time
decreasing_by
  apply PreHistory.height_lt_of_happensBefore
  exact History.happensBefore_of_mem (mem_toList.mp t.property)

theorem encode_seed (cfg : Params P E) {w : World P E} (hw : w ∈ cfg.seed.val) :
    encode cfg w = w := by
  rw [encode, if_pos (mem_toList.mpr hw)]

theorem encode_outside (cfg : Params P E) {w : World P E} (hw : w ∉ cfg.seed.val) :
    encode cfg w = (w.place, label cfg.retain w.event,
      .mk (pad (w.time.toList.map (encode cfg)) (cfg.width * (cfg.index w + 1)))) := by
  rw [encode, if_neg (fun h => hw (mem_toList.mp h))]
  simp

theorem encode_author (cfg : Params P E) (w : World P E) :
    (encode cfg w).place = w.place := by
  by_cases hw : w ∈ cfg.seed.val
  · rw [encode_seed cfg hw]
  · rw [encode_outside cfg hw]
    rfl

theorem encode_initial (cfg : Params P E) {w : World P E}
    (hw : w ∈ cfg.ambient.val) (empty : w.time.toList = []) : encode cfg w = w := by
  by_cases seed : w ∈ cfg.seed.val
  · exact encode_seed cfg seed
  · rw [encode_outside cfg seed, empty]
    have kept := cfg.initial w hw seed empty
    have past : w.time = PreHistory.empty := by
      cases ht : w.time with
      | mk xs =>
        rw [ht] at empty
        change xs = [] at empty
        rw [empty]
        rfl
    rcases w with ⟨p,e,h⟩
    simp only [World.place, World.event, World.time] at past kept ⊢
    simp [label, kept, pad, past, PreHistory.empty]

theorem encode_length (cfg : Params P E) {w : World P E}
    (hw : w ∈ cfg.ambient.val) (outside : w ∉ cfg.seed.val)
    (nonempty : w.time.toList ≠ []) :
    (encode cfg w).time.toList.length = cfg.width * (cfg.index w + 1) := by
  rw [encode_outside cfg outside]
  change (pad (w.time.toList.map (encode cfg)) _).length = _
  apply length_pad
  · intro eq
    apply nonempty
    exact List.map_eq_nil_iff.mp eq
  · rw [List.length_map]
    have small := cfg.width_bound w hw
    have wide : cfg.width ≤ cfg.width * (cfg.index w + 1) :=
      Nat.le_mul_of_pos_right cfg.width (Nat.succ_pos _)
    omega

theorem encode_noninitial_long (cfg : Params P E) {w : World P E}
    (hw : w ∈ cfg.ambient.val) (outside : w ∉ cfg.seed.val)
    (nonempty : w.time.toList ≠ []) :
    cfg.width ≤ (encode cfg w).time.toList.length := by
  rw [encode_length cfg hw outside nonempty]
  exact Nat.le_mul_of_pos_right cfg.width (Nat.succ_pos _)

theorem encode_injective (cfg : Params P E) {u v : World P E}
    (hu : u ∈ cfg.ambient.val) (hv : v ∈ cfg.ambient.val)
    (same : encode cfg u = encode cfg v) : u = v := by
  by_cases us : u ∈ cfg.seed.val
  · rw [encode_seed cfg us] at same
    by_cases vs : v ∈ cfg.seed.val
    · rwa [encode_seed cfg vs] at same
    · by_cases ve : v.time.toList = []
      · rwa [encode_initial cfg hv ve] at same
      · have large := encode_noninitial_long cfg hv vs ve
        have small := cfg.width_bound u hu
        rw [← same] at large
        omega
  · by_cases vs : v ∈ cfg.seed.val
    · rw [encode_seed cfg vs] at same
      by_cases ue : u.time.toList = []
      · rwa [encode_initial cfg hu ue] at same
      · have large := encode_noninitial_long cfg hu us ue
        have small := cfg.width_bound v hv
        rw [same] at large
        omega
    · by_cases ue : u.time.toList = []
      · rw [encode_initial cfg hu ue] at same
        by_cases ve : v.time.toList = []
        · rwa [encode_initial cfg hv ve] at same
        · have large := encode_noninitial_long cfg hv vs ve
          rw [← same, ue] at large
          simp only [List.length_nil] at large
          have := cfg.width_positive
          omega
      · by_cases ve : v.time.toList = []
        · rw [encode_initial cfg hv ve] at same
          have large := encode_noninitial_long cfg hu us ue
          rw [same, ve] at large
          simp only [List.length_nil] at large
          have := cfg.width_positive
          omega
        · have lengths := congrArg (fun w : World P E => w.time.toList.length) same
          change (encode cfg u).time.toList.length = (encode cfg v).time.toList.length at lengths
          rw [encode_length cfg hu us ue, encode_length cfg hv vs ve] at lengths
          have indices := Nat.eq_of_mul_eq_mul_left cfg.width_positive lengths
          exact cfg.index_injective u hu v hv (by omega)

theorem encode_past (cfg : Params P E) {w : World P E} (_hw : w ∈ cfg.ambient.val)
    (z : World P E) : z ∈ (encode cfg w).time ↔ ∃ u ∈ w.time, z = encode cfg u := by
  by_cases seed : w ∈ cfg.seed.val
  · rw [encode_seed cfg seed]
    constructor
    · intro hz
      exact ⟨z,hz,(encode_seed cfg (cfg.seed.time_subset seed z hz)).symm⟩
    · rintro ⟨u,hu,rfl⟩
      rwa [encode_seed cfg (cfg.seed.time_subset seed u hu)]
  · rw [encode_outside cfg seed]
    change z ∈ pad (w.time.toList.map (encode cfg)) _ ↔ _
    rw [mem_pad, List.mem_map]
    exact ⟨fun ⟨u,hu,eq⟩ => ⟨u,mem_toList.mp hu,eq.symm⟩,
      fun ⟨u,hu,eq⟩ => ⟨u,mem_toList.mpr hu,eq.symm⟩⟩

theorem encode_accessible (cfg : Params P E) {u v : World P E}
    (hu : u ∈ cfg.ambient.val) (hv : v ∈ cfg.ambient.val) :
    encode cfg u ≪ encode cfg v ↔ u ≪ v := by
  constructor
  · intro prior
    obtain ⟨s,hs,same⟩ := (encode_past cfg hv _).mp prior
    exact encode_injective cfg hu (cfg.ambient.time_subset hv s hs) same ▸ hs
  · intro prior
    exact (encode_past cfg hv _).mpr ⟨u,prior,rfl⟩

omit [DecidableEq (World P E)] in
private theorem height_positive (h : PreHistory P E) : 0 < PreHistory.height h := by
  cases h
  exact Nat.succ_pos _

theorem encode_height (cfg : Params P E) {w : World P E}
    (hw : w ∈ cfg.ambient.val) :
    PreHistory.height (encode cfg w).time = PreHistory.height w.time := by
  have go : ∀ n, ∀ w ∈ cfg.ambient.val, PreHistory.height w.time = n →
      PreHistory.height (encode cfg w).time = PreHistory.height w.time := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw hn
      have prior {u : World P E} (hu : u ∈ w.time) :
          PreHistory.height (encode cfg u).time = PreHistory.height u.time := by
        apply ih (PreHistory.height u.time) _ u (cfg.ambient.time_subset hw u hu) rfl
        rw [← hn]
        exact PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hu)
      apply Nat.le_antisymm
      · cases imagePast : (encode cfg w).time with
        | mk xs =>
          have bound := PreHistory.height_mk_le (l := xs)
            (n := PreHistory.height w.time - 1) (by
              intro z hz
              have hz' : z ∈ (encode cfg w).time := by rw [imagePast]; exact hz
              obtain ⟨u,hu,rfl⟩ := (encode_past cfg hw z).mp hz'
              change PreHistory.height (encode cfg u).time ≤ _
              rw [prior hu]
              have smaller := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hu)
              change PreHistory.height u.time < PreHistory.height w.time at smaller
              omega)
          have positive := height_positive w.time
          omega
      · cases originalPast : w.time with
        | mk xs =>
          have bound := PreHistory.height_mk_le (l := xs)
            (n := PreHistory.height (encode cfg w).time - 1) (by
              intro u hu
              have hu' : u ∈ w.time := by rw [originalPast]; exact hu
              have imageMem := (encode_past cfg hw (encode cfg u)).mpr ⟨u,hu',rfl⟩
              have smaller := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem imageMem)
              change PreHistory.height (encode cfg u).time < _ at smaller
              rw [prior hu'] at smaller
              change PreHistory.height u.time ≤ _
              omega)
          have positive := height_positive (encode cfg w).time
          omega
  exact go _ w hw rfl

def rawImage (cfg : Params P E) (h : PreHistory P E) : PreHistory P E :=
  .mk (h.toList.map (encode cfg))

theorem rawImage_mem (cfg : Params P E) (h : PreHistory P E) (z : World P E) :
    z ∈ rawImage cfg h ↔ ∃ u ∈ h, z = encode cfg u := by
  change z ∈ h.toList.map (encode cfg) ↔ _
  rw [List.mem_map]
  exact ⟨fun ⟨u,hu,eq⟩ => ⟨u,mem_toList.mp hu,eq.symm⟩,
    fun ⟨u,hu,eq⟩ => ⟨u,mem_toList.mpr hu,eq.symm⟩⟩

theorem encode_hereditary (cfg : Params P E) {w : World P E}
    (hw : w ∈ cfg.ambient.val) : isHereditarilyTransitive (encode cfg w).time := by
  have go : ∀ n, ∀ w ∈ cfg.ambient.val, PreHistory.height w.time = n →
      isHereditarilyTransitive (encode cfg w).time := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw hn
      apply (isHereditarilyTransitive_unfold _).mpr
      constructor
      · rintro k ⟨p,e,member⟩ z hz
        obtain ⟨u,hu,eq⟩ := (encode_past cfg hw _).mp member
        have ut := cfg.ambient.time_subset hw u hu
        have kt : k = (encode cfg u).time := congrArg World.time eq
        rw [kt] at hz
        obtain ⟨s,hs,rfl⟩ := (encode_past cfg ut _).mp hz
        apply (encode_past cfg hw _).mpr
        exact ⟨s,accessible_trans (H := cfg.ambient)
          (Or.inl (History.happensBefore_of_mem hw)) hs hu,rfl⟩
      · rintro k ⟨p,e,member⟩
        obtain ⟨u,hu,eq⟩ := (encode_past cfg hw _).mp member
        have kt : k = (encode cfg u).time := congrArg World.time eq
        rw [kt]
        apply ih (PreHistory.height u.time) _ u (cfg.ambient.time_subset hw u hu) rfl
        rw [← hn]
        exact PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hu)
  exact go _ w hw rfl

theorem rawImage_hereditary (cfg : Params P E) (H : History P E)
    (sub : H.val ⊆ cfg.ambient.val) : isHereditarilyTransitive (rawImage cfg H.val) := by
  apply (isHereditarilyTransitive_unfold _).mpr
  constructor
  · rintro k ⟨p,e,member⟩ z hz
    obtain ⟨u,hu,eq⟩ := (rawImage_mem cfg H.val _).mp member
    have kt : k = (encode cfg u).time := congrArg World.time eq
    rw [kt] at hz
    obtain ⟨s,hs,rfl⟩ := (encode_past cfg (sub u hu) _).mp hz
    exact (rawImage_mem cfg H.val _).mpr ⟨s,H.time_subset hu s hs,rfl⟩
  · rintro k ⟨p,e,member⟩
    obtain ⟨u,hu,eq⟩ := (rawImage_mem cfg H.val _).mp member
    have kt : k = (encode cfg u).time := congrArg World.time eq
    rw [kt]
    exact encode_hereditary cfg (sub u hu)

def image (cfg : Params P E) (H : History P E) (sub : H.val ⊆ cfg.ambient.val) :
    History P E := ⟨rawImage cfg H.val,rawImage_hereditary cfg H sub⟩

theorem image_sequential (cfg : Params P E) (H : History P E)
    (sub : H.val ⊆ cfg.ambient.val) (p : P) :
    isSequential p (image cfg H sub).val ↔ isSequential p H.val := by
  constructor
  · intro seq u v hu hv up vp
    have um := (rawImage_mem cfg H.val _).mpr ⟨u,hu,rfl⟩
    have vm := (rawImage_mem cfg H.val _).mpr ⟨v,hv,rfl⟩
    rcases seq (encode cfg u) (encode cfg v) um vm
      ((encode_author cfg u).trans up) ((encode_author cfg v).trans vp) with before | after | same
    · exact Or.inl ((encode_accessible cfg (sub u hu) (sub v hv)).mp before)
    · exact Or.inr (Or.inl ((encode_accessible cfg (sub v hv) (sub u hu)).mp after))
    · exact Or.inr (Or.inr (encode_injective cfg (sub u hu) (sub v hv) same))
  · intro seq z t hz ht zp tp
    obtain ⟨u,hu,rfl⟩ := (rawImage_mem cfg H.val _).mp hz
    obtain ⟨v,hv,rfl⟩ := (rawImage_mem cfg H.val _).mp ht
    rw [encode_author] at zp tp
    rcases seq u v hu hv zp tp with before | after | same
    · exact Or.inl ((encode_accessible cfg (sub u hu) (sub v hv)).mpr before)
    · exact Or.inr (Or.inl ((encode_accessible cfg (sub v hv) (sub u hu)).mpr after))
    · exact Or.inr (Or.inr (congrArg (encode cfg) same))

theorem encode_seed_member (cfg : Params P E) {w : World P E}
    (hw : w ∈ cfg.ambient.val) : encode cfg w ∈ cfg.seed.val ↔ w ∈ cfg.seed.val := by
  constructor
  · intro mem
    have eq : encode cfg w = encode cfg (encode cfg w) := (encode_seed cfg mem).symm
    have original := encode_injective cfg hw (cfg.seed_sub _ mem) eq
    exact original ▸ mem
  · intro mem
    rwa [encode_seed cfg mem]

theorem image_summary (cfg : Params P E) (H : History P E)
    (sub : H.val ⊆ cfg.ambient.val) :
    FiniteSeedSummary.SameSummary cfg.seed H (image cfg H sub) := by
  refine ⟨fun p => (image_sequential cfg H sub p).symm, ?_, ?_⟩
  · intro u uf
    constructor
    · intro hu
      exact (rawImage_mem cfg H.val u).mpr ⟨u,hu,(encode_seed cfg uf).symm⟩
    · intro hu
      obtain ⟨s,hs,eq⟩ := (rawImage_mem cfg H.val u).mp hu
      have same : encode cfg u = encode cfg s := (encode_seed cfg uf).trans eq
      exact encode_injective cfg (cfg.seed_sub u uf) (sub s hs) same ▸ hs
  · intro u uf
    constructor
    · intro barrier z hz zp outside
      obtain ⟨s,hs,rfl⟩ := (rawImage_mem cfg H.val z).mp hz
      rw [encode_author] at zp
      have sf : s ∉ cfg.seed.val := fun mem => outside ((encode_seed_member cfg (sub s hs)).mpr mem)
      have earlier := barrier s hs zp sf
      have mapped := (encode_accessible cfg (cfg.seed_sub u uf) (sub s hs)).mpr earlier
      rwa [encode_seed cfg uf] at mapped
    · intro barrier z hz zp outside
      have zm := (rawImage_mem cfg H.val _).mpr ⟨z,hz,rfl⟩
      have zf : encode cfg z ∉ cfg.seed.val := fun mem => outside ((encode_seed_member cfg (sub z hz)).mp mem)
      have earlier := barrier (encode cfg z) zm ((encode_author cfg z).trans zp) zf
      rw [← encode_seed cfg uf] at earlier
      exact (encode_accessible cfg (cfg.seed_sub u uf) (sub z hz)).mp earlier

theorem encode_label (cfg : Params P E) {w : World P E} (outside : w ∉ cfg.seed.val) :
    (encode cfg w).event = label cfg.retain w.event := by
  rw [encode_outside cfg outside]
  rfl

theorem retained_label_iff (cfg : Params P E) (w : World P E) {A : E}
    (kept : cfg.retain (.some A) = true) :
    (encode cfg w).event = .some A ↔ w.event = .some A := by
  by_cases seed : w ∈ cfg.seed.val
  · rw [encode_seed cfg seed]
  · rw [encode_label cfg seed]
    unfold label
    by_cases keep : cfg.retain w.event = true
    · rw [if_pos keep]
    · rw [if_neg keep]
      constructor
      · intro h; cases h
      · intro h
        exact (keep (h ▸ kept)).elim

theorem image_labels (cfg : Params P E) (H : History P E)
    (sub : H.val ⊆ cfg.ambient.val) {w : World P E}
    (hw : w ∈ (image cfg H sub).val) {A : E} (label : w.event = .some A) :
    w ∈ cfg.seed.val ∨ cfg.retain (.some A) = true := by
  obtain ⟨u,hu,rfl⟩ := (rawImage_mem cfg H.val w).mp hw
  by_cases seed : u ∈ cfg.seed.val
  · exact Or.inl ((encode_seed_member cfg (sub u hu)).mpr seed)
  · right
    rw [encode_label cfg seed] at label
    unfold FiniteSeedErasure.label at label
    split at label
    · rename_i kept
      rwa [label] at kept
    · cases label

def maxPastLength : List (World P E) → Nat
  | [] => 0
  | w :: ws => max w.time.toList.length (maxPastLength ws)

omit [DecidableEq (World P E)] in
theorem length_le_maxPastLength {xs : List (World P E)} {w : World P E}
    (hw : w ∈ xs) : w.time.toList.length ≤ maxPastLength xs := by
  induction xs with
  | nil => cases hw
  | cons x xs ih =>
    rcases List.mem_cons.mp hw with rfl | tail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

private theorem idxOf_injective {xs : List (World P E)} {u v : World P E}
    (hu : u ∈ xs) (hv : v ∈ xs) (same : xs.idxOf u = xs.idxOf v) : u = v := by
  induction xs with
  | nil => cases hu
  | cons x xs ih =>
    by_cases ux : u = x
    · subst u
      by_cases vx : v = x
      · exact vx.symm
      · simp [List.idxOf_cons, cond_eq_ite, beq_iff_eq, Ne.symm vx] at same
    · by_cases vx : v = x
      · subst v
        simp [List.idxOf_cons, cond_eq_ite, beq_iff_eq, Ne.symm ux] at same
      · apply ih ((List.mem_cons.mp hu).resolve_left ux) ((List.mem_cons.mp hv).resolve_left vx)
        simpa [List.idxOf_cons, cond_eq_ite, beq_iff_eq, Ne.symm ux, Ne.symm vx] using same

/-- Executable parameters for any finite ambient history. No enumeration of
the participant or event types is needed; tuple equality is an explicit input. -/
def parameters (F D : History P E) (sub : F.val ⊆ D.val)
    (retain : MaybeEvent E → Bool)
    (initial : ∀ w ∈ D.val, w ∉ F.val → w.time.toList = [] → retain w.event = true) :
    Params P E where
  seed := F
  ambient := D
  seed_sub := sub
  index w := D.val.toList.idxOf w
  index_injective := fun _ hu _ hv eq => idxOf_injective (mem_toList.mpr hu) (mem_toList.mpr hv) eq
  width := maxPastLength D.val.toList + 1
  width_positive := Nat.succ_pos _
  width_bound := fun _ hw => Nat.lt_succ_of_le (length_le_maxPastLength (mem_toList.mpr hw))
  retain := retain
  initial := initial

/-- info: 'ModalDistribution.LowerBound.FiniteSeedErasure.image_summary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms image_summary

/-- info: 'ModalDistribution.LowerBound.FiniteSeedErasure.encode_height' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encode_height

end Construction
end ModalDistribution.LowerBound.FiniteSeedErasure
