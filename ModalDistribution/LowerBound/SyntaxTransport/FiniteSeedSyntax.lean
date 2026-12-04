import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedLabels
import ModalDistribution.LowerBound.SyntaxTransport.HonestConeFinite

/-! # A finite syntax list for bounded honest seed families

The bound counts distinct world tuples in each honest cone. A global raw-list
automorphism bounds predecessor-list lengths, and a global event permutation
bounds auxiliary labels. The resulting worlds belong to one explicitly finite
recursive syntax list depending only on participants, values, seed count, and
the advertised causal-depth cap.
-/

namespace ModalDistribution.LowerBound.FiniteSeedSyntax

open scoped PreHistory
open HistoryListAutomorphism
open FiniteSeedEncoding FiniteSeedLabels
open BudgetDepth.Rounds (signature)

variable {A : Type}

noncomputable def unique (xs : List A) : List A := by
  classical
  exact match xs with
  | [] => []
  | a :: rest => if a ∈ unique rest then unique rest else a :: unique rest

theorem mem_unique (a : A) (xs : List A) : a ∈ unique xs ↔ a ∈ xs := by
  classical
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rw [unique]
    split
    · rename_i member
      have old : b ∈ rest := (ih b).mp member
      rw [ih a,List.mem_cons]
      exact ⟨fun h => Or.inr h,fun h => h.elim (fun eq => eq ▸ old) id⟩
    · simp only [List.mem_cons,ih]

theorem unique_nodup (xs : List A) : (unique xs).Nodup := by
  classical
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

variable {P V : Type}

noncomputable def nodes (seeds : List (World P (signature V).EventType)) :
    List (World P (signature V).EventType) :=
  seeds.flatMap fun d => unique (cone d).toList

theorem mem_nodes {seeds : List (World P (signature V).EventType)} {w} :
    w ∈ nodes seeds ↔ ∃ d ∈ seeds, w ∈ cone d := by
  simp only [nodes,List.mem_flatMap,mem_unique,mem_toList]

theorem seed_mem_nodes {seeds : List (World P (signature V).EventType)} {d}
    (hd : d ∈ seeds) : d ∈ nodes seeds :=
  mem_nodes.mpr ⟨d,hd,mem_cone.mpr (Or.inl rfl)⟩

theorem nodes_closed (seeds : List (World P (signature V).EventType))
    (wellformed : ∀ d ∈ seeds, isHereditarilyTransitive d.time)
    {w} (hw : w ∈ nodes seeds) {t} (ht : t ∈ w.time) : t ∈ nodes seeds := by
  obtain ⟨d,hd,member⟩ := mem_nodes.mp hw
  apply mem_nodes.mpr
  refine ⟨d,hd,mem_cone.mpr (Or.inr ?_)⟩
  rcases mem_cone.mp member with rfl | before
  · exact ht
  · exact (wellformed d hd).trans w.time ⟨w.place,w.event,before⟩ t ht

theorem nodes_length (participants : List P) (allP : ∀ p, p ∈ participants)
    (seeds : List (World P (signature V).EventType)) (cap : Nat)
    (honest : ∀ d ∈ seeds, HonestCone d)
    (depth : ∀ d ∈ seeds, worldDepth d ≤ cap) :
    (nodes seeds).length ≤ seeds.length * (participants.length * cap) := by
  induction seeds with
  | nil => simp [nodes]
  | cons d rest ih =>
    have first := HonestConeFinite.distinct_worlds_bound_of_cap participants allP
      (honest d (List.mem_cons_self ..)) (depth d (List.mem_cons_self ..))
      (unique (cone d).toList) (unique_nodup _)
      (fun w hw => mem_toList.mp ((mem_unique w _).mp hw))
    have remaining := ih
      (fun d hd => honest d (List.mem_cons_of_mem _ hd))
      (fun d hd => depth d (List.mem_cons_of_mem _ hd))
    simp only [nodes,List.flatMap_cons,List.length_append,List.length_cons] at ⊢
    change (unique (cone d).toList).length + (nodes rest).length ≤ _
    rw [Nat.add_mul,Nat.one_mul]
    omega

def listsUpTo (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap (fun a => (listsUpTo alphabet n).map (a :: ·))

theorem listsUpTo_complete (alphabet : List A) (bound : Nat) (xs : List A)
    (length : xs.length ≤ bound) (members : ∀ a ∈ xs, a ∈ alphabet) :
    xs ∈ listsUpTo alphabet bound := by
  induction bound generalizing xs with
  | zero =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact List.mem_cons_self
  | succ n ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons a rest =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a,members a (List.mem_cons_self ..),List.mem_map.mpr ⟨rest,?_,rfl⟩⟩
      apply ih rest (by simpa using Nat.le_of_succ_le_succ length)
      exact fun a ha => members a (List.mem_cons_of_mem _ ha)

theorem listsUpTo_members (alphabet : List A) (bound : Nat) {xs : List A}
    (listed : xs ∈ listsUpTo alphabet bound) : ∀ a ∈ xs, a ∈ alphabet := by
  induction bound generalizing xs with
  | zero =>
    have empty : xs = [] := List.mem_singleton.mp listed
    subst xs
    exact fun _ member => nomatch member
  | succ n ih =>
    rcases List.mem_cons.mp listed with rfl | listed
    · exact fun _ member => nomatch member
    · obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp listed
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp rest
      intro b hb
      exact (List.mem_cons.mp hb).elim (fun eq => eq ▸ ha) (ih hy b)

def candidates {E : Type} (participants : List P) (alphabet : List (MaybeEvent E))
    (listBound : Nat) : Nat → List (World P E)
  | 0 => []
  | n + 1 => participants.flatMap fun p => alphabet.flatMap fun e =>
      (listsUpTo (candidates participants alphabet listBound n) listBound).map
        (fun xs => (p,e,PreHistory.mk xs))

theorem candidates_cone_labels {E : Type}
    (participants : List P) (alphabet : List (MaybeEvent E)) (listBound cap : Nat)
    {d : World P E} (listed : d ∈ candidates participants alphabet listBound cap) :
    ∀ w ∈ cone d, w.event ∈ alphabet := by
  induction cap generalizing d with
  | zero => cases listed
  | succ n ih =>
    obtain ⟨p,_,rest⟩ := List.mem_flatMap.mp listed
    obtain ⟨e,he,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp rest
    intro w hw
    rcases mem_cone.mp hw with rfl | before
    · exact he
    · exact ih (listsUpTo_members _ _ hxs w before) w (mem_cone.mpr (Or.inl rfl))

theorem candidates_complete {E : Type}
    (participants : List P) (alphabet : List (MaybeEvent E)) (listBound : Nat)
    (family : List (World P E))
    (closed : ∀ w ∈ family, ∀ t ∈ w.time, t ∈ family)
    (authors : ∀ w ∈ family, w.place ∈ participants)
    (labels : ∀ w ∈ family, w.event ∈ alphabet)
    (lengths : ∀ w ∈ family, w.time.toList.length ≤ listBound)
    (cap : Nat) {w} (hw : w ∈ family) (depth : PreHistory.height w.time ≤ cap) :
    w ∈ candidates participants alphabet listBound cap := by
  induction cap generalizing w with
  | zero =>
    have positive : 1 ≤ PreHistory.height w.time := by
      rcases w with ⟨p,e,h⟩
      cases h
      change 1 ≤ _ + 1
      omega
    omega
  | succ n ih =>
    rcases w with ⟨p,e,h⟩
    cases h with
    | mk xs =>
      apply List.mem_flatMap.mpr
      refine ⟨p,authors _ hw,List.mem_flatMap.mpr ⟨e,labels _ hw,List.mem_map.mpr ⟨xs,?_,rfl⟩⟩⟩
      apply listsUpTo_complete _ _ xs (lengths _ hw)
      intro t ht
      apply ih (closed _ hw t ht)
      have less := PreHistory.height_lt_of_happensBefore
        (h₁ := t.2.2) (h₂ := .mk xs) ⟨t.1,t.2.1,ht⟩
      change PreHistory.height (PreHistory.mk xs) ≤ n + 1 at depth
      change PreHistory.height t.2.2 ≤ n
      omega

def normalize {E : Type} (f : ListIso (World P E)) (e : MaybeEvent E ≃ MaybeEvent E)
    (w : World P E) : World P E := HistoryRelabel.world e.toFun (world f w)

theorem normalize_mem {E : Type} (f : ListIso (World P E)) (e : MaybeEvent E ≃ MaybeEvent E)
    (w t : World P E) :
    t ∈ (normalize f e w).time ↔ ∃ s ∈ w.time, t = normalize f e s := by
  change t ∈ HistoryRelabel.history e.toFun (forward f w.time) ↔ _
  rw [HistoryRelabel.mem_iff]
  constructor
  · rintro ⟨u,hu,eq⟩
    obtain ⟨s,hs,rfl⟩ := (mem_iff f w.time u).mp hu
    exact ⟨s,hs,eq⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨world f s,mem_map f hs,rfl⟩

theorem normalize_height {E : Type} (f : ListIso (World P E)) (e : MaybeEvent E ≃ MaybeEvent E)
    (w : World P E) : PreHistory.height (normalize f e w).time = PreHistory.height w.time := by
  change PreHistory.height (HistoryRelabel.history e.toFun (forward f w.time)) = _
  rw [HistoryRelabel.height,HistoryListAutomorphism.height]

theorem normalize_length {E : Type} (f : ListIso (World P E)) (e : MaybeEvent E ≃ MaybeEvent E)
    (w : World P E) :
    (normalize f e w).time.toList.length = (world f w).time.toList.length := by
  change (HistoryRelabel.history e.toFun (forward f w.time)).toList.length =
    (forward f w.time).toList.length
  generalize forward f w.time = h
  cases h with
  | mk xs => simp [HistoryRelabel.history,PreHistory.toList]

theorem alphabet_mono (values : List V) {m n : Nat} (le : m ≤ n)
    {a : MaybeEvent (signature V).EventType} (ha : a ∈ alphabet values m) :
    a ∈ alphabet values n := by
  rcases List.mem_append.mp ha with fixed | auxiliary
  · exact List.mem_append.mpr (Or.inl fixed)
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp auxiliary
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨k,List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hk) le),rfl⟩))

/-- A finite list of syntax candidates covers every bounded honest seed
family after two global bijections. In the bound, `K` counts at most one
world per participant and depth in each supplied seed cone. -/
theorem finite_candidates (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (seeds : List (World P (signature V).EventType)) (cap : Nat)
    (wellformed : ∀ d ∈ seeds, isHereditarilyTransitive d.time)
    (honest : ∀ d ∈ seeds, HonestCone d)
    (depth : ∀ d ∈ seeds, worldDepth d ≤ cap) :
    let K := seeds.length * (participants.length * cap)
    ∃ f : ListIso (World P (signature V).EventType),
      ∃ e : MaybeEvent (signature V).EventType ≃ MaybeEvent (signature V).EventType,
        (∀ a, Critical a → e.toFun a = a) ∧
        ∀ d ∈ seeds, normalize f e d ∈
          candidates participants (alphabet values K) (2 * K) cap := by
  let K := seeds.length * (participants.length * cap)
  let original := nodes seeds
  have count : original.length ≤ K := nodes_length participants allP seeds cap honest depth
  have closed : ∀ w ∈ original, ∀ t ∈ w.time, t ∈ original :=
    fun _ hw _ ht => nodes_closed seeds wellformed hw ht
  obtain ⟨f,pastBound⟩ := bounded_seed_pasts original closed
  let labels := original.map World.event
  obtain ⟨e,fixed,labelBound⟩ := bounded_seed_labels values allV labels
  have labelCount : labels.length = original.length := by simp [labels]
  let family := original.map (normalize f e)
  have familyClosed : ∀ w ∈ family, ∀ t ∈ w.time, t ∈ family := by
    intro w hw t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    obtain ⟨u,hu,rfl⟩ := (normalize_mem f e s t).mp ht
    exact List.mem_map.mpr ⟨u,closed s hs u hu,rfl⟩
  have authors : ∀ w ∈ family, w.place ∈ participants := by
    intro w hw
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hw
    exact allP s.place
  have labelMembers : ∀ w ∈ family, w.event ∈ alphabet values K := by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    have member := labelBound s.event (List.mem_map.mpr ⟨s,hs,rfl⟩)
    rw [labelCount] at member
    exact alphabet_mono values count member
  have lengths : ∀ w ∈ family, w.time.toList.length ≤ 2 * K := by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    rw [normalize_length]
    exact Nat.le_trans (pastBound s hs) (Nat.mul_le_mul_left 2 count)
  refine ⟨f,e,fixed,?_⟩
  intro d hd
  apply candidates_complete participants (alphabet values K) (2 * K)
    family familyClosed authors labelMembers lengths cap
    (List.mem_map.mpr ⟨d,seed_mem_nodes hd,rfl⟩)
  rw [normalize_height]
  exact depth d hd

/-- info: 'ModalDistribution.LowerBound.FiniteSeedSyntax.finite_candidates' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_candidates

end ModalDistribution.LowerBound.FiniteSeedSyntax
