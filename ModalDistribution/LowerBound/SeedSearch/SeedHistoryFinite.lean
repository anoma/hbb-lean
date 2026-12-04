import ModalDistribution.LowerBound.SeedCompiler.SeedReadyExecutable
import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedSyntax

/-! # Checked finite histories from candidate seed worlds

Candidate syntax is raw. This file computes hereditary transitivity, rejects
malformed candidates, and assembles exactly the union of the accepted seed
cones. It also enumerates all assignments of a fixed finite length.
-/

namespace ModalDistribution.LowerBound.SeedHistoryFinite

open BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append)
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def hereditaryCheck (h : PreHistory P (signature V).EventType) : Bool :=
  h.toList.attach.all fun entry =>
    decide (∀ u ∈ entry.val.time.toList, u ∈ h.toList) && hereditaryCheck entry.val.time
termination_by PreHistory.height h
decreasing_by
  exact PreHistory.height_lt_of_happensBefore
    (History.happensBefore_of_mem (mem_toList.mp entry.property))

theorem hereditaryCheck_spec (h : PreHistory P (signature V).EventType) :
    hereditaryCheck h = true ↔ isHereditarilyTransitive h := by
  rw [hereditaryCheck,List.all_eq_true,isHereditarilyTransitive_unfold]
  constructor
  · intro checked
    constructor
    · rintro k ⟨p,e,member⟩ u hu
      have item := checked ⟨(p,e,k),mem_toList.mpr member⟩ (List.mem_attach _ _)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at item
      exact mem_toList.mp (item.1 u (mem_toList.mpr hu))
    · rintro k ⟨p,e,member⟩
      have item := checked ⟨(p,e,k),mem_toList.mpr member⟩ (List.mem_attach _ _)
      simp only [Bool.and_eq_true] at item
      exact (hereditaryCheck_spec k).mp item.2
  · rintro ⟨trans,desc⟩ entry _
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ?_,?_⟩
    · intro u hu
      exact mem_toList.mpr (trans entry.val.time
        (History.happensBefore_of_mem (mem_toList.mp entry.property))
        u (mem_toList.mp hu))
    · exact (hereditaryCheck_spec entry.val.time).mpr
        (desc entry.val.time (History.happensBefore_of_mem (mem_toList.mp entry.property)))
termination_by PreHistory.height h
decreasing_by
  · exact PreHistory.height_lt_of_happensBefore ⟨p,e,member⟩
  · exact PreHistory.height_lt_of_happensBefore
      (History.happensBefore_of_mem (mem_toList.mp entry.property))

def coneHistory (d : W P V) (past : isHereditarilyTransitive d.time) : H P V :=
  append ⟨d.time,past⟩ d.place d.event

omit [DecidableEq P] [DecidableEq V] in
theorem coneHistory_val (d : W P V) (past : isHereditarilyTransitive d.time) :
    (coneHistory d past).val = cone d := by
  rcases d with ⟨p,e,h⟩
  cases h
  rfl

def checkedCone (d : W P V) : Option (H P V) :=
  if checked : hereditaryCheck d.time = true then
    some (coneHistory d ((hereditaryCheck_spec d.time).mp checked)) else none

theorem checkedCone_spec (d : W P V) (C : H P V) :
    checkedCone d = some C ↔ C.val = cone d ∧ isHereditarilyTransitive d.time := by
  unfold checkedCone
  split
  · rename_i checked
    have wellformed := (hereditaryCheck_spec d.time).mp checked
    constructor
    · intro same
      have eq := Option.some.inj same
      exact ⟨eq ▸ coneHistory_val d wellformed,wellformed⟩
    · rintro ⟨same,_⟩
      congr 1
      apply History.ext
      exact (coneHistory_val d wellformed).trans same.symm
  · rename_i invalid
    constructor
    · intro impossible; cases impossible
    · rintro ⟨_,wellformed⟩
      exact (invalid ((hereditaryCheck_spec d.time).mpr wellformed)).elim

def build : List (W P V) → Option (H P V)
  | [] => some emptyHist
  | d :: ds => match checkedCone d, build ds with
    | some C, some F => some (unionHist C F)
    | _, _ => none

def Covers (seeds : List (W P V)) (F : H P V) : Prop :=
  ∀ w, w ∈ F.val ↔ ∃ d ∈ seeds, w ∈ cone d

theorem build_sound {seeds : List (W P V)} {F : H P V} (built : build seeds = some F) :
    Covers seeds F ∧ ∀ d ∈ seeds, isHereditarilyTransitive d.time := by
  induction seeds generalizing F with
  | nil =>
    have same : emptyHist = F := Option.some.inj built
    subst F
    exact ⟨fun w => ⟨fun hw => (mem_emptyHist w hw).elim,fun ⟨_,hm,_⟩ => nomatch hm⟩,
      fun _ hm => nomatch hm⟩
  | cons d ds ih =>
    cases first : checkedCone d with
    | none => simp only [build,first] at built; cases built
    | some C =>
      cases rest : build ds with
      | none => simp only [build,first,rest] at built; cases built
      | some G =>
        have same : unionHist C G = F := by
          simpa only [build,first,rest,Option.some.injEq] using built
        subst F
        obtain ⟨cover,wellformed⟩ := ih rest
        obtain ⟨cval,dformed⟩ := (checkedCone_spec d C).mp first
        refine ⟨?_,?_⟩
        · intro w
          rw [mem_unionHist,cval,cover]
          constructor
          · rintro (member | ⟨e,he,member⟩)
            · exact ⟨d,List.mem_cons_self ..,member⟩
            · exact ⟨e,List.mem_cons_of_mem _ he,member⟩
          · rintro ⟨e,he,member⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact Or.inl member
            · exact Or.inr ⟨e,he,member⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact dformed
          · exact wellformed e he

theorem build_complete (seeds : List (W P V))
    (wellformed : ∀ d ∈ seeds, isHereditarilyTransitive d.time) :
    ∃ F, build seeds = some F := by
  induction seeds with
  | nil => exact ⟨emptyHist,rfl⟩
  | cons d ds ih =>
    obtain ⟨G,hg⟩ := ih (fun e he => wellformed e (List.mem_cons_of_mem _ he))
    let C := coneHistory d (wellformed d (List.mem_cons_self ..))
    have hc : checkedCone d = some C :=
      (checkedCone_spec d C).mpr ⟨coneHistory_val d _,wellformed d (List.mem_cons_self ..)⟩
    exact ⟨unionHist C G,by simp only [build,hc,hg]⟩

omit [DecidableEq P] [DecidableEq V] in
theorem seed_mem {seeds : List (W P V)} {F : H P V} (cover : Covers seeds F)
    {d : W P V} (member : d ∈ seeds) : d ∈ F.val :=
  (cover d).mpr ⟨d,member,mem_cone.mpr (Or.inl rfl)⟩

def vectors {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (vectors alphabet n).map (a :: ·)

theorem vectors_spec {A : Type} (alphabet : List A) (n : Nat) (xs : List A) :
    xs ∈ vectors alphabet n ↔ xs.length = n ∧ ∀ a ∈ xs, a ∈ alphabet := by
  induction n generalizing xs with
  | zero =>
    simp only [vectors,List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl,fun _ h => nomatch h⟩
    · rintro ⟨length,_⟩; exact List.eq_nil_of_length_eq_zero length
  | succ n ih =>
    constructor
    · intro member
      obtain ⟨a,ha,tail⟩ := List.mem_flatMap.mp member
      obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp tail
      obtain ⟨length,members⟩ := (ih rest).mp hr
      exact ⟨by simp [length],fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq ▸ ha) (members b)⟩
    · rintro ⟨length,members⟩
      cases xs with
      | nil => simp only [List.length_nil] at length; omega
      | cons a rest =>
        apply List.mem_flatMap.mpr
        refine ⟨a,members a (List.mem_cons_self ..),List.mem_map.mpr ⟨rest,?_,rfl⟩⟩
        exact (ih rest).mpr ⟨by simpa only [List.length_cons,Nat.succ.injEq] using length,
          fun b hb => members b (List.mem_cons_of_mem _ hb)⟩

def boundedAssignments (participants : List P) (values : List V) (count cap : Nat) :
    List (List (W P V)) :=
  let K := count * (participants.length * cap)
  vectors (FiniteSeedSyntax.candidates participants (FiniteSeedLabels.alphabet values K) (2*K) cap) count

omit [DecidableEq P] [DecidableEq V] in
theorem boundedAssignments_spec (participants : List P) (values : List V)
    (count cap : Nat) (seeds : List (W P V)) :
    seeds ∈ boundedAssignments participants values count cap ↔
      seeds.length = count ∧ ∀ d ∈ seeds,
        d ∈ FiniteSeedSyntax.candidates participants
          (FiniteSeedLabels.alphabet values (count * (participants.length * cap)))
          (2 * (count * (participants.length * cap))) cap :=
  vectors_spec _ count seeds

omit [DecidableEq P] [DecidableEq V] in
/-- One global pair of protocol-preserving syntax bijections places an entire
bounded honest family in the finite assignment list. -/
theorem normalized_assignments (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (seeds : List (W P V)) (cap : Nat)
    (wellformed : ∀ d ∈ seeds, isHereditarilyTransitive d.time)
    (honest : ∀ d ∈ seeds, HonestCone d)
    (depth : ∀ d ∈ seeds, worldDepth d ≤ cap) :
    ∃ f : HistoryListAutomorphism.ListIso (W P V),
      ∃ e : MaybeEvent (signature V).EventType ≃ MaybeEvent (signature V).EventType,
        (∀ a, FiniteSeedLabels.Critical a → e.toFun a = a) ∧
        seeds.map (FiniteSeedSyntax.normalize f e) ∈
          boundedAssignments participants values seeds.length cap := by
  obtain ⟨f,e,fixed,members⟩ :=
    FiniteSeedSyntax.finite_candidates participants allP values allV seeds cap wellformed honest depth
  refine ⟨f,e,fixed,(boundedAssignments_spec participants values seeds.length cap _).mpr
    ⟨List.length_map ..,?_⟩⟩
  intro w hw
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
  exact members d hd

end ModalDistribution.LowerBound.SeedHistoryFinite
