import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedSyntax

/-! # Realizing finite causal diagrams by global syntax automorphisms

For a finite hereditary list of tuples, a bijection of tuple identities is
realizable by the existing global list and label automorphisms when it
preserves authors, predecessor membership, and equality of the stored
predecessor lists. Literal list order and multiplicity need no further
invariant. Equality of predecessor lists is kept explicitly; membership
alone would not suffice.
-/

namespace ModalDistribution.LowerBound.FiniteSeedDiagram

open HistoryListAutomorphism FiniteSeedSyntax
open scoped PreHistory

variable {P E : Type}

theorem toList_injective : Function.Injective (PreHistory.toList (P := P) (E := E)) := by
  intro h k equal
  cases h
  cases k
  cases equal
  rfl

/-- The function on the finite tuple family may be specified independently
of the global automorphisms. The predecessor-list identity condition is
both necessary for injective syntax transport and sufficient here. -/
theorem realized (nodes : List (World P E))
    (closed : ∀ w ∈ nodes, ∀ t ∈ w.time, t ∈ nodes)
    (g : World P E → World P E)
    (injective : ∀ w ∈ nodes, ∀ t ∈ nodes, g w = g t → w = t)
    (authors : ∀ w ∈ nodes, (g w).place = w.place)
    (pasts : ∀ w ∈ nodes, ∀ u, u ∈ (g w).time ↔ ∃ t ∈ w.time, u = g t)
    (pastIdentity : ∀ w ∈ nodes, ∀ t ∈ nodes, w.time = t.time ↔ (g w).time = (g t).time)
    (e : MaybeEvent E ≃ MaybeEvent E)
    (labels : ∀ w ∈ nodes, (g w).event = e.toFun w.event) :
    ∃ f : ListIso (World P E), ∀ w ∈ nodes, normalize f e w = g w := by
  classical
  obtain ⟨d,agrees,_⟩ := FiniteSeedLabels.extend_fixed nodes g (fun _ => False) injective
    (fun _ _ => ⟨id,id⟩)
  have inverse (w : World P E) (member : w ∈ nodes) : d.invFun (g w) = w := by
    rw [← agrees w member,d.left_inv]
  have restore (xs : List (World P E)) : (xs.map d.invFun).map d.toFun = xs := by
    rw [List.map_map]
    calc
      _ = xs.map id := List.map_congr_left (fun w _ => d.right_inv w)
      _ = xs := List.map_id xs
  let inputs := nodes.map (fun w => w.time.toList)
  let target : List (World P E) → List (World P E) := fun xs =>
    if present : ∃ w ∈ nodes, w.time.toList = xs then
      (g (Classical.choose present)).time.toList.map d.invFun
    else xs
  have targetFor (w : World P E) (member : w ∈ nodes) :
      target w.time.toList = (g w).time.toList.map d.invFun := by
    have present : ∃ t ∈ nodes, t.time.toList = w.time.toList := ⟨w,member,rfl⟩
    dsimp only [target]
    rw [dif_pos present]
    have chosen := Classical.choose_spec present
    have time := (pastIdentity (Classical.choose present) chosen.1 w member).mp
      (toList_injective chosen.2)
    rw [time]
  have targetInjective : ∀ xs ∈ inputs, ∀ ys ∈ inputs, target xs = target ys → xs = ys := by
    intro xs hx ys hy equal
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    rw [targetFor w hw,targetFor t ht] at equal
    have restored := congrArg (List.map d.toFun) equal
    have lists : (g w).time.toList = (g t).time.toList := by
      rwa [restore,restore] at restored
    exact congrArg PreHistory.toList ((pastIdentity w hw t ht).mpr (toList_injective lists))
  have targetMembers : ∀ xs ∈ inputs, ∀ u, u ∈ target xs ↔ u ∈ xs := by
    intro xs hx u
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rw [targetFor w hw,List.mem_map]
    constructor
    · rintro ⟨z,hz,equal⟩
      obtain ⟨t,before,rfl⟩ := (pasts w hw z).mp (mem_toList.mp hz)
      rw [inverse t (closed w hw t before)] at equal
      exact equal ▸ mem_toList.mpr before
    · intro before
      have past : u ∈ w.time := mem_toList.mp before
      exact ⟨g u,mem_toList.mpr ((pasts w hw (g u)).mpr ⟨u,past,rfl⟩),
        inverse u (closed w hw u past)⟩
  obtain ⟨f,lists⟩ := FiniteSeedEncoding.extend_partial inputs target targetInjective targetMembers
  have pastLists (w : World P E) (member : w ∈ nodes) :
      f.equiv.toFun w.time.toList = (g w).time.toList.map d.invFun :=
    (lists w.time.toList (List.mem_map.mpr ⟨w,member,rfl⟩)).trans (targetFor w member)
  have go : ∀ n, ∀ w ∈ nodes, PreHistory.height w.time = n → normalize f e w = g w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw height
      apply Prod.ext
      · exact (authors w hw).symm
      · apply Prod.ext
        · exact (labels w hw).symm
        · change HistoryRelabel.history e.toFun (forward f w.time) = (g w).time
          have mapped : (f.equiv.toFun w.time.toList).map (normalize f e) = (g w).time.toList := by
            rw [pastLists w hw,List.map_map]
            calc
              _ = (g w).time.toList.map id := by
                apply List.map_congr_left
                intro z hz
                obtain ⟨t,before,rfl⟩ := (pasts w hw z).mp (mem_toList.mp hz)
                have member := closed w hw t before
                change normalize f e (d.invFun (g t)) = g t
                rw [inverse t member]
                apply ih (PreHistory.height t.time)
                · rw [← height]
                  exact PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem before)
                · exact member
                · rfl
              _ = (g w).time.toList := List.map_id _
          apply toList_injective
          cases time : w.time with
          | mk xs =>
            change (HistoryRelabel.history e.toFun (forward f (PreHistory.mk xs))).toList = _
            rw [forward,HistoryRelabel.history]
            simp only [PreHistory.toList,time] at mapped
            simp only [PreHistory.toList,List.map_map,Function.comp_def]
            exact mapped
  exact ⟨f,fun w hw => go _ w hw rfl⟩

/-- info: 'ModalDistribution.LowerBound.FiniteSeedDiagram.realized' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realized

end ModalDistribution.LowerBound.FiniteSeedDiagram
