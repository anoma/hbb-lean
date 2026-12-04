import ModalDistribution.LowerBound.TopologyOptimum.PairTokenOptimum

/-! # Two-participant token broadcast with the original fast guard

Fast delivery requires exactly the original sequential-echo certificate.
Fast events are not tokens. The slow depth-two witnesses are retained.
-/

namespace ModalDistribution.LowerBound.PairToken.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [TwoParticipants P]

def Compatible (p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  ∀ u, Seen p h u → u = v

def CanEcho (p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  PaddedEcho.Proposed h v ∧ Compatible p h v

def CanSlow (p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  PaddedEcho.Proposed h v ∧ Seen (other p) h v ∧ Compatible p h v

def Rules (ls : List V) (H : H P V) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E →
    (∃ v, w.event = .some ⟨.propose,[v]⟩) ∨
    (∃ v, w.event = .some ⟨.echo,[v]⟩ ∧ CanEcho w.place w.time v) ∨
    (∃ l v, w.event = .some ⟨.deliverSlow,[l,v]⟩ ∧ l ∈ ls ∧ CanSlow w.place w.time v) ∨
    ∃ l v, w.event = .some ⟨.deliverFast,[l,v]⟩ ∧ l ∈ ls ∧ HubFast.CanFast w.time v

omit [Nonempty P] in
theorem echo_rule {ls : List V} {H : H P V} (hr : Rules ls H)
    {w} (hw : w ∈ H.val) {v : V} (he : w.event = .some ⟨.echo,[v]⟩) :
    CanEcho w.place w.time v := by
  rcases hr w hw _ he with ⟨u,hu⟩ | ⟨u,hu,h⟩ | ⟨l,u,hu,_⟩ | ⟨l,u,hu,_⟩
  · cases he.symm.trans hu
  · cases he.symm.trans hu
    exact h
  · cases he.symm.trans hu
  · cases he.symm.trans hu

omit [Nonempty P] in
theorem slow_rule {ls : List V} {H : H P V} (hr : Rules ls H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverSlow,[l,v]⟩) :
    l ∈ ls ∧ CanSlow w.place w.time v := by
  rcases hr w hw _ he with ⟨u,hu⟩ | ⟨u,hu,_⟩ | ⟨k,u,hu,h⟩ | ⟨k,u,hu,_⟩
  · cases he.symm.trans hu
  · cases he.symm.trans hu
  · cases he.symm.trans hu
    exact h
  · cases he.symm.trans hu

omit [Nonempty P] in
theorem fast_rule {ls : List V} {H : H P V} (hr : Rules ls H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverFast,[l,v]⟩) :
    l ∈ ls ∧ HubFast.CanFast w.time v := by
  rcases hr w hw _ he with ⟨u,hu⟩ | ⟨u,hu,_⟩ | ⟨k,u,hu,_⟩ | ⟨k,u,hu,h⟩
  · cases he.symm.trans hu
  · cases he.symm.trans hu
  · cases he.symm.trans hu
  · cases he.symm.trans hu
    exact h

omit [Nonempty P] in
theorem tokens_agree {ls : List V} {H : H P V} (hr : Rules ls H)
    {p : P} (seq : isSequential p H.val) {v u : V}
    (hv : Seen p H.val v) (hu : Seen p H.val u) : v = u := by
  have earlier {s t : W P V} {a b : V} (ht : t ∈ H.val)
      (sv : Token p s a) (tv : Token p t b) (before : s ≪ t) : a = b := by
    rcases tv.2 with ⟨_,first⟩ | echo | ⟨l,slow⟩
    · exact (first s before sv.1).elim
    · exact (echo_rule hr ht echo).2 a ⟨s,before,tv.1.symm ▸ sv⟩
    · exact (slow_rule hr ht slow).2.2.2 a ⟨s,before,tv.1.symm ▸ sv⟩
  obtain ⟨s,hs,sv⟩ := hv
  obtain ⟨t,ht,tu⟩ := hu
  rcases seq s t hs ht sv.1 tu.1 with before | after | same
  · exact earlier ht sv tu before
  · exact (earlier hs tu sv after).symm
  · exact HubFast.token_eq sv (same ▸ tu)

omit [Nonempty P] in
theorem seen_proposal {ls : List V} {H : H P V} (hr : Rules ls H)
    {p : P} {v : V} (seen : Seen p H.val v) : PaddedEcho.Proposed H.val v := by
  obtain ⟨w,hw,_,token⟩ := seen
  rcases token with ⟨label,_⟩ | label | ⟨l,label⟩
  · exact ⟨w,hw,label⟩
  · obtain ⟨s,hs,label⟩ := (echo_rule hr hw label).1
    exact ⟨s,H.time_subset hw s hs,label⟩
  · obtain ⟨s,hs,label⟩ := (slow_rule hr hw label).2.1
    exact ⟨s,H.time_subset hw s hs,label⟩

omit [Nonempty P] in
theorem slow_tokens {ls : List V} {H : H P V} (hr : Rules ls H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverSlow,[l,v]⟩)
    (p : P) : Seen p H.val v := by
  rcases eq_or_other p w.place with same | same
  · exact ⟨w,hw,same.symm,Or.inr (Or.inr ⟨l,he⟩)⟩
  · obtain ⟨t,ht,token⟩ := (slow_rule hr hw he).2.2.1
    exact ⟨t,H.time_subset hw t ht,same ▸ token⟩

omit [Nonempty P] in
theorem fast_token {ls : List V} {H : H P V} (hr : Rules ls H)
    {p : P} (seq : isSequential p H.val)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverFast,[l,v]⟩) :
    Seen p H.val v := by
  have before : isSequential p w.time := isSequential_of_events_in
    (fun t ht _ => H.time_subset hw t ht) seq
  obtain ⟨t,ht,hp,label⟩ := (fast_rule hr hw he).2 p before
  exact ⟨t,H.time_subset hw t ht,hp,Or.inr (Or.inl label)⟩

def Fair (ls : List V) (M : Mdl P V) : Prop :=
  (M ⊨ᵀ ThyLive (base V).liveSymb) ∧
  ((∀ p, IsLive (base V) M p M.history.val) →
    (∀ v, PaddedEcho.Proposed M.history.val v → UniqueOccurrence M (base V).propose →
      ∀ l ∈ ls, ∀ p, OccursAt M p ((base V).deliver l v) ∧
        OccursAt M p ((symbols 0).deliverFast l v)) ∧
    (∀ v, (∀ p, Seen p M.history.val v) →
      ∀ l ∈ ls, ∀ p, OccursAt M p ((base V).deliver l v))) ∧
  (∀ p, IsLive (base V) M p M.history.val → ∀ t ∈ M.history.val, t.place = p →
    ∀ a ∈ ls, ∀ v, (⟪t⟫ ⊨[M] (symbols 0).seqEchoes v) →
      OccursAt M p ((symbols 0).deliverFast a v))

inductive Action (V : Type) where
  | echo (v : V)
  | slow (l v : V)
  | fast (l v : V)

def Action.atom : Action V → Event V
  | .echo v => ⟨.echo,[v]⟩
  | .slow l v => ⟨.deliverSlow,[l,v]⟩
  | .fast l v => ⟨.deliverFast,[l,v]⟩

def Action.value : Action V → V
  | .echo v | .slow _ v | .fast _ v => v

def Qualified (ls : List V) : Action V → Prop
  | .echo _ => True
  | .slow l _ | .fast l _ => l ∈ ls

def Permitted (p : P) (h : PreHistory P (Event V)) : Action V → Prop
  | .echo v => CanEcho p h v
  | .slow _ v => CanSlow p h v
  | .fast _ v => HubFast.CanFast h v

def ActionPresent (H : H P V) (x : P × Action V) : Prop :=
  ∃ w ∈ H.val, w.place = x.1 ∧ w.event = .some x.2.atom

structure Good (ls : List V) (A W : H P V) (Live : Set P) (H : H P V) : Prop where
  rules : Rules ls H
  subset : W.val ⊆ H.val
  old : ∀ t ∈ H.val, t ∈ A.val → t ∈ W.val
  newOnly : ∀ t ∈ H.val, t ∉ A.val → t.place ∈ Live ∧
    ∀ v, t.event ≠ .some ⟨.propose,[v]⟩
  seq : ∀ p, isSequential p (unionHist A H).val ↔ isSequential p A.val

omit [Nonempty P] in
theorem grow {ls : List V} {A W H : H P V} {Live : Set P}
    (good : Good ls A W Live H) (visible : ∀ w ∈ A.val, w.place ∈ Live → w ∈ W.val)
    {x : P × Action V} (live : x.1 ∈ Live) (qualified : Qualified ls x.2)
    (allowed : Permitted x.1 H.val x.2) :
    ∃ K, Good ls A W Live K ∧ H.val ⊆ K.val ∧ ActionPresent K x := by
  let e : MaybeEvent (Event V) := .some x.2.atom
  refine ⟨append H x.1 e,?_,append_subset _ _ _,_,append_mem _ _ _,rfl,rfl⟩
  refine ⟨?_,fun t ht => append_subset _ _ _ t (good.subset t ht),?_,?_,?_⟩
  · intro t ht E hE
    rcases mem_append.mp ht with rfl | ht
    · cases hx : x.2 with
      | echo v => exact Or.inr (Or.inl ⟨v,by simp [e,hx,Action.atom],
          by simpa [Permitted,hx] using allowed⟩)
      | slow l v => exact Or.inr (Or.inr (Or.inl ⟨l,v,by simp [e,hx,Action.atom],
          by simp [Qualified,hx] at qualified; exact qualified,by simpa [Permitted,hx] using allowed⟩))
      | fast l v => exact Or.inr (Or.inr (Or.inr ⟨l,v,by simp [e,hx,Action.atom],
          by simp [Qualified,hx] at qualified; exact qualified,by simpa [Permitted,hx] using allowed⟩))
    · exact good.rules t ht E hE
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · exact visible _ htA live
    · exact good.old t ht htA
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨live,?_⟩
      intro v hv
      cases hx : x.2 <;> simp [e,hx,Action.atom] at hv
    · exact good.newOnly t ht htA
  · intro p
    exact (HiddenObservation.union_append_sequential_iff (fun t ht he =>
      good.subset t (visible t ht (he ▸ live)))).trans (good.seq p)

theorem complete (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (ls : List V) (M : Mdl P V) (rules : Rules ls M.history) (env : Env T κ M)
    (Live : Set P) (Vis : Set (W P V))
    (liveSeq : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (visible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ N, Rules ls N.history ∧ Fair ls N ∧ Env T κ N ∧
      N.learner = M.learner ∧ corrOf (base V) N = corrOf (base V) M ∧
      (∀ p h, IsLive (base V) N p h ↔ p ∈ Live) ∧ M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  classical
  let W₀ := filterHist M.history Vis down
  have oldW : W₀.val ⊆ M.history.val := fun _ ht => (mem_filterHist.mp ht).1
  have visibleW : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ W₀.val :=
    fun t ht hp => mem_filterHist.mpr ⟨ht,visible t ht hp⟩
  let liveList := ps.filter (fun p => decide (p ∈ Live))
  have listLive : ∀ p, p ∈ liveList ↔ p ∈ Live := by
    intro p
    simp only [liveList,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨allP p,h⟩⟩
  obtain ⟨values,valuesCover⟩ := HBB4.Local.Hiding.proposed_list M.history.val.toList
  have proposedValue : ∀ v, PaddedEcho.Proposed M.history.val v → v ∈ values := by
    rintro v ⟨w,hw,hE⟩
    exact valuesCover w (mem_toList.mpr hw) v hE
  have initial : Good ls M.history W₀ Live W₀ := by
    refine ⟨fun t ht => rules t (oldW t ht),fun _ ht => ht,fun _ ht _ => ht,
      fun t ht hn => (hn (oldW t ht)).elim,?_⟩
    intro p
    exact ⟨fun seq => isSequential_of_events_in (fun _ ht _ => mem_unionHist.mpr (Or.inl ht)) seq,
      fun seq => isSequential_of_events_in (fun t ht _ => (mem_unionHist.mp ht).elim id (oldW t)) seq⟩
  let actions : List (P × Action V) := liveList.flatMap fun p =>
    (values.map fun v => (p,Action.echo v)) ++
    ls.flatMap fun l => values.flatMap fun v => [(p,Action.slow l v),(p,Action.fast l v)]
  obtain ⟨H,good,saturated⟩ := FiniteSaturation.exists_saturated actions (Good ls M.history W₀ Live)
    ActionPresent (fun H x => x.1 ∈ Live ∧ Qualified ls x.2 ∧ Permitted x.1 H.val x.2)
    ⟨W₀,initial⟩ (by
      intro H good x _ enabled _
      obtain ⟨K,hK,sub,present⟩ := grow good visibleW enabled.1 enabled.2.1 enabled.2.2
      exact ⟨K,hK,fun y ⟨t,ht,rest⟩ => ⟨t,sub t ht,rest⟩,present⟩)
  have oldProposal {v} (proposed : PaddedEcho.Proposed H.val v) :
      PaddedEcho.Proposed M.history.val v := by
    obtain ⟨w,hw,label⟩ := proposed
    by_cases old : w ∈ M.history.val
    · exact ⟨w,old,label⟩
    · exact ((good.newOnly w hw old).2 v label).elim
  have member (p : P) (live : p ∈ Live) (a : Action V) (qual : Qualified ls a)
      (value : a.value ∈ values) : (p,a) ∈ actions := by
    apply List.mem_flatMap.mpr
    refine ⟨p,(listLive p).mpr live,?_⟩
    cases a with
    | echo v => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v,value,rfl⟩))
    | slow l v => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨l,qual,List.mem_flatMap.mpr ⟨v,value,by simp⟩⟩))
    | fast l v => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨l,qual,List.mem_flatMap.mpr ⟨v,value,by simp⟩⟩))
  have sat (p : P) (live : p ∈ Live) (a : Action V) (qual : Qualified ls a)
      (permit : Permitted p H.val a) : ActionPresent H (p,a) := by
    have prop : PaddedEcho.Proposed H.val a.value := by
      cases a with
      | echo v => exact permit.1
      | slow l v => exact permit.1
      | fast l v =>
        obtain ⟨q,hq⟩ := env.2.2
        have seqH : isSequential q H.val := isSequential_of_events_in
          (fun _ ht _ => mem_unionHist.mpr (Or.inr ht)) ((good.seq q).mpr hq)
        obtain ⟨e,he,hep,label⟩ := permit q seqH
        exact seen_proposal good.rules ⟨e,he,hep,Or.inr (Or.inl label)⟩
    exact saturated (p,a) (member p live a qual (proposedValue _ (oldProposal prop)))
      ⟨live,qual,permit⟩
  let C := ObservationClosure.twice H liveList
  let F := unionHist M.history C
  let N := PaddedEcho.run T κ Live F
  have subHF : H.val ⊆ F.val := fun _ ht =>
    mem_unionHist.mpr (Or.inr (ObservationClosure.subset_twice H liveList _ ht))
  have subCF : C.val ⊆ F.val := fun _ ht => mem_unionHist.mpr (Or.inr ht)
  have liveC : ∀ t ∈ F.val, t.place ∈ Live → t ∈ C.val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with old | obs
    · exact ObservationClosure.subset_twice H liveList t (good.subset t (visibleW t old hp))
    · exact obs
  have seq (p : P) : isSequential p F.val ↔ isSequential p M.history.val :=
    (HiddenObservation.union_twice_sequential_iff (fun t ht hp =>
      good.subset t (visibleW t ht ((listLive _).mp hp)))).trans (good.seq p)
  have occ {p a} (present : ActionPresent H (p,a)) :
      OccursAt N p (Formula.ofEvent a.atom) := by
    obtain ⟨w,hw,hp,label⟩ := present
    exact ⟨w,subHF w hw,hp,ofEvent_iff.mpr ⟨label,subHF w hw⟩⟩
  have oldC {u} (hu : u ∈ C.val) (old : u ∈ M.history.val) : u ∈ W₀.val := by
    by_cases before : u ∈ H.val
    · exact good.old u before old
    · exact visibleW u old ((listLive _).mp (ObservationClosure.twice_new hu before).1)
  refine ⟨N,?_,⟨?_,?_,?_⟩,⟨rfl,PaddedEcho.run_corr ..,?_⟩,
    env.1.symm,(PaddedEcho.run_corr ..).trans env.2.1.symm,
    fun p h => PaddedEcho.run_live T κ Live F (p,†,h),
    fun _ ht => mem_unionHist.mpr (Or.inl ht),?_⟩
  · intro t ht E label
    rcases mem_unionHist.mp ht with old | obs
    · exact rules t old E label
    · exact good.rules t (ObservationClosure.twice_atom_original obs label) E label
  · exact HiddenObservation.thyLive subCF
      (fun w => (PaddedEcho.run_live T κ Live F w).trans (listLive _).symm)
      (fun t ht hp => liveC t ht ((listLive _).mp hp))
      (fun p hp => (seq p).mpr (liveSeq p ((listLive p).mp hp)))
  · intro allLive
    have everyone (p : P) : p ∈ Live :=
      (PaddedEcho.run_live T κ Live F (p,†,F.val)).mp (allLive p)
    have atom {w : W P V} (hw : w ∈ F.val) {E : Event V}
        (label : w.event = .some E) : w ∈ H.val :=
      ObservationClosure.twice_atom_original (liveC w hw (everyone w.place)) label
    have seqH (p : P) : isSequential p H.val := isSequential_of_events_in
      (fun w hw _ => subHF w hw) ((seq p).mpr (liveSeq p (everyone p)))
    constructor
    · intro v proposed unique l hl p
      obtain ⟨s,hs,label⟩ := proposed
      have propH : PaddedEcho.Proposed H.val v := ⟨s,atom hs label,label⟩
      have compatible (q : P) : Compatible q H.val v := by
        intro u seen
        obtain ⟨t,ht,lab⟩ := seen_proposal good.rules seen
        obtain ⟨value,_,only⟩ := unique
        exact (only u ⟨t,subHF t ht,ofEvent_iff.mpr ⟨lab,subHF t ht⟩⟩).trans
          (only v ⟨s,hs,ofEvent_iff.mpr ⟨label,hs⟩⟩).symm
      have echo (q : P) : HubFast.OwnEcho q H.val v :=
        sat q (everyone q) (.echo v) trivial ⟨propH,compatible q⟩
      constructor
      · obtain ⟨t,ht,hp,lab⟩ := echo (other p)
        exact occ (sat p (everyone p) (.slow l v) hl
          ⟨propH,⟨t,ht,hp,Or.inr (Or.inl lab)⟩,compatible p⟩)
      · exact occ (sat p (everyone p) (.fast l v) hl (fun q _ => echo q))
    · intro v seenFull l hl p
      have seen (q : P) : Seen q H.val v := by
        obtain ⟨w,hw,token⟩ := seenFull q
        obtain ⟨E,label⟩ := HubFast.token_atom token
        exact ⟨w,atom hw label,token⟩
      exact occ (sat p (everyone p) (.slow l v) hl
        ⟨seen_proposal good.rules (seen p),seen (other p),
          fun u hu => tokens_agree good.rules (seqH p) hu (seen p)⟩)
  · intro p hp t ht htp a ha v hfast
    have hp' := (PaddedEcho.run_live T κ Live F (finalWorld N p)).mp hp
    have htL : t.place ∈ Live := htp ▸ hp'
    have can : HubFast.CanFast H.val v := by
      intro q hq
      have hqC : isSequential q C.val := ObservationClosure.sequential_twice_iff.mpr hq
      have hqt : isSequential q t.time := isSequential_of_events_in
        (fun s hs _ => C.time_subset (liveC t ht htL) s hs) hqC
      obtain ⟨e,het,hep,hE⟩ :=
        (HubFast.fast_permission_iff (N.time_le_of_mem ht) v).mpr hfast q hqt
      exact ⟨e,ObservationClosure.twice_atom_original
        (C.time_subset (liveC t ht htL) e het) hE,hep,hE⟩
    exact occ (sat p hp' (.fast a v) ha can)
  · obtain ⟨p,hp⟩ := env.2.2
    exact ⟨p,(seq p).mpr hp⟩
  · intro w hw old
    have obs := (mem_unionHist.mp hw).resolve_left old
    have fresh : w.place ∈ Live ∧ ∀ v, w.event ≠ .some ⟨.propose,[v]⟩ := by
      by_cases before : w ∈ H.val
      · exact good.newOnly w before old
      · obtain ⟨hp,label⟩ := ObservationClosure.twice_new obs before
        exact ⟨(listLive _).mp hp,fun v hv => by rw [label] at hv; cases hv⟩
    exact ⟨fresh.1,fresh.2,fun u hu huM =>
      (mem_filterHist.mp (oldC (C.time_subset obs u hu) huM)).2⟩

omit [DecidableEq P] [TwoParticipants P] in
theorem observes {ls : List V} {M : Mdl P V}
    (fair : Fair ls M) {p : P} (live : IsLive (base V) M p M.history.val)
    {w} (hw : w ∈ M.history.val) {E} (label : w.event = .some E)
    (authorLive : IsLive (base V) M w.place w.time) :
    ∃ e ∈ M.history.val, e.place = p ∧ ObservedAt M e (Formula.ofEvent E) := by
  have knowledge := thyLive_knowledgeDiamond fair.1 [] (Formula.ofEvent E) (.event E)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have antecedent : ⟪finalWorld M p⟫ ⊨[M]
      ⤒ᶠ (♢ᶠ↓[[]] ((base V).live ∧ᶠ Formula.ofEvent E)) := by
    apply (Sat.atEnd ..).mpr
    exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w authorLive (ofEvent_iff.mpr ⟨label,hw⟩)⟩
  obtain ⟨e,he,author,observed⟩ := (Sat.sometime ..).mp (knowledge antecedent live)
  exact ⟨e,he,author,observedAt_iff.mpr observed⟩

def protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (ls : List V) : Protocol (signature V) P (base V) where
  executions := fun M => Rules ls M.history
  env := Env T κ
  fair := Fair ls
  fair_sequential := fun M fair p live =>
    thyLive_liveSeq fair.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) live
  fair_observes := fun _ fair _ live _ hw _ label authorLive => observes fair live hw label authorLive
  local_closure := by
    intro M supported w hw E label
    obtain ⟨N,rules,_,_,present⟩ := supported w hw E label
    exact rules w present E label
  propose_free := by
    intro M N rules _ _ w v label member t ht E hE
    rcases (member t).mp ht with old | rfl
    · exact rules t old E hE
    · exact Or.inl ⟨v,label⟩
  fair_completion := by
    intro M rules env Live seq
    obtain ⟨N,hN,fair,envN,hT,hκ,live,sub,fresh⟩ := complete T κ ls M rules env
      Live Set.univ seq (by intros; trivial) (by intros; trivial)
    exact ⟨N,hN,fair,envN,hT,hκ,live,sub,fun w hw old =>
      ⟨(fresh w hw old).1,(fresh w hw old).2.1⟩⟩

theorem hidingCompletion (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (ls : List V) : (protocol T κ ls).HidingCompletion := by
  intro M rules env Live Vis seq down visible
  obtain ⟨N,hN,fair,envN,hT,hκ,live,sub,fresh⟩ := complete T κ ls M rules env
    Live Vis seq down visible
  exact ⟨N,hN,fair,envN,hT,hκ,live,sub,fun w hw old =>
    ⟨(fresh w hw old).1,(fresh w hw old).2.2⟩⟩

omit [DecidableEq P] [TwoParticipants P] in
theorem allLive_of_live_quorum {T : Topology (signature V) P}
    {κ : Correlation (signature V) P}
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ p, p ∈ Q)
    {M : Mdl P V} (env : Env T κ M) {l : V}
    (quorum : ∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, IsLive (base V) M p M.history.val) :
    ∀ p, IsLive (base V) M p M.history.val := by
  obtain ⟨Q,hQ,live⟩ := quorum
  exact fun p => live p (full l Q (env.1 ▸ hQ) p)

theorem correct (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ p, p ∈ Q) (ls : List V) :
    HBB4.Local.CorrectOn (protocol T κ ls) (fun l => l ∈ ls) := by
  refine ⟨?_,?_,?_⟩
  · rintro M rules env a b v u _ ⟨w,hw,hv⟩ ⟨t,ht,hu⟩
    obtain ⟨p,seq⟩ := env.2.2
    exact tokens_agree rules seq
      (slow_tokens rules hw (ofEvent_iff.mp hv).1 p)
      (slow_tokens rules ht (ofEvent_iff.mp hu).1 p)
  · rintro M rules env fair l v inLearners quorum unique ⟨w,hw,_,s,hs,label⟩ p _
    exact ((fair.2.1 (allLive_of_live_quorum full env quorum)).1 v
      ⟨s,M.history.time_subset hw s hs,(ofEvent_iff.mp label).1⟩ unique l inLearners p).1
  · rintro M rules env fair a b v inLearners _ quorum ⟨w,hw,label⟩ p _
    exact (fair.2.1 (allLive_of_live_quorum full env quorum)).2 v
      (slow_tokens rules hw (ofEvent_iff.mp label).1) b inLearners p

theorem fastGuarantees (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ p, p ∈ Q) (ls : List V) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0)
      (protocol T κ ls) (fun l => l ∈ ls) := by
  constructor
  · intro M rules w hw a v hv
    obtain ⟨label,member⟩ := ofEvent_iff.mp hv
    exact (HubFast.fast_permission_iff hw v).mp (fast_rule rules member label).2
  · rintro M rules env a b v u _ _ ⟨w,hw,hv⟩ hu
    obtain ⟨p,seq⟩ := env.2.2
    have token := fast_token rules seq hw (ofEvent_iff.mp hv).1
    rcases occurs_deliver_iff.mp hu with ⟨t,ht,label⟩ | ⟨t,ht,label⟩
    · exact tokens_agree rules seq token (slow_tokens rules ht (ofEvent_iff.mp label).1 p)
    · exact tokens_agree rules seq token (fast_token rules seq ht (ofEvent_iff.mp label).1)
  · rintro M rules env fair a b v hb _ _ quorum ⟨w,hw,label⟩ p _
    have everyone := allLive_of_live_quorum full env quorum
    have sequential (q : P) : isSequential q M.history.val :=
      thyLive_liveSeq fair.1 (t := finalWorld M q) (PreHistory.happensBeforeEq_refl _)
        (everyone q)
    exact (fair.2.1 everyone).2 v
      (fun q => fast_token rules (sequential q) hw (ofEvent_iff.mp label).1) b hb p
  · intro M fair p hp t ht htp a ha v hv
    exact fair.2.2 p hp t ht htp a ha v hv
  · rintro M rules fair everyone unique a ha v ⟨w,hw,label⟩ p
    exact ((fair.2.1 everyone).1 v ⟨w,hw,(ofEvent_iff.mp label).1⟩ unique a ha p).2

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.hidingCompletion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hidingCompletion

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.correct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.fastGuarantees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fastGuarantees

end ModalDistribution.LowerBound.PairToken.Fast
