import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedFiniteTest

/-! # Completion steps shared by the seed-protected rule sets

Every seed-protected rule set judges each labelled world by a local rule
predicate `Step`. The constructions here use only that every proposal is
permitted. Ordinary completion only adds null seals. Hiding completion first
restricts the old history to the prescribed visible hereditary subset. When a
live participant exists, it then freely proposes each listed value and adds
null seals. Both constructions preserve the exact sequential profile after the
hidden old history is retained. Finite saturation then adds every enabled
listed action at every live participant, and the terminal model observes the
saturated history twice.
-/

namespace ModalDistribution.LowerBound.SeedClass.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open ExposureSeedExtension ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type}

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

/-- Every labelled world of the history satisfies the local rule predicate. -/
def Obeys (Step : W P V → Prop) (K : H P V) : Prop :=
  ∀ w ∈ K.val, ∀ A, w.event = .some A → Step w

def addInputs (H₀ : H P V) (p : P) : List V → H P V
  | [] => H₀
  | v :: vs => append (addInputs H₀ p vs) p (.some ⟨.propose,[v]⟩)

theorem addInputs_subset (H₀ : H P V) (p : P) (values : List V) :
    H₀.val ⊆ (addInputs H₀ p values).val := by
  induction values with
  | nil => exact fun _ h => h
  | cons v vs ih => exact fun w hw => append_subset _ _ _ w (ih w hw)

theorem addInputs_new (H₀ : H P V) (p : P) (values : List V) {w : W P V}
    (member : w ∈ (addInputs H₀ p values).val) (fresh : w ∉ H₀.val) :
    w.place = p ∧ ∃ v ∈ values, w.event = .some ⟨.propose,[v]⟩ := by
  induction values with
  | nil => exact (fresh member).elim
  | cons v vs ih =>
    rcases mem_append.mp member with rfl | prior
    · exact ⟨rfl,v,List.mem_cons_self ..,rfl⟩
    · obtain ⟨author,u,hu,label⟩ := ih prior
      exact ⟨author,u,List.mem_cons_of_mem _ hu,label⟩

theorem addInputs_proposed (H₀ : H P V) (p : P) (values : List V)
    {v : V} (member : v ∈ values) : PaddedEcho.Proposed (addInputs H₀ p values).val v := by
  induction values with
  | nil => cases member
  | cons u us ih =>
    rcases List.mem_cons.mp member with rfl | prior
    · exact ⟨_,append_mem ..,rfl⟩
    · obtain ⟨s,hs,label⟩ := ih prior
      exact ⟨s,append_subset _ _ _ s hs,label⟩

theorem addInputs_obeys {Step : W P V → Prop}
    (proposal : ∀ w : W P V, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → Step w)
    {H₀ : H P V} (rules : Obeys Step H₀) (p : P) (values : List V) :
    Obeys Step (addInputs H₀ p values) := by
  intro w hw A label
  by_cases old : w ∈ H₀.val
  · exact rules w old A label
  · obtain ⟨_,v,_,prop⟩ := addInputs_new H₀ p values hw old
    exact proposal w v prop

theorem sealed_obeys {Step : W P V → Prop} {F H₀ : H P V} (rules : Obeys Step H₀)
    (p : P) (participants : List P) (member : p ∈ participants) :
    Obeys Step (sealed F.val.toList H₀ p participants) := by
  intro w hw A label
  by_cases old : w ∈ H₀.val
  · exact rules w old A label
  · have null := (sealed_new _ _ _ _ member hw old).2
    cases null.symm.trans label

theorem union_right_sub_sequential {Old K : H P V} (sub : K.val ⊆ Old.val) (p : P) :
    isSequential p (unionHist Old K).val ↔ isSequential p Old.val := by
  constructor
  · exact fun seq => isSequential_of_events_in
      (fun _ hw _ => mem_unionHist.mpr (Or.inl hw)) seq
  · intro seq
    apply isSequential_of_events_in (H' := Old.val) _ seq
    intro w hw _
    exact (mem_unionHist.mp hw).elim id (sub w)

theorem union_nullPad_sequential {Old K : H P V} {r : P}
    (visible : ∀ w ∈ Old.val, w.place = r → w ∈ K.val) (n : Nat) (p : P) :
    isSequential p (unionHist Old (nullPad K r n)).val ↔
      isSequential p (unionHist Old K).val := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact (HiddenObservation.union_append_sequential_iff
      (fun w hw hp => nullPad_subset K r n w (visible w hw hp))).trans ih

theorem union_sealed_sequential {F Old K : H P V} {r : P} {rs : List P}
    (hr : r ∈ rs) (visible : ∀ w ∈ Old.val, w.place ∈ rs → w ∈ K.val) (p : P) :
    isSequential p (unionHist Old (sealed F.val.toList K r rs)).val ↔
      isSequential p (unionHist Old K).val :=
  (HiddenObservation.union_layer_sequential_iff
    (fun w hw hp => nullPad_subset K r _ w (visible w hw hp))).trans
    (union_nullPad_sequential (fun w hw hp => visible w hw (hp ▸ hr)) _ p)

theorem union_addInputs_sequential {Old K : H P V} {r : P}
    (visible : ∀ w ∈ Old.val, w.place = r → w ∈ K.val)
    (values : List V) (p : P) :
    isSequential p (unionHist Old (addInputs K r values)).val ↔
      isSequential p (unionHist Old K).val := by
  induction values with
  | nil => exact Iff.rfl
  | cons v vs ih =>
    exact (HiddenObservation.union_append_sequential_iff
      (fun w hw hp => addInputs_subset K r vs w (visible w hw hp))).trans ih

/-- A completion state: it obeys the rules, keeps exactly the visible part of
the old history, adds only live non-proposal worlds after `Start`, keeps the
old sequential profile, has deep seals at every live participant, and adds no
early seed delivery. -/
structure Good (Step : W P V → Prop) (F Old Start : H P V)
    (Live : Set P) (values : List V) (K : H P V) : Prop where
  rules : Obeys Step K
  subset : Start.val ⊆ K.val
  oldVisible : ∀ w ∈ K.val, w ∈ Old.val → w ∈ Start.val
  newOnly : ∀ w ∈ K.val, w ∉ Start.val → w.place ∈ Live ∧
    ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩
  sequential : ∀ p, isSequential p (unionHist Old K).val ↔ isSequential p Old.val
  seals : DeepSeals F.val.toList K Live
  inputs : ∀ w ∈ K.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → v ∈ values
  early : ∀ w ∈ K.val, w ∈ F.val → ∀ a v : V,
    w.event = .some ⟨.deliverSlow,[a,v]⟩ → w ∈ Old.val

def Present (K : H P V) (p : P) (A : (signature V).EventType) : Prop :=
  ∃ w ∈ K.val, w.place = p ∧ w.event = .some A

theorem deep_action
    {F K : H P V} {Live : Set P}
    (seals : DeepSeals F.val.toList K Live) {p : P} (live : p ∈ Live)
    (event : MaybeEvent (signature V).EventType) :
    seedDepth F.val.toList < worldDepth (p,event,K.val) := by
  obtain ⟨s,hs,_,deep⟩ := seals p live
  have upper := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hs)
  have bound : ∀ xs : List (W P V),
      (∀ x ∈ xs, worldDepth x < worldDepth s) → seedDepth xs < worldDepth s := by
    intro xs
    induction xs with
    | nil => exact fun _ => worldDepth_pos s
    | cons x xs ih =>
      intro all
      simp only [seedDepth]
      have head := all x (List.mem_cons_self ..)
      have tail := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
      omega
  have low := bound F.val.toList deep
  change seedDepth F.val.toList < PreHistory.height K.val
  exact Nat.lt_trans low upper

theorem grow
    {Step : W P V → Prop} {F Old Start K : H P V} {Live : Set P} {values : List V}
    (good : Good Step F Old Start Live values K)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val)
    {p : P} {A : (signature V).EventType}
    (notProposal : ∀ v : V, A ≠ ⟨.propose,[v]⟩)
    (live : p ∈ Live) (step : Step (p,.some A,K.val)) :
    ∃ K', Good Step F Old Start Live values K' ∧ K.val ⊆ K'.val ∧ Present K' p A := by
  let K' := append K p (.some A)
  have sub : K.val ⊆ K'.val := fun w hw => append_subset K p _ w hw
  have noProposal : ∀ v : V, (MaybeEvent.some A) ≠ .some ⟨.propose,[v]⟩ :=
    fun v same => notProposal v (MaybeEvent.some.inj same)
  have oldAuthor : ∀ w ∈ Old.val, w.place = p → w ∈ K.val := by
    intro w hw author
    exact good.subset w (visible w hw (author ▸ live))
  have outside : (p,.some A,K.val) ∉ F.val := by
    intro mem
    have bound := le_seedDepth (mem_toList.mpr mem)
    have deep := deep_action good.seals live (.some A)
    omega
  refine ⟨K',?_,sub,_,append_mem ..,rfl,rfl⟩
  refine ⟨?_,fun w hw => sub w (good.subset w hw),?_,?_,?_,?_,?_,?_⟩
  · intro w hw B label
    rcases mem_append.mp hw with rfl | old
    · exact step
    · exact good.rules w old B label
  · intro w hw old
    rcases mem_append.mp hw with rfl | prior
    · exact visible _ old live
    · exact good.oldVisible w prior old
  · intro w hw fresh
    rcases mem_append.mp hw with rfl | prior
    · exact ⟨live,noProposal⟩
    · exact good.newOnly w prior fresh
  · intro q
    exact (HiddenObservation.union_append_sequential_iff oldAuthor).trans (good.sequential q)
  · intro q liveQ
    obtain ⟨s,hs,author,deep⟩ := good.seals q liveQ
    exact ⟨s,sub s hs,author,deep⟩
  · intro w hw v label
    rcases mem_append.mp hw with rfl | prior
    · exact (noProposal v label).elim
    · exact good.inputs w prior v label
  · intro w hw seed a v label
    rcases mem_append.mp hw with rfl | prior
    · exact (outside seed).elim
    · exact good.early w prior seed a v label

/-- Finite saturation: every listed non-proposal action enabled at a live
participant of the final history is present there. -/
theorem saturated
    (Step : W P V → Prop) (F Old Start : H P V) (Live : Set P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (actions : List (signature V).EventType)
    (notProposal : ∀ A ∈ actions, ∀ v : V, A ≠ ⟨.propose,[v]⟩)
    (initial : Good Step F Old Start Live values Start)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) :
    ∃ K, Good Step F Old Start Live values K ∧
      ∀ p ∈ Live, ∀ A ∈ actions, Step (p,.some A,K.val) → Present K p A := by
  classical
  let pairs := participants.flatMap fun p => actions.map fun A => (p,A)
  obtain ⟨K,good,sat⟩ := FiniteSaturation.exists_saturated pairs
    (Good Step F Old Start Live values)
    (fun K x => Present K x.1 x.2)
    (fun K x => x.2 ∈ actions ∧ x.1 ∈ Live ∧ Step (x.1,.some x.2,K.val))
    ⟨Start,initial⟩ (by
      intro K hg x _ ⟨listed,live,step⟩ _
      obtain ⟨K',hk,sub,present⟩ := grow hg visible (notProposal x.2 listed) live step
      refine ⟨K',hk,?_,present⟩
      rintro y ⟨w,hw,author,label⟩
      exact ⟨w,sub w hw,author,label⟩)
  refine ⟨K,good,?_⟩
  intro p live A member permitted
  exact sat (p,A) (List.mem_flatMap.mpr ⟨p,allP p,
    List.mem_map.mpr ⟨A,member,rfl⟩⟩) ⟨member,live,permitted⟩


theorem ordinary_initial
    (Step : W P V → Prop) (F Old : H P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V)
    (inputsOld : ∀ w ∈ Old.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → v ∈ values)
    (rules : Obeys Step Old) (Live : Set P) :
    ∃ Start : H P V,
      Good Step F Old Start Live values Start ∧
      (∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live ∧ w.event = †) ∧
      Old.val ⊆ Start.val := by
  classical
  by_cases inhabited : ∃ p, p ∈ Live
  · obtain ⟨r,hr⟩ := inhabited
    let rs := participants.filter (fun p => decide (p ∈ Live))
    have listed (p : P) : p ∈ rs ↔ p ∈ Live := by simp [rs,allP]
    have rmem := (listed r).mpr hr
    let Start := sealed F.val.toList Old r rs
    have sub : Old.val ⊆ Start.val := sealed_subset F.val.toList Old r rs
    have new : ∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live ∧ w.event = † := by
      intro w hw old
      obtain ⟨author,null⟩ := sealed_new _ _ _ _ rmem hw old
      exact ⟨(listed w.place).mp author,null⟩
    have good : Good Step F Old Start Live values Start := by
      refine ⟨sealed_obeys rules r rs rmem,fun _ h => h,fun _ h _ => h,
        fun _ h fresh => (fresh h).elim,?_,?_,?_,?_⟩
      · intro p
        exact (union_sealed_sequential rmem (fun _ h _ => h) p).trans
          (union_right_sub_sequential (fun _ h => h) p)
      · intro p hp
        exact sealed_has_deep_seals F.val.toList Old r rs p ((listed p).mpr hp)
      · intro w hw v label
        by_cases old : w ∈ Old.val
        · exact inputsOld w old v label
        · cases (new w hw old).2.symm.trans label
      · intro w hw _ a v label
        by_cases old : w ∈ Old.val
        · exact old
        · cases (new w hw old).2.symm.trans label
    exact ⟨Start,good,fun w hw _ => sub w hw,new,sub⟩
  · refine ⟨Old,?_,fun _ hw _ => hw,fun _ hw fresh => (fresh hw).elim,fun _ h => h⟩
    refine ⟨rules,fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,
      union_right_sub_sequential (fun _ h => h),?_,inputsOld,fun _ h _ _ _ _ => h⟩
    intro p hp
    exact (inhabited ⟨p,hp⟩).elim

theorem hidden_initial
    (Step : W P V → Prop)
    (proposal : ∀ w : W P V, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → Step w)
    (F Old : H P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V)
    (inputsOld : ∀ w ∈ Old.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → v ∈ values)
    (rules : Obeys Step Old)
    (Live : Set P) (Vis : Set (W P V))
    (down : ∀ w ∈ Old.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Vis) :
    ∃ Start : H P V,
      Good Step F Old Start Live values Start ∧
      (∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live ∧
        (w.event = † ∨ ∃ v ∈ values, w.event = .some ⟨.propose,[v]⟩)) ∧
      (∀ w ∈ Start.val, w ∈ Old.val → w ∈ Vis) ∧
      ((∃ p, p ∈ Live) → ∀ v ∈ values, PaddedEcho.Proposed Start.val v) := by
  classical
  let K := filterHist Old (fun w => w ∈ Vis) down
  have ksub : K.val ⊆ Old.val := fun _ hw => (mem_filterHist.mp hw).1
  have kvis : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ K.val :=
    fun w hw hp => mem_filterHist.mpr ⟨hw,visible w hw hp⟩
  have krules : Obeys Step K := fun w hw A label => rules w (ksub w hw) A label
  by_cases inhabited : ∃ p, p ∈ Live
  · obtain ⟨r,hr⟩ := inhabited
    let rs := participants.filter (fun p => decide (p ∈ Live))
    have listed (p : P) : p ∈ rs ↔ p ∈ Live := by simp [rs,allP]
    have rmem := (listed r).mpr hr
    let Inputs := addInputs K r values
    let Start := sealed F.val.toList Inputs r rs
    have inputSub : K.val ⊆ Inputs.val := addInputs_subset K r values
    have sub : Inputs.val ⊆ Start.val := sealed_subset F.val.toList Inputs r rs
    have oldAuthor : ∀ w ∈ Old.val, w.place = r → w ∈ K.val :=
      fun w hw hp => kvis w hw (hp ▸ hr)
    have new : ∀ w ∈ Start.val, w ∉ K.val → w.place ∈ Live ∧
        (w.event = † ∨ ∃ v ∈ values, w.event = .some ⟨.propose,[v]⟩) := by
      intro w hw fresh
      by_cases inInputs : w ∈ Inputs.val
      · obtain ⟨author,prop⟩ := addInputs_new K r values inInputs fresh
        exact ⟨author ▸ hr,Or.inr prop⟩
      · obtain ⟨author,null⟩ := sealed_new _ _ _ _ rmem hw inInputs
        exact ⟨(listed w.place).mp author,Or.inl null⟩
    have good : Good Step F Old Start Live values Start := by
      refine ⟨sealed_obeys (addInputs_obeys proposal krules r values) r rs rmem,
        fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,?_,?_,?_,?_⟩
      · intro p
        exact (union_sealed_sequential rmem
          (fun w hw hp => inputSub w (kvis w hw ((listed w.place).mp hp))) p).trans
          ((union_addInputs_sequential oldAuthor values p).trans (union_right_sub_sequential ksub p))
      · intro p hp
        exact sealed_has_deep_seals F.val.toList Inputs r rs p ((listed p).mpr hp)
      · intro w hw v label
        by_cases old : w ∈ K.val
        · exact inputsOld w (ksub w old) v label
        · rcases (new w hw old).2 with null | ⟨u,member,prop⟩
          · cases null.symm.trans label
          · have same : u = v := by
              have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (prop.symm.trans label))
              simp at hs
              exact hs
            exact same ▸ member
      · intro w hw _ a v label
        by_cases old : w ∈ K.val
        · exact ksub w old
        · rcases (new w hw old).2 with null | ⟨u,_,prop⟩
          · cases null.symm.trans label
          · cases prop.symm.trans label
    refine ⟨Start,good,fun w hw hp => sub w (inputSub w (kvis w hw hp)),
      fun w hw fresh => new w hw (fun wk => fresh (ksub w wk)),?_,?_⟩
    · intro w hw old
      by_cases inK : w ∈ K.val
      · exact (mem_filterHist.mp inK).2
      · exact visible w old (new w hw inK).1
    · intro _ v member
      obtain ⟨s,hs,label⟩ := addInputs_proposed K r values member
      exact ⟨s,sub s hs,label⟩
  · refine ⟨K,?_,kvis,fun w hw fresh => (fresh (ksub w hw)).elim,
      fun _ hw _ => (mem_filterHist.mp hw).2,fun nonempty => (inhabited nonempty).elim⟩
    refine ⟨krules,fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,
      union_right_sub_sequential ksub,?_,fun w hw => inputsOld w (ksub w hw),
      fun w hw _ _ _ _ => ksub w hw⟩
    intro p hp
    exact (inhabited ⟨p,hp⟩).elim

variable [Nonempty P]

theorem safe_change_learner_total
    {F K : H P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (total : ∀ p h a b, κ p h a b) {a b v : V}
    (safe : Safe F K T κ B a v) : Safe F K T κ B b v := by
  intro d hd c u label
  dsimp only
  intro valid _
  apply safe d hd c u label valid
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist K (coneHist F d hd))) p
    (unionHist K (coneHist F d hd)).val a c
  rw [PaddedEcho.run_corr]
  exact total ..

/-- Under the network theory, a live participant observes every event of a
live author. -/
theorem observes_of_thyLive {M : Model (signature V) P}
    (thy : M ⊨ᵀ ThyLive (symbols 0).liveSymb) (p : P)
    (live : IsLive (symbols 0).toBase M p M.history.val)
    {w : W P V} (hw : w ∈ M.history.val) {A : (signature V).EventType}
    (label : w.event = .some A) (liveW : IsLive (symbols 0).toBase M w.place w.time) :
    ∃ e ∈ M.history.val, e.place = p ∧ ObservedAt M e (.ofEvent A) := by
  have knowledge := thyLive_knowledgeDiamond thy [] (.ofEvent A) (.event A)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have known : ⟪finalWorld M p⟫ ⊨[M]
      ⤒ᶠ (♢ᶠ↓[[]] ((symbols 0).toBase.live ∧ᶠ .ofEvent A)) := by
    apply (Sat.atEnd ..).mpr
    exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w liveW (ofEvent_iff.mpr ⟨label,hw⟩)⟩
  obtain ⟨e,he,author,seen⟩ := (Sat.sometime ..).mp (knowledge known live)
  exact ⟨e,he,author,observedAt_iff.mpr seen⟩

/-- The terminal model: the old history together with the saturated history
observed twice by the live participants `ps`. -/
def terminal (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (Live : Set P) (Old K : H P V) (ps : List P) : Model (signature V) P :=
  PaddedEcho.run T κ Live (unionHist Old (ObservationClosure.twice K ps))

/-- The facts about the terminal model that do not depend on the rule set. -/
structure Terminal (Step : W P V → Prop) (F Old Start K : H P V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (Live : Set P) (ps : List P) : Prop where
  rules : Obeys Step (terminal T κ Live Old K ps).history
  valid : Environment B T κ 0 (terminal T κ Live Old K ps)
  marks : ∀ p h, IsLive (symbols 0).toBase (terminal T κ Live Old K ps) p h ↔ p ∈ Live
  thyLive : Theory.Valid (M := terminal T κ Live Old K ps) (ThyLive (symbols 0).liveSymb)
  old : Old.val ⊆ (terminal T κ Live Old K ps).history.val
  saturated : K.val ⊆ (terminal T κ Live Old K ps).history.val
  sequential : ∀ p, isSequential p (terminal T κ Live Old K ps).history.val ↔
    isSequential p Old.val
  liveVisible : ∀ w ∈ (terminal T κ Live Old K ps).history.val, w.place ∈ Live →
    w ∈ (ObservationClosure.twice K ps).val
  liveAtom : ∀ w ∈ (terminal T κ Live Old K ps).history.val, w.place ∈ Live → ∀ A,
    w.event = .some A → w ∈ K.val
  sourceValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist Old K))
  saturatedValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ K)
  saturatedSequential : ∀ p ∈ Live, isSequential p K.val
  control : ∀ w ∈ (terminal T κ Live Old K ps).history.val, w ∉ Old.val →
    w.place ∈ Live ∧ ∀ u, u ≪ w → u ∈ Old.val → u ∈ Start.val
  proposals : ∀ w ∈ (terminal T κ Live Old K ps).history.val, ∀ v : V,
    w.event = .some ⟨.propose,[v]⟩ → w ∈ Old.val ∨ w ∈ Start.val

theorem terminal_facts
    {Step : W P V → Prop} {F Old Start K : H P V}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {Live : Set P} {values : List V} {ps : List P}
    (listed : ∀ p, p ∈ ps ↔ p ∈ Live)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (oldRules : Obeys Step Old)
    (oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ Old))
    (oldSequential : ∀ p ∈ Live, isSequential p Old.val)
    (good : Good Step F Old Start Live values K)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val)
    (startNew : ∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live) :
    Terminal Step F Old Start K T κ B Live ps := by
  let C := ObservationClosure.twice K ps
  let N := terminal T κ Live Old K ps
  have hC : K.val ⊆ C.val := ObservationClosure.subset_twice K ps
  have cN : C.val ⊆ N.history.val := fun _ hw => mem_unionHist.mpr (Or.inr hw)
  have own (w : W P V) (hw : w ∈ Old.val) (live : w.place ∈ ps) : w ∈ K.val :=
    good.subset w (visible w hw ((listed w.place).mp live))
  have same (p : P) : isSequential p N.history.val ↔ isSequential p Old.val :=
    (HiddenObservation.union_twice_sequential_iff own).trans (good.sequential p)
  have liveVisible : ∀ w ∈ N.history.val, w.place ∈ Live → w ∈ C.val := by
    intro w hw live
    rcases mem_unionHist.mp hw with old | newer
    · exact hC w (own w old ((listed w.place).mpr live))
    · exact newer
  have sourceValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist Old K)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable oldValid
      rfl (PaddedEcho.run_corr ..) (fun p => (good.sequential p).mpr)
  have oldInC : ∀ w ∈ C.val, w ∈ Old.val → w ∈ Start.val := by
    intro w hw old
    by_cases prior : w ∈ K.val
    · exact good.oldVisible w prior old
    · have authored := (ObservationClosure.twice_new hw prior).1
      exact visible w old ((listed w.place).mp authored)
  refine ⟨?_,?_,fun p h => PaddedEcho.run_live T κ Live _ (p,†,h),?_,
    fun _ hw => mem_unionHist.mpr (Or.inl hw),fun _ hw => cN _ (hC _ hw),same,liveVisible,?_,
    sourceValid,?_,?_,?_,?_⟩
  · intro w hw A label
    rcases mem_unionHist.mp hw with old | newer
    · exact oldRules w old A label
    · exact good.rules w (ObservationClosure.twice_atom_original newer label) A label
  · exact ExposureProfileEnvironment.environment_of_sequential_mono exposure stable oldValid
      rfl (PaddedEcho.run_corr ..) (fun p => (same p).mpr)
  · exact HiddenObservation.thyLive cN
      (fun w => (PaddedEcho.run_live T κ Live _ w).trans (listed w.place).symm)
      (fun w hw live => liveVisible w hw ((listed w.place).mp live))
      (fun p hp => (same p).mpr (oldSequential p ((listed p).mp hp)))
  · intro w hw live A label
    exact ObservationClosure.twice_atom_original (liveVisible w hw live) label
  · exact ExposureProfileEnvironment.environment_of_sequential_mono exposure stable sourceValid
      rfl (PaddedEcho.run_corr ..) (fun p =>
        isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inr hw)))
  · intro p live
    exact isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inr hw))
      ((good.sequential p).mpr (oldSequential p live))
  · intro w hw fresh
    have wc : w ∈ C.val := (mem_unionHist.mp hw).resolve_left fresh
    refine ⟨?_,fun u hu old => oldInC u (C.time_subset wc u hu) old⟩
    by_cases prior : w ∈ K.val
    · by_cases start : w ∈ Start.val
      · exact startNew w start fresh
      · exact (good.newOnly w prior start).1
    · exact (listed w.place).mp ((ObservationClosure.twice_new wc prior).1)
  · intro w hw v label
    rcases mem_unionHist.mp hw with old | newer
    · exact Or.inl old
    · have prior := ObservationClosure.twice_atom_original newer label
      by_cases start : w ∈ Start.val
      · exact Or.inr start
      · exact ((good.newOnly w prior start).2 v label).elim

/-- With unique proposals in the terminal model, every proposal of the
saturated history carries the value of any one of them. -/
theorem Terminal.only_proposal
    {Step : W P V → Prop} {F Old Start K : H P V}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {Live : Set P} {ps : List P}
    (frame : Terminal Step F Old Start K T κ B Live ps)
    (unique : UniqueOccurrence (terminal T κ Live Old K ps) (symbols 0).toBase.propose)
    {s : W P V} (hs : s ∈ K.val) {v : V} (label : s.event = .some ⟨.propose,[v]⟩) :
    ∀ w ∈ K.val, ∀ t : V, w.event = .some ⟨.propose,[t]⟩ → t = v := by
  obtain ⟨_,_,one⟩ := unique
  have sN := frame.saturated s hs
  have value := one v ⟨s,sN,ofEvent_iff.mpr ⟨label,sN⟩⟩
  intro w hw t lab
  have wN := frame.saturated w hw
  exact (one t ⟨w,wN,ofEvent_iff.mpr ⟨lab,wN⟩⟩).trans value.symm

variable [DecidableEq P] [DecidableEq (W P V)]

/-- An early seed delivery in the terminal model was already old, and the
finite cascade checks make its value safe for every listed learner with a live
quorum whose correlation with the deliverer survives admitted grafts. -/
theorem Terminal.early_safe
    {Step : W P V → Prop} {F Old Start K : H P V}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {Live : Set P} {values : List V} {ps : List P}
    (frame : Terminal Step F Old Start K T κ B Live ps)
    (good : Good Step F Old Start Live values K)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val)
    (oldSequential : ∀ p ∈ Live, isSequential p Old.val)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    {d : W P V} (hd : d ∈ (terminal T κ Live Old K ps).history.val) (early : d ∈ F.val)
    {a b v : V} (lab : d.event = .some ⟨.deliverSlow,[a,v]⟩) (member : b ∈ learners)
    (edge : ∀ J : H P V, Environment B T κ 0 (PaddedEcho.run T κ ∅ J) → ∀ p, κ p J.val a b)
    (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live) :
    d ∈ Old.val ∧ Safe F K T κ B b v := by
  have dOld : d ∈ Old.val := by
    rcases mem_unionHist.mp hd with old | newer
    · exact old
    · exact good.early d (ObservationClosure.twice_atom_original newer lab) early a v lab
  have sourceSub : (unionHist K (coneHist F d early)).val ⊆ (unionHist Old K).val := by
    intro w hw
    rcases mem_unionHist.mp hw with old | cone
    · exact mem_unionHist.mpr (Or.inr old)
    · rcases mem_coneHist.mp cone with rfl | before
      · exact mem_unionHist.mpr (Or.inl dOld)
      · exact mem_unionHist.mpr (Or.inl (Old.time_subset dOld w before))
  have graftValid : Environment B T κ 0
      (PaddedEcho.run T κ ∅ (unionHist K (coneHist F d early))) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable frame.sourceValid
      rfl (PaddedEcho.run_corr ..)
      (fun p => isSequential_of_events_in (fun _ hw _ => sourceSub _ hw))
  have graftSeq (p : P) (live : p ∈ Live) :
      isSequential p (unionHist K (coneHist F d early)).val :=
    isSequential_of_events_in (fun _ hw _ => sourceSub _ hw)
      ((good.sequential p).mpr (oldSequential p live))
  have graftVisible : ∀ w ∈ (coneHist F d early).val, w.place ∈ Live → w ∈ K.val := by
    intro w hw live
    apply good.subset
    apply visible w _ live
    rcases mem_coneHist.mp hw with rfl | before
    · exact dOld
    · exact Old.time_subset dOld w before
  exact ⟨dOld,ExposureSeedFiniteTest.cascade_of_checks T κ B exposure stable F participants allP
    values learners checks K Live good.seals early lab member graftValid graftSeq graftVisible
    (edge _ graftValid) quorum⟩

end ModalDistribution.LowerBound.SeedClass.Completion
