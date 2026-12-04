import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedSafety
import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileOrder

/-! # Finite reference tests for sealed seed obligations

The reference histories use hereditary subsets of a fixed finite seed history,
an optional free proposal over another such subset, and null seals. Every
reference is admitted by every protocol admitting the exact seed tuples.
The tests are necessary for such a protocol. Their transfer theorems apply to
arbitrary sealed visible histories, without a bound on those histories.
-/

namespace ModalDistribution.LowerBound.ExposureSeedFiniteTest

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedExtension ExposureSeedProjection ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type}

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

section Enumeration

variable [DecidableEq (W P V)]

def ClosedMask (F : H P V) (mask : W P V → Bool) : Prop :=
  ∀ w ∈ F.val.toList, mask w = true → ∀ u ∈ w.time.toList, mask u = true

instance closedMaskDecidable (F : H P V) (mask : W P V → Bool) :
    Decidable (ClosedMask F mask) := by unfold ClosedMask; infer_instance

def cut (F : H P V) (mask : W P V → Bool) (closed : ClosedMask F mask) : H P V :=
  ⟨.mk (F.val.toList.filter mask), hered_of_closed _
    (by
      intro w hw u hu
      obtain ⟨wf,wm⟩ := List.mem_filter.mp hw
      exact List.mem_filter.mpr
        ⟨mem_toList.mpr (F.time_subset (mem_toList.mp wf) u hu),
          closed w wf wm u (mem_toList.mpr hu)⟩)
    (by
      intro w hw
      exact F.time_hered (mem_toList.mp (List.mem_filter.mp hw).1))⟩

omit [DecidableEq (W P V)] in
theorem mem_cut (F : H P V) (mask : W P V → Bool) (closed : ClosedMask F mask)
    (w : W P V) : w ∈ (cut F mask closed).val ↔ w ∈ F.val ∧ mask w = true := by
  change w ∈ F.val.toList.filter mask ↔ _
  simp only [List.mem_filter, mem_toList]

/-- This list has one entry for each Boolean mask on the seed list. An
ill-formed mask contributes the empty history. Repetitions are harmless. -/
def cuts (F : H P V) : List (H P V) :=
  (ExposureProfileEnvironment.profiles F.val.toList).map fun mask =>
    if closed : ClosedMask F mask then cut F mask closed else emptyHist

theorem cuts_length (F : H P V) : (cuts F).length = 2 ^ F.val.toList.length := by
  simp only [cuts, List.length_map, ExposureProfileEnvironment.profiles_length]

theorem cuts_within (F : H P V) {E : H P V} (member : E ∈ cuts F) : E.val ⊆ F.val := by
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp member
  split
  · exact fun w hw => ((mem_cut ..).mp hw).1
  · exact fun w hw => (mem_emptyHist w hw).elim

/-- Every intersection with an arbitrary hereditary history has an exact
membership representative in the finite list. -/
theorem cuts_complete (F K : H P V) :
    ∃ E ∈ cuts F, ∀ w, w ∈ E.val ↔ w ∈ F.val ∧ w ∈ K.val := by
  let wanted : W P V → Bool := fun w => decide (w ∈ K.val.toList)
  obtain ⟨mask,hm,agree⟩ :=
    ExposureProfileEnvironment.profiles_complete_on F.val.toList wanted
  have matching (w : W P V) (wf : w ∈ F.val) : mask w = true ↔ w ∈ K.val := by
    rw [agree w (mem_toList.mpr wf)]
    simp only [wanted, decide_eq_true_eq, mem_toList]
  have closed : ClosedMask F mask := by
    intro w wf wm u uw
    have wF := mem_toList.mp wf
    have uF := F.time_subset wF u (mem_toList.mp uw)
    exact (matching u uF).mpr (K.time_subset ((matching w wF).mp wm) u (mem_toList.mp uw))
  refine ⟨cut F mask closed, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨mask,hm,by simp only [dif_pos closed]⟩
  · intro w
    rw [mem_cut]
    exact and_congr_right fun wf => matching w wf

theorem generated_of_cut {F E : H P V} (member : E ∈ cuts F) : Generated F E :=
  fun w hw _ _ => Or.inl (cuts_within F member w hw)

end Enumeration

section Profiles

/-- A seed tuple of a live sequential author must be part of the visible
history after that author has a seal deeper than every seed tuple. -/
theorem seed_visible_of_sealed {F K D : H P V} {Live : Set P}
    (seals : DeepSeals F.val.toList K Live) (within : D.val ⊆ F.val)
    {p : P} (live : p ∈ Live) (seq : isSequential p (unionHist K D).val)
    {w : W P V} (wd : w ∈ D.val) (author : w.place = p) : w ∈ K.val := by
  obtain ⟨s,sk,sp,deep⟩ := seals p live
  exact K.time_subset sk w
    (before_seal seq sk sp wd author (deep w (mem_toList.mpr (within w wd))))

/-- Replacing an arbitrary visible history by its seed intersection and
resealing preserves every participant that was sequential in each seed graft.
Equality of profiles is unnecessary: the original exposure environment and
correlation are upward under this implication. -/
theorem reseal_graft_mono {F K E D : H P V} {Live : Set P}
    (seals : DeepSeals F.val.toList K Live)
    (intersection : ∀ w, w ∈ E.val ↔ w ∈ F.val ∧ w ∈ K.val)
    (within : D.val ⊆ F.val)
    (r : P) (rs : List P) (listed : ∀ p, p ∈ rs ↔ p ∈ Live) (hr : r ∈ rs)
    (p : P) (seq : isSequential p (unionHist K D).val) :
    isSequential p (unionHist (sealed F.val.toList E r rs) D).val := by
  have esub : E.val ⊆ K.val := fun w hw => ((intersection w).mp hw).2
  by_cases live : p ∈ Live
  · have eSeq : isSequential p E.val :=
      isSequential_of_events_in (fun w hw _ => mem_unionHist.mpr (Or.inl (esub w hw))) seq
    apply isSequential_of_events_in (H' := (sealed F.val.toList E r rs).val) _
      ((sealed_sequential _ _ _ _ p).mpr eSeq)
    intro w hw wp
    rcases mem_unionHist.mp hw with old | graft
    · exact old
    · exact sealed_subset _ _ _ _ w ((intersection w).mpr
        ⟨within w graft,seed_visible_of_sealed seals within live seq graft wp⟩)
  · apply isSequential_of_events_in (H' := (unionHist K D).val) _ seq
    intro w hw wp
    rcases mem_unionHist.mp hw with old | graft
    · by_cases inE : w ∈ E.val
      · exact mem_unionHist.mpr (Or.inl (esub w inE))
      · have wl := (listed w.place).mp (sealed_new _ _ _ _ hr old inE).1
        exact (live (wp ▸ wl)).elim
    · exact mem_unionHist.mpr (Or.inr graft)

/-- An optional replacement proposal is the sole new non-null tuple. -/
def withProposal (E A : H P V) (p : P) (v : V) : H P V :=
  unionHist E (append A p (.some ⟨.propose,[v]⟩))

theorem withProposal_generated {F E A : H P V}
    (eWithin : E.val ⊆ F.val) (aWithin : A.val ⊆ F.val) (p : P) (v : V) :
    Generated F (withProposal E A p v) := by
  intro w hw label eq
  rcases mem_unionHist.mp hw with old | extra
  · exact Or.inl (eWithin w old)
  · rcases mem_append.mp extra with rfl | old
    · exact Or.inr ⟨v,rfl⟩
    · exact Or.inl (aWithin w old)

/-- Compress a non-seed proposal's past to its exact seed intersection. This
preserves every sequential participant of every seed graft, even though the
new proposal is a different literal tuple. -/
theorem proposal_graft_mono {F K E A D : H P V} {s : W P V} {v : V}
    (intersection : ∀ w, w ∈ E.val ↔ w ∈ F.val ∧ w ∈ K.val)
    (past : ∀ w, w ∈ A.val ↔ w ∈ F.val ∧ w ≪ s)
    (sK : s ∈ K.val) (outside : s ∉ F.val) (within : D.val ⊆ F.val)
    (p : P) (seq : isSequential p (unionHist K D).val) :
    isSequential p (unionHist (withProposal E A s.place v) D).val := by
  let t : W P V := (s.place,.some ⟨.propose,[v]⟩,A.val)
  have classify (w : W P V) (hw : w ∈ (unionHist (withProposal E A s.place v) D).val) :
      (w ∈ (unionHist K D).val ∧ w ∈ F.val) ∨ w = t := by
    rcases mem_unionHist.mp hw with old | graft
    · rcases mem_unionHist.mp old with old | extra
      · obtain ⟨wf,wk⟩ := (intersection w).mp old
        exact Or.inl ⟨mem_unionHist.mpr (Or.inl wk),wf⟩
      · rcases mem_append.mp extra with rfl | before
        · exact Or.inr rfl
        · obtain ⟨wf,ws⟩ := (past w).mp before
          exact Or.inl ⟨mem_unionHist.mpr (Or.inl (K.time_subset sK w ws)),wf⟩
    · exact Or.inl ⟨mem_unionHist.mpr (Or.inr graft),within w graft⟩
  have before (w : W P V) (wk : w ∈ (unionHist K D).val) (wf : w ∈ F.val)
      (wp : w.place = p) (sp : s.place = p) : w ≪ t := by
    have sMem : s ∈ (unionHist K D).val := mem_unionHist.mpr (Or.inl sK)
    have ws : w ≪ s := by
      rcases seq w s wk sMem wp sp with prior | later | equal
      · exact prior
      · exact (outside (F.time_subset wf s later)).elim
      · exact (outside (equal ▸ wf)).elim
    exact (past w).mpr ⟨wf,ws⟩
  intro w z hw hz wp zp
  rcases classify w hw with oldW | rfl <;> rcases classify z hz with oldZ | rfl
  · exact seq w z oldW.1 oldZ.1 wp zp
  · exact Or.inl (before w oldW.1 oldW.2 wp zp)
  · exact Or.inr (Or.inl (before z oldZ.1 oldZ.2 zp wp))
  · exact Or.inr (Or.inr rfl)

end Profiles

section Resealing

theorem sealed_generated {F E : H P V} (generated : Generated F E)
    (r : P) (rs : List P) (hr : r ∈ rs) :
    Generated F (sealed F.val.toList E r rs) := by
  intro w hw A label
  by_cases old : w ∈ E.val
  · exact generated w old A label
  · have null := (sealed_new _ _ _ _ hr hw old).2
    cases null.symm.trans label

theorem reseal_after_proposal_graft_mono {F K E A D : H P V} {Live : Set P}
    {s : W P V} {v : V}
    (seals : DeepSeals F.val.toList K Live)
    (intersection : ∀ w, w ∈ E.val ↔ w ∈ F.val ∧ w ∈ K.val)
    (past : ∀ w, w ∈ A.val ↔ w ∈ F.val ∧ w ≪ s)
    (sK : s ∈ K.val) (outside : s ∉ F.val) (within : D.val ⊆ F.val)
    (r : P) (rs : List P) (listed : ∀ p, p ∈ rs ↔ p ∈ Live) (hr : r ∈ rs)
    (p : P) (seq : isSequential p (unionHist K D).val) :
    isSequential p
      (unionHist (sealed F.val.toList (withProposal E A s.place v) r rs) D).val := by
  let J := withProposal E A s.place v
  have jSeq := proposal_graft_mono (v := v) intersection past sK outside within p seq
  by_cases live : p ∈ Live
  · have seqJ : isSequential p J.val :=
      isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inl hw)) jSeq
    apply isSequential_of_events_in (H' := (sealed F.val.toList J r rs).val) _
      ((sealed_sequential _ _ _ _ p).mpr seqJ)
    intro w hw wp
    rcases mem_unionHist.mp hw with old | graft
    · exact old
    · apply sealed_subset _ _ _ _
      exact mem_unionHist.mpr (Or.inl ((intersection w).mpr
        ⟨within w graft,seed_visible_of_sealed seals within live seq graft wp⟩))
  · apply isSequential_of_events_in (H' := (unionHist J D).val) _ jSeq
    intro w hw wp
    rcases mem_unionHist.mp hw with old | graft
    · by_cases oldJ : w ∈ J.val
      · exact mem_unionHist.mpr (Or.inl oldJ)
      · have wl := (listed w.place).mp (sealed_new _ _ _ _ hr old oldJ).1
        exact (live (wp ▸ wl)).elim
    · exact mem_unionHist.mpr (Or.inr graft)

theorem sealed_unique {F E : H P V} {v : V}
    (unique : ∀ w ∈ E.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v)
    (r : P) (rs : List P) (hr : r ∈ rs) :
    ∀ w ∈ (sealed F.val.toList E r rs).val, ∀ u : V,
      w.event = .some ⟨.propose,[u]⟩ → u = v := by
  intro w hw u label
  by_cases old : w ∈ E.val
  · exact unique w old u label
  · have null := (sealed_new _ _ _ _ hr hw old).2
    cases null.symm.trans label

theorem sealed_observes {F E : H P V} {s : W P V} {v : V}
    (member : s ∈ E.val) (proposal : s.event = .some ⟨.propose,[v]⟩)
    (r : P) (rs : List P) (hr : r ∈ rs) :
    ∃ e ∈ (sealed F.val.toList E r rs).val, e.place ∈ rs ∧
      ∃ s ∈ e.time, s.event = .some ⟨.propose,[v]⟩ := by
  refine ⟨ObservationClosure.tick (nullPad E r (seedDepth F.val.toList)) r,
    ObservationClosure.tick_mem hr,hr,s,?_,proposal⟩
  exact nullPad_subset E r _ s member

end Resealing

section FiniteFamilies

variable [DecidableEq P] [DecidableEq (W P V)]

def liveLists (participants : List P) : List (List P) :=
  (ExposureProfileEnvironment.profiles participants).map fun mask => participants.filter mask

theorem liveLists_within (participants : List P) {rs : List P} (member : rs ∈ liveLists participants) :
    ∀ p ∈ rs, p ∈ participants := by
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp member
  exact fun _ hp => (List.mem_filter.mp hp).1

theorem liveLists_complete_on (participants : List P) (Live : Set P)
    (within : ∀ p ∈ Live, p ∈ participants) :
    ∃ rs ∈ liveLists participants, ∀ p, p ∈ rs ↔ p ∈ Live := by
  classical
  let wanted : P → Bool := fun p => decide (p ∈ Live)
  obtain ⟨mask,member,matching⟩ := ExposureProfileEnvironment.profiles_complete_on participants wanted
  refine ⟨participants.filter mask,List.mem_map.mpr ⟨mask,member,rfl⟩,?_⟩
  intro p
  constructor
  · intro inside
    obtain ⟨listed,yes⟩ := List.mem_filter.mp inside
    rw [matching p listed] at yes
    exact of_decide_eq_true yes
  · intro inside
    apply List.mem_filter.mpr
    refine ⟨within p inside,?_⟩
    rw [matching p (within p inside)]
    exact decide_eq_true inside

theorem liveLists_complete (participants : List P) (allP : ∀ p, p ∈ participants)
    (Live : Set P) : ∃ rs ∈ liveLists participants, ∀ p, p ∈ rs ↔ p ∈ Live :=
  liveLists_complete_on participants Live (fun p _ => allP p)

def happyBases (F : H P V) (participants : List P) (values : List V) : List (H P V) :=
  cuts F ++ (cuts F).flatMap fun E => (cuts F).flatMap fun A =>
    participants.flatMap fun p => values.map fun v => withProposal E A p v

omit [DecidableEq P] in
theorem happyBases_generated (F : H P V) (participants : List P) (values : List V)
    {J : H P V} (member : J ∈ happyBases F participants values) : Generated F J := by
  rcases List.mem_append.mp member with simple | extra
  · exact generated_of_cut simple
  · obtain ⟨E,he,rest⟩ := List.mem_flatMap.mp extra
    obtain ⟨A,ha,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨p,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp rest
    exact withProposal_generated (cuts_within F he) (cuts_within F ha) p v

/-- These quantified histories range over explicit finite lists. The only
unbounded-looking semantic predicates are evaluated by the finite exposure
environment and row checkers. -/
structure Checks [Nonempty P] (F : H P V) (participants : List P) (values learners : List V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) : Prop where
  cascade : ∀ E ∈ cuts F, ∀ rs ∈ liveLists participants, ∀ r ∈ rs,
    ∀ d (hd : d ∈ F.val) a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    ∀ b ∈ learners,
    let J := sealed F.val.toList E r rs
    let C := coneHist F d hd
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist J C)) →
    (∀ p ∈ rs, isSequential p (unionHist J C).val) →
    (∀ w ∈ C.val, w.place ∈ rs → w ∈ E.val) →
    (∀ p, κ p (unionHist J C).val a b) →
    (∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ rs) → Safe F J T κ B b v
  happy : ∀ E ∈ happyBases F participants values,
    ∀ rs ∈ liveLists participants, ∀ r ∈ rs, ∀ b ∈ learners, ∀ v ∈ values,
    let J := sealed F.val.toList E r rs
    Environment B T κ 0 (PaddedEcho.run T κ ∅ J) →
    (∀ p ∈ rs, isSequential p J.val) →
    (∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ rs) →
    (∀ s ∈ J.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v) →
    (∃ e ∈ J.val, e.place ∈ rs ∧ ∃ s ∈ e.time, s.event = .some ⟨.propose,[v]⟩) →
    Safe F J T κ B b v

end FiniteFamilies

section Transfer

variable [Nonempty P]

theorem safe_of_graft_mono
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {F K J : H P V} {b v : V}
    (keep : ∀ D : H P V, D.val ⊆ F.val → ∀ p,
      isSequential p (unionHist K D).val → isSequential p (unionHist J D).val)
    (safe : Safe F J T κ B b v) : Safe F K T κ B b v := by
  intro d hd c u label
  dsimp only
  intro valid edge
  let D := coneHist F d hd
  have within : D.val ⊆ F.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact hd
    · exact F.time_subset hd w before
  have jValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist J D)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (keep D within)
  have jEdge : ∀ p, Correlated (PaddedEcho.run T κ ∅ (unionHist J D))
      (symbols 0).correlationSymb (finalWorld (PaddedEcho.run T κ ∅ (unionHist J D)) p) b c := by
    intro p
    change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist J D)) p
      (unionHist J D).val b c
    rw [PaddedEcho.run_corr]
    apply ExposureProfileOrder.correlation_of_sequential_mono exposure stable
      participants allP valid (keep D within) p p
    have old := edge p
    change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist K D)) p
      (unionHist K D).val b c at old
    simp only [PaddedEcho.run_corr] at old; exact old
  exact safe d hd c u label jValid jEdge

variable [DecidableEq P] [DecidableEq (W P V)]

/-- Any correct hiding extension of the seed permissions satisfies every one
of the finite tests, for the original budget function and exposure table. -/
theorem checks_of_extension
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (values learners : List V)
    (correct : HBB4.Local.CorrectOn Proto (fun b => b ∈ learners))
    (hide : Proto.HidingCompletion) (environment : Proto.env = Environment B T κ 0)
    (seed : SeedPermissions Proto T κ F) :
    Checks F participants values learners T κ B := by
  constructor
  · intro E he rs _ r hr d hd a v label b hb J C valid seq visible edge quorum
    have generated := sealed_generated (generated_of_cut he) r rs hr
    have source := generated_execution Proto T κ F seed J generated ∅
    have within : C.val ⊆ F.val := by
      intro w hw
      rcases mem_coneHist.mp hw with rfl | before
      · exact hd
      · exact F.time_subset hd w before
    exact safe_of_hidden_seed_cascade Proto T κ B (fun b => b ∈ learners)
      correct hide environment exposure stable F J C seed source within
      (fun p => p ∈ rs) (sealed_has_deep_seals F.val.toList E r rs) valid seq
      (fun w hw hp => sealed_subset _ _ _ _ w (visible w hw hp)) hb edge quorum
      ⟨d,mem_coneHist.mpr (Or.inl rfl),label⟩
  · intro E he rs _ r hr b hb v _ J valid seq quorum unique seen
    have generated := sealed_generated (happyBases_generated F participants values he) r rs hr
    have source := generated_execution Proto T κ F seed J generated ∅
    exact safe_of_sealed_happy Proto T κ B (fun b => b ∈ learners)
      correct environment exposure stable F J seed source (fun p => p ∈ rs)
      (sealed_has_deep_seals F.val.toList E r rs) valid seq hb quorum unique seen

/-- The finite cascade tests imply the required safety statement for every
arbitrary sealed visible history. No protocol-execution hypothesis on that
history is needed. -/
theorem cascade_of_checks
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values learners : List V) (checks : Checks F participants values learners T κ B)
    (K : H P V) (Live : Set P) (seals : DeepSeals F.val.toList K Live)
    {d : W P V} (hd : d ∈ F.val) {a b v : V}
    (decision : d.event = .some ⟨.deliverSlow,[a,v]⟩) (learner : b ∈ learners)
    (valid : Environment B T κ 0
      (PaddedEcho.run T κ ∅ (unionHist K (coneHist F d hd))))
    (liveSequential : ∀ p ∈ Live, isSequential p (unionHist K (coneHist F d hd)).val)
    (visible : ∀ w ∈ (coneHist F d hd).val, w.place ∈ Live → w ∈ K.val)
    (edge : ∀ p, κ p (unionHist K (coneHist F d hd)).val a b)
    (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live) : Safe F K T κ B b v := by
  let C := coneHist F d hd
  have within : C.val ⊆ F.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact hd
    · exact F.time_subset hd w before
  obtain ⟨E,he,intersection⟩ := cuts_complete F K
  obtain ⟨rs,hrs,listed⟩ := liveLists_complete participants allP Live
  obtain ⟨Q,hQ,inLive⟩ := quorum
  obtain ⟨r,hrQ,_⟩ := (T b).pairwiseInter hQ hQ
  have hr : r ∈ rs := (listed r).mpr (inLive hrQ)
  let J := sealed F.val.toList E r rs
  have keep (D : H P V) (dWithin : D.val ⊆ F.val) (p : P) :
      isSequential p (unionHist K D).val → isSequential p (unionHist J D).val :=
    reseal_graft_mono seals intersection dWithin r rs listed hr p
  have jValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist J C)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (keep C within)
  have jSequential : ∀ p ∈ rs, isSequential p (unionHist J C).val :=
    fun p hp => keep C within p (liveSequential p ((listed p).mp hp))
  have jVisible : ∀ w ∈ C.val, w.place ∈ rs → w ∈ E.val :=
    fun w hw hp => (intersection w).mpr ⟨within w hw,visible w hw ((listed w.place).mp hp)⟩
  have jEdge : ∀ p, κ p (unionHist J C).val a b := by
    intro p
    exact ExposureProfileOrder.correlation_of_sequential_mono exposure stable
      participants allP valid (keep C within) p p (edge p)
  have jQuorum : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ rs :=
    ⟨Q,hQ,fun p hp => (listed p).mpr (inLive hp)⟩
  have safe : Safe F J T κ B b v :=
    checks.cascade E he rs hrs r hr d hd a v decision b learner
      jValid jSequential jVisible jEdge jQuorum
  exact safe_of_graft_mono T κ B exposure stable participants allP keep safe

omit [Nonempty P] [DecidableEq P] [DecidableEq (W P V)] in
private theorem sequential_of_empty_graft {K J F : H P V}
    (keep : ∀ D : H P V, D.val ⊆ F.val → ∀ p,
      isSequential p (unionHist K D).val → isSequential p (unionHist J D).val)
    (p : P) (seq : isSequential p K.val) : isSequential p J.val := by
  have old : isSequential p (unionHist K emptyHist).val := by
    apply isSequential_of_events_in (H' := K.val) _ seq
    intro w hw _
    rcases mem_unionHist.mp hw with old | impossible
    · exact old
    · exact (mem_emptyHist w impossible).elim
  have next := keep emptyHist (fun w hw => (mem_emptyHist w hw).elim) p old
  exact isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inl hw)) next

/-- The finite happy tests imply safety for any single-value proposal history
after its live participants are sealed. The original proposal may have any
finite past and need not belong to the seed family. -/
theorem happy_of_checks_mem
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (learners : List V)
    (checks : Checks F participants values learners T κ B)
    (K : H P V) (Live : Set P) (seals : DeepSeals F.val.toList K Live)
    {b v : V} (learner : b ∈ learners) (value : v ∈ values)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ K))
    (liveSequential : ∀ p ∈ Live, isSequential p K.val)
    (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live)
    (unique : ∀ s ∈ K.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v)
    (proposed : ∃ s ∈ K.val, s.event = .some ⟨.propose,[v]⟩) :
    Safe F K T κ B b v := by
  obtain ⟨E,he,intersection⟩ := cuts_complete F K
  obtain ⟨rs,hrs,listed⟩ := liveLists_complete participants allP Live
  obtain ⟨Q,hQ,inLive⟩ := quorum
  obtain ⟨r,hrQ,_⟩ := (T b).pairwiseInter hQ hQ
  have hr : r ∈ rs := (listed r).mpr (inLive hrQ)
  have qrs : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ rs :=
    ⟨Q,hQ,fun p hp => (listed p).mpr (inLive hp)⟩
  have finish (J₀ : H P V) (member : J₀ ∈ happyBases F participants values)
      (one : ∀ s ∈ J₀.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v)
      (proposal : ∃ s ∈ J₀.val, s.event = .some ⟨.propose,[v]⟩)
      (keep : ∀ D : H P V, D.val ⊆ F.val → ∀ p,
        isSequential p (unionHist K D).val →
          isSequential p (unionHist (sealed F.val.toList J₀ r rs) D).val) :
      Safe F K T κ B b v := by
    let J := sealed F.val.toList J₀ r rs
    have keepBase : ∀ p, isSequential p K.val → isSequential p J.val :=
      sequential_of_empty_graft keep
    have jValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ J) :=
      ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
        rfl (PaddedEcho.run_corr ..) keepBase
    have jSequential : ∀ p ∈ rs, isSequential p J.val :=
      fun p hp => keepBase p (liveSequential p ((listed p).mp hp))
    obtain ⟨s,hs,label⟩ := proposal
    have safe : Safe F J T κ B b v :=
      checks.happy J₀ member rs hrs r hr b learner v value
        jValid jSequential qrs (sealed_unique one r rs hr)
        (sealed_observes hs label r rs hr)
    exact safe_of_graft_mono T κ B exposure stable participants allP keep safe
  obtain ⟨s,sk,label⟩ := proposed
  by_cases sf : s ∈ F.val
  · apply finish E (List.mem_append.mpr (Or.inl he))
    · exact fun w hw u lab => unique w ((intersection w).mp hw).2 u lab
    · exact ⟨s,(intersection s).mpr ⟨sf,sk⟩,label⟩
    · exact fun D within p => reseal_graft_mono seals intersection within r rs listed hr p
  · let pastHistory : H P V := ⟨s.time,K.time_hered sk⟩
    obtain ⟨A,ha,past⟩ := cuts_complete F pastHistory
    have jMember : withProposal E A s.place v ∈ happyBases F participants values := by
      apply List.mem_append.mpr
      apply Or.inr
      exact List.mem_flatMap.mpr ⟨E,he,List.mem_flatMap.mpr ⟨A,ha,
        List.mem_flatMap.mpr ⟨s.place,allP s.place,List.mem_map.mpr ⟨v,value,rfl⟩⟩⟩⟩
    apply finish (withProposal E A s.place v) jMember
    · intro w hw u lab
      rcases mem_unionHist.mp hw with old | extra
      · exact unique w ((intersection w).mp old).2 u lab
      · rcases mem_append.mp extra with rfl | prior
        · have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj lab)).symm
          simp at hs
          exact hs
        · exact unique w (K.time_subset sk w ((past w).mp prior).2) u lab
    · exact ⟨_,mem_unionHist.mpr (Or.inr (append_mem A s.place (.some ⟨.propose,[v]⟩))),rfl⟩
    · exact fun D within p =>
        reseal_after_proposal_graft_mono seals intersection past sk sf within r rs listed hr p

theorem happy_of_checks
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (checks : Checks F participants values learners T κ B)
    (K : H P V) (Live : Set P) (seals : DeepSeals F.val.toList K Live)
    {b v : V} (learner : b ∈ learners)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ K))
    (liveSequential : ∀ p ∈ Live, isSequential p K.val)
    (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live)
    (unique : ∀ s ∈ K.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v)
    (proposed : ∃ s ∈ K.val, s.event = .some ⟨.propose,[v]⟩) :
    Safe F K T κ B b v :=
  happy_of_checks_mem T κ B exposure stable F participants allP values learners checks K Live seals
    learner (allV v) valid liveSequential quorum unique proposed

end Transfer

namespace Executable

local instance : DecidableEq (signature V).EventSymb :=
  (inferInstance : DecidableEq BudgetDepth.Rounds.EventSymbol)
local instance [DecidableEq V] : DecidableEq (signature V).Value := inferInstanceAs (DecidableEq V)

private def eventDecidableEq [DecidableEq V] : DecidableEq (signature V).EventType := fun a b => by
  cases a with
  | mk sa xa =>
    cases b with
    | mk sb xb =>
      by_cases hs : sa = sb
      · subst sb
        by_cases hx : xa = xb
        · subst xb; exact isTrue rfl
        · exact isFalse (fun h => hx (congrArg Signature.Event.args h))
      · exact isFalse (fun h => hs (congrArg Signature.Event.sym h))

local instance [DecidableEq V] : DecidableEq (signature V).EventType := eventDecidableEq
local instance maybeEq {E : Type} [DecidableEq E] : DecidableEq (MaybeEvent E) :=
  HubFast.Executable.instDecidableEqMaybeEvent

private def listDecEq {A : Type} (xs ys : List A)
    (cmp : ∀ x ∈ xs, ∀ y ∈ ys, Decidable (x = y)) : Decidable (xs = ys) :=
  match xs,ys with
  | [],[] => isTrue rfl
  | [],_ :: _ => isFalse (by intro h; cases h)
  | _ :: _,[] => isFalse (by intro h; cases h)
  | x :: xt,y :: yt =>
    match cmp x (List.mem_cons_self) y (List.mem_cons_self) with
    | isFalse hn => isFalse (fun he => hn (List.cons.inj he).1)
    | isTrue he =>
      match listDecEq xt yt (fun a ha b hb => cmp a (List.mem_cons_of_mem x ha)
          b (List.mem_cons_of_mem y hb)) with
      | isFalse hn => isFalse (fun h => hn (List.cons.inj h).2)
      | isTrue ht => isTrue (by rw [he,ht])
termination_by xs.length

private def historyDecEq {A E : Type} [DecidableEq A] [DecidableEq E]
    (h k : PreHistory A E) : Decidable (h = k) := by
  cases h with
  | mk xs =>
    cases k with
    | mk ys =>
      have cmp : ∀ t ∈ xs, ∀ u ∈ ys, Decidable (t = u) := by
        intro t ht u hu
        rcases t with ⟨pt,et,htime⟩
        rcases u with ⟨pu,eu,utime⟩
        cases (inferInstance : Decidable (pt = pu)) with
        | isFalse hn => exact isFalse (fun h => hn (congrArg Prod.fst h))
        | isTrue he =>
          subst pu
          cases (inferInstance : Decidable (et = eu)) with
          | isFalse hn => exact isFalse (fun h => hn (congrArg World.event h))
          | isTrue he =>
            subst eu
            cases historyDecEq htime utime with
            | isFalse hn => exact isFalse (fun h => hn (congrArg World.time h))
            | isTrue he => exact isTrue (by rw [he])
      cases listDecEq xs ys cmp with
      | isFalse hn => exact isFalse (fun he => hn (PreHistory.mk.inj he))
      | isTrue he => exact isTrue (congrArg PreHistory.mk he)
termination_by PreHistory.height h
decreasing_by exact PreHistory.height_lt_of_happensBefore ⟨_,_,ht⟩

/-- Structural equality for literal world tuples is computed recursively.
Neither finite seed enumeration nor its checker needs an equality oracle. -/
def worldDecidableEq [DecidableEq P] [DecidableEq V] : DecidableEq (W P V) := by
  letI : DecidableEq (PreHistory P (signature V).EventType) := historyDecEq
  exact inferInstance

variable [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := worldDecidableEq

open ExposureProfileEnvironment (Table QuorumBasis fromTable rowCheck environmentCheck
  environmentCheck_spec)

def quorumCheck (bases : V → List (List P)) (rs : List P) (b : V) : Bool :=
  decide (∃ Q ∈ bases b, ∀ p ∈ Q, p ∈ rs)

omit [Nonempty P] [DecidableEq V] in
theorem quorumCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (rs : List P) (b : V) :
    quorumCheck bases rs b = true ↔ ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ rs := by
  rw [quorumCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨Q,hQ,inside⟩
    exact ⟨_,basis.sound b Q hQ,inside⟩
  · rintro ⟨Q,hQ,inside⟩
    obtain ⟨R,hR,sub⟩ := basis.covers b Q hQ
    exact ⟨R,hR,fun p hp => inside p (sub p hp)⟩

def safeCheck (F J : H P V) (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (b v : V) : Bool :=
  F.val.toList.attach.all fun entry =>
    let D := coneHist F entry.val (mem_toList.mp entry.property)
    let G := unionHist J D
    decide (∀ c ∈ values, ∀ u ∈ values, entry.val.event = .some ⟨.deliverSlow,[c,u]⟩ →
      environmentCheck participants values bases table B G = true →
      (∀ p ∈ participants, rowCheck table p G.val b c = true) → v = u)

theorem safeCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F J : H P V) (b v : V) :
    safeCheck F J participants values bases table B b v = true ↔
      Safe F J T (fromTable table) B b v := by
  simp only [safeCheck,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro test d hd c u label
    dsimp only
    intro valid edge
    have item := test ⟨d,mem_toList.mpr hd⟩ (List.mem_attach _ _)
    apply item c (allV c) u (allV u) label
    · exact (environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mpr valid
    · intro p _
      have old := edge p
      change corrOf (symbols 0).toBase (PaddedEcho.run T (fromTable table) ∅ _) p _ b c at old
      simp only [PaddedEcho.run_corr] at old; exact old
  · intro safe entry _ c _ u _ label valid edge
    have env := (environmentCheck_spec T participants allP values allV bases basis table B stable
      (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mp valid
    apply safe entry.val (mem_toList.mp entry.property) c u label env
    intro p
    change corrOf (symbols 0).toBase (PaddedEcho.run T (fromTable table) ∅ _) p _ b c
    have hs := edge p (allP p)
    simp only [PaddedEcho.run_corr] at hs ⊢
    exact hs

def cascadeCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Bool :=
  (cuts F).all fun E => (liveLists participants).all fun rs => rs.all fun r =>
    F.val.toList.attach.all fun entry =>
      let C := coneHist F entry.val (mem_toList.mp entry.property)
      let J := sealed F.val.toList E r rs
      let G := unionHist J C
      decide (∀ a ∈ values, ∀ v ∈ values, ∀ b ∈ learners,
        entry.val.event = .some ⟨.deliverSlow,[a,v]⟩ →
        environmentCheck participants values bases table B G = true →
        (∀ p ∈ rs, HubFast.Executable.sequentialCheck p G.val = true) →
        (∀ w ∈ C.val.toList, w.place ∈ rs → w ∈ E.val.toList) →
        (∀ p ∈ participants, rowCheck table p G.val a b = true) →
        quorumCheck bases rs b = true →
        safeCheck F J participants values bases table B b v = true)

def happyCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Bool :=
  (happyBases F participants values).all fun E =>
    (liveLists participants).all fun rs => rs.all fun r =>
      let J := sealed F.val.toList E r rs
      decide (∀ b ∈ learners, ∀ v ∈ values,
        environmentCheck participants values bases table B J = true →
        (∀ p ∈ rs, HubFast.Executable.sequentialCheck p J.val = true) →
        quorumCheck bases rs b = true →
        (∀ s ∈ J.val.toList, ∀ u ∈ values, s.event = .some ⟨.propose,[u]⟩ → u = v) →
        (∃ e ∈ J.val.toList, e.place ∈ rs ∧
          ∃ s ∈ e.time.toList, s.event = .some ⟨.propose,[v]⟩) →
        safeCheck F J participants values bases table B b v = true)

def checksCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Bool :=
  cascadeCheck F participants values learners bases table B &&
    happyCheck F participants values learners bases table B

/-- A terminating Boolean evaluator for the complete finite reference tests.
This theorem does not assert that passing the tests alone constructs a
protocol; that step is the separate seed-extension problem. -/
theorem checksCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) :
    checksCheck F participants values learners bases table B = true ↔
      Checks F participants values learners T (fromTable table) B := by
  simp only [checksCheck,Bool.and_eq_true,cascadeCheck,happyCheck,
    List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨cascade,happy⟩
    constructor
    · intro E he rs hrs r hr d hd a v label b hb J C valid seq visible edge quorum
      have item := cascade E he rs hrs r hr ⟨d,mem_toList.mpr hd⟩ (List.mem_attach _ _)
        a (allV a) v (allV v) b hb label
      apply (safeCheck_spec T participants allP values allV bases basis table B stable F J b v).mp
      apply item
      · exact (environmentCheck_spec T participants allP values allV bases basis table B stable
          (PaddedEcho.run T (fromTable table) ∅ (unionHist J C)) rfl (PaddedEcho.run_corr ..)).mpr valid
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mpr (seq p hp)
      · exact fun w hw hp => mem_toList.mpr (visible w (mem_toList.mp hw) hp)
      · exact fun p _ => edge p
      · exact (quorumCheck_spec T bases basis rs b).mpr quorum
    · intro E he rs hrs r hr b hb v hv J valid seq quorum unique seen
      have item := happy E he rs hrs r hr b hb v hv
      apply (safeCheck_spec T participants allP values allV bases basis table B stable F J b v).mp
      apply item
      · exact (environmentCheck_spec T participants allP values allV bases basis table B stable
          (PaddedEcho.run T (fromTable table) ∅ J) rfl (PaddedEcho.run_corr ..)).mpr valid
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mpr (seq p hp)
      · exact (quorumCheck_spec T bases basis rs b).mpr quorum
      · exact fun s hs u _ label => unique s (mem_toList.mp hs) u label
      · simpa only [mem_toList] using seen
  · intro checks
    constructor
    · intro E he rs hrs r hr entry _ a _ v _ b hb label valid seq visible edge quorum
      have valid' := (environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mp valid
      apply (safeCheck_spec T participants allP values allV bases basis table B stable F _ b v).mpr
      apply checks.cascade E he rs hrs r hr entry.val (mem_toList.mp entry.property)
        a v label b hb valid'
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mp (seq p hp)
      · exact fun w hw hp => mem_toList.mp (visible w (mem_toList.mpr hw) hp)
      · exact fun p => edge p (allP p)
      · exact (quorumCheck_spec T bases basis rs b).mp quorum
    · intro E he rs hrs r hr b hb v hv valid seq quorum unique seen
      have valid' := (environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mp valid
      apply (safeCheck_spec T participants allP values allV bases basis table B stable F _ b v).mpr
      apply checks.happy E he rs hrs r hr b hb v hv valid'
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mp (seq p hp)
      · exact (quorumCheck_spec T bases basis rs b).mp quorum
      · exact fun s hs u label => unique s (mem_toList.mpr hs) u (allV u) label
      · simpa only [mem_toList] using seen

/-- info: true -/
#guard_msgs in
#eval checksCheck (P := Fin 1) (V := Fin 2) emptyHist [0] [0,1] [0,1]
  (fun _ => [[0]]) (fun _ _ _ _ => true) (fun _ => 0)

/-- info: 'ModalDistribution.LowerBound.ExposureSeedFiniteTest.Executable.checksCheck_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checksCheck_spec

end Executable

end ModalDistribution.LowerBound.ExposureSeedFiniteTest
