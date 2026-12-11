import ModalDistribution.LowerBound.Recovery.SimpleRecoveryProvenance
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledCompletion
import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryCompletion
import ModalDistribution.LowerBound.HBB4Analysis.LocalHiding

/-!
# Fair completion and hiding completion of the simplified recovery protocol

The completion proof uses environment preservation on histories satisfying
the local permissions and preserving every previously sequential participant.
Each extension retains the old tuples, preserves the specified visibility
restriction, adds no proposals and satisfies the original `ThyLive` theory.
It needs finitely many participants and finitely many learners; the values
are those proposed in the history at hand.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction hiding Action actions
open FrozenRecovery.Pooled.Run (view_layer)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]

omit [Nonempty P] in
theorem present_mono {r : Nat} {H K : History P (Sig L X).EventType} (hsub : H.val ⊆ K.val)
    {p : P} {a : Action L X r} (h : Present H p a) : Present K p a := by
  obtain ⟨e, he, hp, ha⟩ := h
  exact ⟨e, hsub e he, hp, ha⟩

abbrev Environment (B : Val L X → Nat) (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (r : Nat) := HeterogeneousRecovery.Concrete.Environment B T κ r

/-- Environment preservation only on histories whose actual actions satisfy the
new protocol's local permissions. -/
def ExecutionStable (B : L → Nat) (T : Topology (Sig L X) P)
    (κ : Correlation (Sig L X) P) (r : Nat) : Prop :=
  ∀ M : Model (Sig L X) P, Environment (vB B) T κ r M →
    ∀ (Live : Set P) (H : History P (Sig L X).EventType),
      Executions B r (PaddedEcho.run T κ Live H) →
      (∀ p, isSequential p M.history.val → isSequential p H.val) →
      Env (budgetSymbols B r) (PaddedEcho.run T κ Live H)

namespace Completion

open HeterogeneousRecovery.Concrete.Completion (run)

variable (B : L → Nat) (T : Topology (Sig L X) P)
    (κ : Correlation (Sig L X) P) (r : Nat)
    (M₀ : Model (Sig L X) P) (Live : Set P)
    (Vis : Set (World P (Sig L X).EventType))

def Eligible (H : History P (Sig L X).EventType) (p : P) (a : Action L X r) : Prop :=
  p ∈ Live ∧ Enabled T B p (view κ p H.val) a

structure Good (ps : List P) (H : History P (Sig L X).EventType) : Prop where
  executions : Executions B r (run T κ M₀ Live H)
  environment : Environment (vB B) T κ r (run T κ M₀ Live H)
  ownVisible : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val
  oldVisible : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis
  sequential : ∀ p,
    isSequential (Event := (Sig L X).EventType) p (unionHist M₀.history H).val ↔
      isSequential (Event := (Sig L X).EventType) p M₀.history.val
  newOnly : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
    ∀ v : Val L X, t.event ≠ .some ⟨.propose, [v]⟩
  closed : ∃ J, H = ObservationClosure.twice J ps

theorem environment_of_sequential (hstable : ExecutionStable B T κ r)
    (he : Environment (vB B) T κ r M₀) (H : History P (Sig L X).EventType)
    (hb : Executions B r (run T κ M₀ Live H))
    (hs : ∀ p, isSequential (Event := (Sig L X).EventType) p M₀.history.val →
      isSequential (Event := (Sig L X).EventType) p (unionHist M₀.history H).val) :
    Environment (vB B) T κ r (run T κ M₀ Live H) :=
  ⟨hstable M₀ he Live (unionHist M₀.history H) hb hs, rfl, PaddedEcho.run_corr ..⟩

theorem close_good (hstable : ExecutionStable B T κ r) (he : Environment (vB B) T κ r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (Sig L X).EventType)
    (hb : Executions B r (run T κ M₀ Live H))
    (ho : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val)
    (hv : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis)
    (hs : ∀ p,
      isSequential (Event := (Sig L X).EventType) p (unionHist M₀.history H).val ↔
      isSequential (Event := (Sig L X).EventType) p M₀.history.val)
    (hn : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : Val L X, t.event ≠ .some ⟨.propose, [v]⟩) :
    Good B T κ r M₀ Live Vis ps (ObservationClosure.twice H ps) := by
  have hownps : ∀ t ∈ M₀.history.val, t.place ∈ ps → t ∈ H.val :=
    fun t ht hp => ho t ht ((hps _).mp hp)
  have hseq : ∀ p,
      isSequential (Event := (Sig L X).EventType) p
        (unionHist M₀.history (ObservationClosure.twice H ps)).val ↔
      isSequential (Event := (Sig L X).EventType) p M₀.history.val :=
    fun p => (HiddenObservation.union_twice_sequential_iff hownps).trans (hs p)
  have hclosed : Executions B r (run T κ M₀ Live (ObservationClosure.twice H ps)) := by
    intro w hw
    change Allowed T (corrOf (symbols r).toBase (run T κ M₀ Live _)) B r w
    rw [show corrOf (symbols r).toBase (run T κ M₀ Live _) = κ from PaddedEcho.run_corr ..]
    rcases w with ⟨p, ev, past⟩
    cases ev with
    | none => exact Or.inl rfl
    | some E =>
      have hold : (p, .some E, past) ∈ (run T κ M₀ Live H).history.val := by
        rcases mem_unionHist.mp hw with hw | hw
        · exact mem_unionHist.mpr (Or.inl hw)
        · exact mem_unionHist.mpr (Or.inr (ObservationClosure.twice_atom_original hw rfl))
      have hr := hb _ hold
      change Allowed T (corrOf (symbols r).toBase (run T κ M₀ Live H)) B r _ at hr
      rwa [show corrOf (symbols r).toBase (run T κ M₀ Live H) = κ from PaddedEcho.run_corr ..] at hr
  refine ⟨hclosed, environment_of_sequential B T κ r M₀ Live hstable he _ hclosed
    (fun p hp => (hseq p).mpr hp), ?_, ?_, hseq, ?_, ⟨H, rfl⟩⟩
  · intro t ht hp
    exact ObservationClosure.subset_twice H ps t (ho t ht hp)
  · intro t ht htold
    by_cases htH : t ∈ H.val
    · exact hv t htH htold
    · exact hown t htold ((hps _).mp (ObservationClosure.twice_new ht htH).1)
  · intro t ht htold
    by_cases htH : t ∈ H.val
    · exact hn t htH htold
    · obtain ⟨hp, hev⟩ := ObservationClosure.twice_new ht htH
      exact ⟨(hps _).mp hp, fun v he => by rw [hev] at he; cases he⟩

theorem initial_good (hstable : ExecutionStable B T κ r) (hb : Executions B r M₀)
    (he : Environment (vB B) T κ r M₀) (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ H, Good B T κ r M₀ Live Vis ps H := by
  let W := filterHist M₀.history Vis hdown
  have hunion : ∀ t, t ∈ (unionHist M₀.history W).val ↔ t ∈ M₀.history.val := by
    intro t
    exact ⟨fun ht => (mem_unionHist.mp ht).elim id (fun ht => (mem_filterHist.mp ht).1),
      fun ht => mem_unionHist.mpr (Or.inl ht)⟩
  refine ⟨ObservationClosure.twice W ps,
    close_good B T κ r M₀ Live Vis hstable he ps hps hown W ?_ ?_ ?_ ?_ ?_⟩
  · intro w hw
    have hr := hb w ((hunion w).mp hw)
    change Allowed M₀.learner (corrOf (symbols r).toBase M₀) B r w at hr
    rw [he.2.1, he.2.2] at hr
    change Allowed T (corrOf (symbols r).toBase (run T κ M₀ Live W)) B r w
    rwa [show corrOf (symbols r).toBase (run T κ M₀ Live W) = κ from PaddedEcho.run_corr ..]
  · intro t ht hp
    exact mem_filterHist.mpr ⟨ht, hown t ht hp⟩
  · intro t ht _
    exact (mem_filterHist.mp ht).2
  · intro p
    constructor
    · intro hseq
      exact isSequential_of_events_in (fun t ht _ => (hunion t).mpr ht) hseq
    · intro hseq
      exact isSequential_of_events_in (fun t ht _ => (hunion t).mp ht) hseq
  · intro t ht hn
    exact (hn (mem_filterHist.mp ht).1).elim

theorem grow_good (hstable : ExecutionStable B T κ r) (he : Environment (vB B) T κ r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (Sig L X).EventType) (hg : Good B T κ r M₀ Live Vis ps H)
    (p : P) (a : Action L X r) (ha : Eligible B T κ r Live H p a) :
    ∃ K, Good B T κ r M₀ Live Vis ps K ∧ H.val ⊆ K.val ∧ Present K p a := by
  let J := append H p (.some a.atom)
  have hs : ∀ q,
      isSequential (Event := (Sig L X).EventType) q (unionHist M₀.history J).val ↔
        isSequential (Event := (Sig L X).EventType) q M₀.history.val := by
    intro q
    exact (HiddenObservation.union_append_sequential_iff
      (fun t ht hp => hg.ownVisible t ht (hp ▸ ha.1))).trans (hg.sequential q)
  have hb : Executions B r (run T κ M₀ Live J) := by
    intro w hw
    change Allowed T (corrOf (symbols r).toBase (run T κ M₀ Live J)) B r w
    rw [show corrOf (symbols r).toBase (run T κ M₀ Live J) = κ from PaddedEcho.run_corr ..]
    have old (u : World P (Sig L X).EventType)
        (hu : u ∈ (unionHist M₀.history H).val) : Allowed T κ B r u := by
      have hr := hg.executions u hu
      change Allowed T (corrOf (symbols r).toBase (run T κ M₀ Live H)) B r u at hr
      rwa [show corrOf (symbols r).toBase (run T κ M₀ Live H) = κ from PaddedEcho.run_corr ..] at hr
    rcases mem_unionHist.mp hw with hw | hw
    · exact old w (mem_unionHist.mpr (Or.inl hw))
    · rcases mem_append.mp hw with rfl | hw
      · exact Or.inr (Or.inr ⟨a, rfl, ha.2.1⟩)
      · exact old w (mem_unionHist.mpr (Or.inr hw))
  have ho : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ J.val :=
    fun t ht hp => append_subset H p _ t (hg.ownVisible t ht hp)
  have hv : ∀ t ∈ J.val, t ∈ M₀.history.val → t ∈ Vis := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · exact hown _ htold ha.1
    · exact hg.oldVisible t ht htold
  have hn : ∀ t ∈ J.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : Val L X, t.event ≠ .some ⟨.propose, [v]⟩ := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨ha.1, fun v he => ?_⟩
      exact a.atom_nonproposal (congrArg Signature.Event.sym (MaybeEvent.some.inj he))
    · exact hg.newOnly t ht htold
  refine ⟨ObservationClosure.twice J ps,
    close_good B T κ r M₀ Live Vis hstable he ps hps hown J hb ho hv hs hn,
    fun t ht => ObservationClosure.subset_twice J ps t (append_subset H p _ t ht), ?_⟩
  exact ⟨(p, .some a.atom, H.val),
    ObservationClosure.subset_twice J ps _ (append_mem H p _), rfl, rfl⟩

theorem fair_of_saturated (htick : Local.Hiding.TickInvariant κ)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hlive : ∀ p ∈ Live, isSequential (Event := (Sig L X).EventType) p M₀.history.val)
    (H : History P (Sig L X).EventType) (hg : Good B T κ r M₀ Live Vis ps H)
    (hsat : ∀ p a, Eligible B T κ r Live H p a → Present H p a) :
    Fair B r (run T κ M₀ Live H) := by
  obtain ⟨J, rfl⟩ := hg.closed
  let M := run T κ M₀ Live (ObservationClosure.twice J ps)
  have hsub : (ObservationClosure.twice J ps).val ⊆ M.history.val :=
    fun t ht => mem_unionHist.mpr (Or.inr ht)
  have hl : ∀ w : World P (Sig L X).EventType,
      (⟪w⟫ ⊨[M] (symbols r).live) ↔ w.place ∈ ps :=
    fun w => (PaddedEcho.run_live T κ Live _ w).trans (hps w.place).symm
  have hvisible : ∀ t ∈ M.history.val, t.place ∈ ps →
      t ∈ (ObservationClosure.twice J ps).val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hg.ownVisible t ht ((hps _).mp hp)
    · exact ht
  have hs : ∀ p ∈ ps, isSequential (Event := (Sig L X).EventType) p M.history.val :=
    fun p hp => (hg.sequential p).mpr (hlive p ((hps p).mp hp))
  refine ⟨HiddenObservation.thyLive hsub hl hvisible hs, ?_⟩
  intro p hp
  have hpL : p ∈ Live := (PaddedEcho.run_live T κ Live
    (unionHist M₀.history (ObservationClosure.twice J ps)) (finalWorld M p)).mp hp
  have hpPS : p ∈ ps := (hps p).mpr hpL
  let t := ObservationClosure.tick (ObservationClosure.layer J ps) p
  have ht : t ∈ M.history.val := hsub t (ObservationClosure.tick_mem hpPS)
  refine ⟨t, ⟨ht, rfl, rfl, ?_⟩, ?_⟩
  · intro u hu hup
    have huvis := hvisible u hu (hup ▸ hpPS)
    rcases ObservationClosure.mem_layer.mp huvis with ⟨q, _, rfl⟩ | huvis
    · exact Or.inr (by have hqp : q = p := hup; rw [hqp])
    · exact Or.inl huvis
  · intro a ha
    change Enabled T B p (view (corrOf (symbols r).toBase M) p
      (ObservationClosure.layer J ps).val) a at ha
    rw [show corrOf (symbols r).toBase M = κ from PaddedEcho.run_corr ..] at ha
    have eligible : Eligible B T κ r Live (ObservationClosure.twice J ps) p a := by
      refine ⟨hpL, ?_⟩
      change Enabled T B p
        (view κ p (ObservationClosure.layer (ObservationClosure.layer J ps) ps).val) a
      rwa [view_layer htick p (ObservationClosure.layer J ps) ps]
    exact present_mono hsub (hsat p a eligible)

end Completion

/-- Finite completion from any admissible prefix, with arbitrary permitted
hidden old worlds and the full original communication theory. -/
theorem completionOfExecutionStable (B : L → Nat) (T : Topology (Sig L X) P)
    (κ : Correlation (Sig L X) P) (r : Nat)
    (hstable : ExecutionStable B T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List L) (hlearners : ∀ a : L, a ∈ learners)
    (M₀ : Model (Sig L X) P) (hb : Executions B r M₀)
    (he : Environment (vB B) T κ r M₀) (Live : Set P)
    (Vis : Set (World P (Sig L X).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (Sig L X).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M, Executions B r M ∧ Fair B r M ∧ Environment (vB B) T κ r M ∧
      M.learner = M₀.learner ∧ corrOf (symbols r).toBase M = corrOf (symbols r).toBase M₀ ∧
      (∀ p h, IsLive (symbols r).toBase M p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M.history.val ∧
      ∀ w ∈ M.history.val, w ∉ M₀.history.val → w.place ∈ Live ∧
        (∀ v : Val L X, w.event ≠ .some ⟨.propose, [v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hparticipants p, h⟩⟩
  obtain ⟨vs,hvs⟩ := Local.Hiding.proposed_list M₀.history.val.toList
  let xs : List X := vs.filterMap Sum.getRight?
  let pairs := ps.flatMap (fun p => (actions learners xs r).map (fun a => (p, a)))
  obtain ⟨H, hg, hsat⟩ := FiniteSaturation.exists_saturated pairs
    (Completion.Good B T κ r M₀ Live Vis ps)
    (fun H x => Present H x.1 x.2) (fun H x => Completion.Eligible B T κ r Live H x.1 x.2)
    (Completion.initial_good B T κ r M₀ Live Vis hstable hb he ps hps hdown hown) (by
      intro H hg x _ ha _
      obtain ⟨K, hk, hsub, hp⟩ :=
        Completion.grow_good B T κ r M₀ Live Vis hstable he ps hps hown H hg x.1 x.2 ha
      exact ⟨K, hk, fun _ hy => present_mono hsub hy, hp⟩)
  have hf := Completion.fair_of_saturated B T κ r M₀ Live Vis htick ps hps hlive H hg (by
    intro p a ha
    apply hsat (p, a) _ ha
    exact List.mem_flatMap.mpr ⟨p, (hps p).mpr ha.1, List.mem_map.mpr
      ⟨a, mem_actions hlearners (by
        let N := HeterogeneousRecovery.Concrete.Completion.run T κ M₀ Live H
        have incl : H.val ⊆ N.history.val := fun t ht => mem_unionHist.mpr (Or.inr ht)
        apply permitted_value hg.executions hg.environment.1 incl
          ⟨p,isSequential_of_events_in (fun t ht _ => incl t ht) ((hg.sequential p).mpr (hlive p ha.1))⟩
          (p := p)
        · have h := ha.2.1
          change Permitted T B p (view (corrOf (symbols r).toBase N) p H.val) a
          rw [show corrOf (symbols r).toBase N = κ from PaddedEcho.run_corr ..]
          exact h
        · intro w hw v hprop
          refine List.mem_filterMap.mpr ⟨.inr v,hvs w ?_ (.inr v) hprop,rfl⟩
          apply mem_toList.mpr
          rcases mem_unionHist.mp hw with hold | hH
          · exact hold
          · exact Classical.byContradiction (fun hold => (hg.newOnly w hH hold).2 (.inr v) hprop)), rfl⟩⟩)
  refine ⟨HeterogeneousRecovery.Concrete.Completion.run T κ M₀ Live H, hg.executions, hf, hg.environment, he.2.1.symm,
    (PaddedEcho.run_corr T κ Live _).trans he.2.2.symm,
    fun p h => PaddedEcho.run_live T κ Live _ (p, †, h),
    fun t ht => mem_unionHist.mpr (Or.inl ht), ?_⟩
  intro w hw hwold
  have hwH : w ∈ H.val := (mem_unionHist.mp hw).elim (fun h => (hwold h).elim) id
  obtain ⟨hp, hprop⟩ := hg.newOnly w hwH hwold
  exact ⟨hp, hprop, fun u huw huold => hg.oldVisible u (H.time_subset hwH u huw) huold⟩

def protocolOfExecutionStable (B : L → Nat) (T : Topology (Sig L X) P)
    (κ : Correlation (Sig L X) P) (r : Nat)
    (hstable : ExecutionStable B T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List L) (hlearners : ∀ a : L, a ∈ learners) :
    Protocol (Sig L X) P (symbols r).toBase where
  executions := Executions B r
  env := Environment (vB B) T κ r
  fair := Fair B r
  fair_sequential := by
    intro M hf p hp
    exact thyLive_liveSeq hf.1 (t := finalWorld M p)
      (PreHistory.happensBeforeEq_refl _) hp
  fair_observes := by
    intro M hf p hp w hw E hE hlw
    have hax := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (KnowledgeBody.event E)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have hprem : ⟪finalWorld M p⟫ ⊨[M]
        ⤒ᶠ (♢ᶠ↓[[]] ((symbols r).live ∧ᶠ Formula.ofEvent E)) := by
      apply (Sat.atEnd M _ _).mpr
      exact observedAt_iff.mp
        ⟨w, hw, Sat.and_intro M w hlw (ofEvent_iff.mpr ⟨hE, hw⟩)⟩
    obtain ⟨t, ht, htp, hs⟩ := (Sat.sometime M _ _).mp
      (Sat.imp_elim M _ (Sat.imp_elim M _ hax hprem) hp)
    exact ⟨t, ht, htp, observedAt_iff.mpr hs⟩
  local_closure := by
    intro M hc w hw
    cases he : w.event with
    | none => exact Or.inl he
    | some E =>
      obtain ⟨N, hN, hT, hκ, hn⟩ := hc w hw E he
      have hr := hN w hn
      change Allowed N.learner (corrOf (symbols r).toBase N) B r w at hr
      rw [hT, hκ] at hr
      exact hr
  propose_free := by
    intro M N hM hT hpred w v hev hiff t ht
    have hκ : corrOf (symbols r).toBase N = corrOf (symbols r).toBase M := by
      unfold corrOf
      rw [hpred]
    rcases (hiff t).mp ht with ht | rfl
    · have hr := hM t ht
      change Allowed N.learner (corrOf (symbols r).toBase N) B r t
      rwa [hT, hκ]
    · exact Or.inr (Or.inl ⟨v, hev⟩)
  fair_completion := by
    intro M hb he Live hlive
    obtain ⟨N, hN, hf, heN, hT, hκ, hl, hsub, hn⟩ := completionOfExecutionStable B T κ r hstable htick
      participants hparticipants learners hlearners M hb he Live Set.univ hlive
      (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    exact ⟨N, hN, hf, heN, hT, hκ, hl, hsub,
      fun w hw hold => ⟨(hn w hw hold).1, (hn w hw hold).2.1⟩⟩

theorem hidingOfExecutionStable (B : L → Nat) (T : Topology (Sig L X) P)
    (κ : Correlation (Sig L X) P) (r : Nat)
    (hstable : ExecutionStable B T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List L) (hlearners : ∀ a : L, a ∈ learners) :
    (protocolOfExecutionStable B T κ r hstable htick participants hparticipants learners
      hlearners).HidingCompletion := by
  intro M hb he Live Vis hlive hdown hown
  obtain ⟨N, hN, hf, heN, hT, hκ, hl, hsub, hn⟩ := completionOfExecutionStable B T κ r hstable htick
    participants hparticipants learners hlearners M hb he Live Vis hlive hdown hown
  exact ⟨N, hN, hf, heN, hT, hκ, hl, hsub,
    fun w hw hold => ⟨(hn w hw hold).1, (hn w hw hold).2.2⟩⟩

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run
