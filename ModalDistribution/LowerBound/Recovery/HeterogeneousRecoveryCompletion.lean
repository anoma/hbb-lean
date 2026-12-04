import ModalDistribution.LowerBound.Recovery.FrozenRecoveryActions
import ModalDistribution.LowerBound.HBB4Analysis.LocalHiding

/-!
# Finite hiding completion for frozen-row recovery

The completion proof uses environment preservation on histories satisfying
the local permissions and preserving every previously sequential participant.
Each extension retains the old tuples, preserves the specified visibility
restriction, adds no proposals and satisfies the original `ThyLive` theory.
`FrozenRecoveryCompletion` specializes it to one uniform budget.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type}

theorem view_layer {κ : Correlation (signature V) P}
    (htick : Local.Hiding.TickInvariant κ) (p : P)
    (H : History P (signature V).EventType) (ps : List P) :
    view κ p (ObservationClosure.layer H ps).val = view κ p H.val := by
  have he : (fun e : World P (signature V).EventType =>
      e ∈ (ObservationClosure.layer H ps).val ∧ e.event ≠ †) =
      (fun e => e ∈ H.val ∧ e.event ≠ †) := by
    funext e
    apply propext
    constructor
    · rintro ⟨hm, hn⟩
      rcases ObservationClosure.mem_layer.mp hm with ⟨q, _, rfl⟩ | hm
      · exact (hn rfl).elim
      · exact ⟨hm, hn⟩
    · rintro ⟨hm, hn⟩
      exact ⟨ObservationClosure.subset_layer H ps e hm, hn⟩
  unfold view
  rw [he, htick p H ps]

theorem present_mono {code : Code V} {r : Nat}
    {H K : History P (signature V).EventType} (hsub : H.val ⊆ K.val)
    {p : P} {a : Action V r} (h : Present code H p a) : Present code K p a := by
  obtain ⟨e, he, hp, ha⟩ := h
  exact ⟨e, hsub e he, hp, ha⟩

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction hiding Action actions
open FrozenRecovery.Concrete (Action view Matches Present view_layer present_mono actions mem_actions)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def Environment (B : V → Nat) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (M : Model (signature V) P) : Prop :=
  Env { symbols r with depthBound := B } M ∧ M.learner = T ∧ corrOf (symbols r).toBase M = κ

/-- The original environment is preserved when no previously sequential
participant becomes nonsequential, independently of event labels. -/
def EnvStable (B : V → Nat) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) : Prop :=
  ∀ M : Model (signature V) P, Environment B T κ r M →
    ∀ (Live : Set P) (H : History P (signature V).EventType),
      (∀ p, isSequential (Event := (signature V).EventType) p M.history.val →
        isSequential (Event := (signature V).EventType) p H.val) →
      Env { symbols r with depthBound := B } (PaddedEcho.run T κ Live H)

/-- Environment preservation only on histories whose actual actions satisfy the
new protocol's local permissions. -/
def ExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat) : Prop :=
  ∀ M : Model (signature V) P, Environment code.budget T κ r M →
    ∀ (Live : Set P) (H : History P (signature V).EventType),
      Executions code r (PaddedEcho.run T κ Live H) →
      (∀ p, isSequential p M.history.val → isSequential p H.val) →
      Env (budgetSymbols code r) (PaddedEcho.run T κ Live H)

theorem EnvStable.onExecutions {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {r : Nat} {code : Code V} (h : EnvStable code.budget T κ r) : ExecutionStable code T κ r :=
  fun M hm Live H _ hs => h M hm Live H hs

namespace Completion

variable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))

def run (H : History P (signature V).EventType) : Model (signature V) P :=
  PaddedEcho.run T κ Live (unionHist M₀.history H)

def Eligible (H : History P (signature V).EventType) (p : P) (a : Action V r) : Prop :=
  p ∈ Live ∧ Enabled code T p (view κ p H.val) a

structure Good (ps : List P) (H : History P (signature V).EventType) : Prop where
  executions : Executions code r (run T κ M₀ Live H)
  environment : Environment code.budget T κ r (run T κ M₀ Live H)
  ownVisible : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val
  oldVisible : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis
  sequential : ∀ p,
    isSequential (Event := (signature V).EventType) p (unionHist M₀.history H).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val
  newOnly : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
    ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩
  closed : ∃ J, H = ObservationClosure.twice J ps

theorem environment_of_sequential (hstable : ExecutionStable code T κ r)
    (he : Environment code.budget T κ r M₀) (H : History P (signature V).EventType)
    (hb : Executions code r (run T κ M₀ Live H))
    (hs : ∀ p, isSequential (Event := (signature V).EventType) p M₀.history.val →
      isSequential (Event := (signature V).EventType) p (unionHist M₀.history H).val) :
    Environment code.budget T κ r (run T κ M₀ Live H) :=
  ⟨hstable M₀ he Live (unionHist M₀.history H) hb hs, rfl, PaddedEcho.run_corr ..⟩

theorem close_good (hstable : ExecutionStable code T κ r) (he : Environment code.budget T κ r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (signature V).EventType)
    (hb : Executions code r (run T κ M₀ Live H))
    (ho : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val)
    (hv : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis)
    (hs : ∀ p,
      isSequential (Event := (signature V).EventType) p (unionHist M₀.history H).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hn : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩) :
    Good code T κ r M₀ Live Vis ps (ObservationClosure.twice H ps) := by
  have hownps : ∀ t ∈ M₀.history.val, t.place ∈ ps → t ∈ H.val :=
    fun t ht hp => ho t ht ((hps _).mp hp)
  have hseq : ∀ p,
      isSequential (Event := (signature V).EventType) p
        (unionHist M₀.history (ObservationClosure.twice H ps)).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val :=
    fun p => (HiddenObservation.union_twice_sequential_iff hownps).trans (hs p)
  have hclosed : Executions code r (run T κ M₀ Live (ObservationClosure.twice H ps)) := by
    intro w hw
    change Allowed code T (corrOf (symbols r).toBase (run T κ M₀ Live _)) r w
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
      change Allowed code T (corrOf (symbols r).toBase (run T κ M₀ Live H)) r _ at hr
      rwa [show corrOf (symbols r).toBase (run T κ M₀ Live H) = κ from PaddedEcho.run_corr ..] at hr
  refine ⟨hclosed, environment_of_sequential code T κ r M₀ Live hstable he _ hclosed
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

theorem initial_good (hstable : ExecutionStable code T κ r) (hb : Executions code r M₀)
    (he : Environment code.budget T κ r M₀) (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ H, Good code T κ r M₀ Live Vis ps H := by
  let W := filterHist M₀.history Vis hdown
  have hunion : ∀ t, t ∈ (unionHist M₀.history W).val ↔ t ∈ M₀.history.val := by
    intro t
    exact ⟨fun ht => (mem_unionHist.mp ht).elim id (fun ht => (mem_filterHist.mp ht).1),
      fun ht => mem_unionHist.mpr (Or.inl ht)⟩
  refine ⟨ObservationClosure.twice W ps,
    close_good code T κ r M₀ Live Vis hstable he ps hps hown W ?_ ?_ ?_ ?_ ?_⟩
  · intro w hw
    have hr := hb w ((hunion w).mp hw)
    change Allowed code M₀.learner (corrOf (symbols r).toBase M₀) r w at hr
    rw [he.2.1, he.2.2] at hr
    change Allowed code T (corrOf (symbols r).toBase (run T κ M₀ Live W)) r w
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

theorem grow_good (hstable : ExecutionStable code T κ r) (he : Environment code.budget T κ r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (signature V).EventType) (hg : Good code T κ r M₀ Live Vis ps H)
    (p : P) (a : Action V r) (ha : Eligible code T κ r Live H p a) :
    ∃ K, Good code T κ r M₀ Live Vis ps K ∧ H.val ⊆ K.val ∧ Present code K p a := by
  let J := append H p (.some (a.atom code))
  have hs : ∀ q,
      isSequential (Event := (signature V).EventType) q (unionHist M₀.history J).val ↔
        isSequential (Event := (signature V).EventType) q M₀.history.val := by
    intro q
    exact (HiddenObservation.union_append_sequential_iff
      (fun t ht hp => hg.ownVisible t ht (hp ▸ ha.1))).trans (hg.sequential q)
  have hb : Executions code r (run T κ M₀ Live J) := by
    intro w hw
    change Allowed code T (corrOf (symbols r).toBase (run T κ M₀ Live J)) r w
    rw [show corrOf (symbols r).toBase (run T κ M₀ Live J) = κ from PaddedEcho.run_corr ..]
    have old (u : World P (signature V).EventType)
        (hu : u ∈ (unionHist M₀.history H).val) : Allowed code T κ r u := by
      have hr := hg.executions u hu
      change Allowed code T (corrOf (symbols r).toBase (run T κ M₀ Live H)) r u at hr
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
      ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩ := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨ha.1, fun v he => ?_⟩
      exact a.atom_nonproposal code (congrArg Signature.Event.sym (MaybeEvent.some.inj he))
    · exact hg.newOnly t ht htold
  refine ⟨ObservationClosure.twice J ps,
    close_good code T κ r M₀ Live Vis hstable he ps hps hown J hb ho hv hs hn,
    fun t ht => ObservationClosure.subset_twice J ps t (append_subset H p _ t ht), ?_⟩
  exact ⟨(p, .some (a.atom code), H.val),
    ObservationClosure.subset_twice J ps _ (append_mem H p _), rfl, rfl⟩

theorem fair_of_saturated (htick : Local.Hiding.TickInvariant κ)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (H : History P (signature V).EventType) (hg : Good code T κ r M₀ Live Vis ps H)
    (hsat : ∀ p a, Eligible code T κ r Live H p a → Present code H p a) :
    Fair code r (run T κ M₀ Live H) := by
  obtain ⟨J, rfl⟩ := hg.closed
  let M := run T κ M₀ Live (ObservationClosure.twice J ps)
  have hsub : (ObservationClosure.twice J ps).val ⊆ M.history.val :=
    fun t ht => mem_unionHist.mpr (Or.inr ht)
  have hl : ∀ w : World P (signature V).EventType,
      (⟪w⟫ ⊨[M] (symbols r).live) ↔ w.place ∈ ps :=
    fun w => (PaddedEcho.run_live T κ Live _ w).trans (hps w.place).symm
  have hvisible : ∀ t ∈ M.history.val, t.place ∈ ps →
      t ∈ (ObservationClosure.twice J ps).val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hg.ownVisible t ht ((hps _).mp hp)
    · exact ht
  have hs : ∀ p ∈ ps, isSequential (Event := (signature V).EventType) p M.history.val :=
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
    change Enabled code T p (view (corrOf (symbols r).toBase M) p
      (ObservationClosure.layer J ps).val) a at ha
    rw [show corrOf (symbols r).toBase M = κ from PaddedEcho.run_corr ..] at ha
    have eligible : Eligible code T κ r Live (ObservationClosure.twice J ps) p a := by
      refine ⟨hpL, ?_⟩
      change Enabled code T p (view κ p (ObservationClosure.layer (ObservationClosure.layer J ps) ps).val) a
      rwa [view_layer htick p (ObservationClosure.layer J ps) ps]
    exact present_mono hsub (hsat p a eligible)

end Completion

/-- Finite completion from any admissible prefix, with arbitrary permitted
hidden old worlds and the full original communication theory. -/
theorem completionOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M₀ : Model (signature V) P) (hb : Executions code r M₀)
    (he : Environment code.budget T κ r M₀) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M, Executions code r M ∧ Fair code r M ∧ Environment code.budget T κ r M ∧
      M.learner = M₀.learner ∧ corrOf (symbols r).toBase M = corrOf (symbols r).toBase M₀ ∧
      (∀ p h, IsLive (symbols r).toBase M p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M.history.val ∧
      ∀ w ∈ M.history.val, w ∉ M₀.history.val → w.place ∈ Live ∧
        (∀ v : V, w.event ≠ .some ⟨.propose, [v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hparticipants p, h⟩⟩
  let pairs := ps.flatMap (fun p => (actions values r).map (fun a => (p, a)))
  obtain ⟨H, hg, hsat⟩ := FiniteSaturation.exists_saturated pairs
    (Completion.Good code T κ r M₀ Live Vis ps)
    (fun H x => Present code H x.1 x.2) (fun H x => Completion.Eligible code T κ r Live H x.1 x.2)
    (Completion.initial_good code T κ r M₀ Live Vis hstable hb he ps hps hdown hown) (by
      intro H hg x _ ha _
      obtain ⟨K, hk, hsub, hp⟩ :=
        Completion.grow_good code T κ r M₀ Live Vis hstable he ps hps hown H hg x.1 x.2 ha
      exact ⟨K, hk, fun _ hy => present_mono hsub hy, hp⟩)
  have hf := Completion.fair_of_saturated code T κ r M₀ Live Vis htick ps hps hlive H hg (by
    intro p a ha
    apply hsat (p, a) _ ha
    exact List.mem_flatMap.mpr ⟨p, (hps p).mpr ha.1, List.mem_map.mpr
      ⟨a, mem_actions values hvalues r a, rfl⟩⟩)
  refine ⟨Completion.run T κ M₀ Live H, hg.executions, hf, hg.environment, he.2.1.symm,
    (PaddedEcho.run_corr T κ Live _).trans he.2.2.symm,
    fun p h => PaddedEcho.run_live T κ Live _ (p, †, h),
    fun t ht => mem_unionHist.mpr (Or.inl ht), ?_⟩
  intro w hw hwold
  have hwH : w ∈ H.val := (mem_unionHist.mp hw).elim (fun h => (hwold h).elim) id
  obtain ⟨hp, hprop⟩ := hg.newOnly w hwH hwold
  exact ⟨hp, hprop, fun u huw huold => hg.oldVisible u (H.time_subset hwH u huw) huold⟩

def protocolOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (symbols r).toBase where
  executions := Executions code r
  env := Environment code.budget T κ r
  fair := Fair code r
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
      change Allowed code N.learner (corrOf (symbols r).toBase N) r w at hr
      rw [hT, hκ] at hr
      exact hr
  propose_free := by
    intro M N hM hT hpred w v hev hiff t ht
    have hκ : corrOf (symbols r).toBase N = corrOf (symbols r).toBase M := by
      unfold corrOf
      rw [hpred]
    rcases (hiff t).mp ht with ht | rfl
    · have hr := hM t ht
      change Allowed code N.learner (corrOf (symbols r).toBase N) r t
      rwa [hT, hκ]
    · exact Or.inr (Or.inl ⟨v, hev⟩)
  fair_completion := by
    intro M hb he Live hlive
    obtain ⟨N, hN, hf, heN, hT, hκ, hl, hsub, hn⟩ := completionOfExecutionStable code T κ r hstable htick
      participants hparticipants values hvalues M hb he Live Set.univ hlive
      (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    exact ⟨N, hN, hf, heN, hT, hκ, hl, hsub,
      fun w hw hold => ⟨(hn w hw hold).1, (hn w hw hold).2.1⟩⟩

theorem hidingOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocolOfExecutionStable code T κ r hstable htick participants hparticipants values
      hvalues).HidingCompletion := by
  intro M hb he Live Vis hlive hdown hown
  obtain ⟨N, hN, hf, heN, hT, hκ, hl, hsub, hn⟩ := completionOfExecutionStable code T κ r hstable htick
    participants hparticipants values hvalues M hb he Live Vis hlive hdown hown
  exact ⟨N, hN, hf, heN, hT, hκ, hl, hsub,
    fun w hw hold => ⟨(hn w hw hold).1, (hn w hw hold).2.2⟩⟩

theorem completion (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : EnvStable code.budget T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M₀ : Model (signature V) P) (hb : Executions code r M₀)
    (he : Environment code.budget T κ r M₀) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M, Executions code r M ∧ Fair code r M ∧ Environment code.budget T κ r M ∧
      M.learner = M₀.learner ∧ corrOf (symbols r).toBase M = corrOf (symbols r).toBase M₀ ∧
      (∀ p h, IsLive (symbols r).toBase M p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M.history.val ∧
      ∀ w ∈ M.history.val, w ∉ M₀.history.val → w.place ∈ Live ∧
        (∀ v : V, w.event ≠ .some ⟨.propose, [v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis :=
  completionOfExecutionStable code T κ r (hstable.onExecutions) htick participants hparticipants values hvalues
    M₀ hb he Live Vis hlive hdown hown

def protocol (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : EnvStable code.budget T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (symbols r).toBase :=
  protocolOfExecutionStable code T κ r (hstable.onExecutions) htick participants hparticipants values hvalues

theorem hidingCompletion (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : EnvStable code.budget T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol code T κ r hstable htick participants hparticipants values hvalues).HidingCompletion :=
  hidingOfExecutionStable code T κ r (hstable.onExecutions) htick participants hparticipants values hvalues

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete
