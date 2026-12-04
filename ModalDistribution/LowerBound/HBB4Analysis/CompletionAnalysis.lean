import ModalDistribution.LowerBound.HBB4Analysis.HBB4Protocol

/-!
# Fair completion fails on a finite fuse topology

An earlier `Vote0E!` obligation can survive a later, locally permitted vote
for another value.  The side condition `UncontestedOrOutranked` is checked at
the earlier trigger, whereas `VoteNE` is checked at the eventual vote.  This
file constructs a finite prefix for which these requirements cannot both be
met by the prescribed live participant.
-/

namespace ModalDistribution.LowerBound.CompletionCounterexample

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory

private def push {P E : Type} (H : History P E) (p : P) (evt : MaybeEvent E) :
    History P E :=
  ⟨.mk ((p, evt, H.val) :: H.val.toList), hered_of_closed _
    (by
      intro t ht u hu
      rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_cons_of_mem _ (mem_toList.mpr hu)
      · exact List.mem_cons_of_mem _
          (mem_toList.mpr (H.time_subset (mem_toList.mp ht) u hu)))
    (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact H.hered
      · exact H.time_hered (mem_toList.mp ht))⟩

@[local simp] private theorem mem_push {P E : Type} {H : History P E}
    {p : P} {evt : MaybeEvent E} {t : World P E} :
    t ∈ (push H p evt).val ↔ t = (p, evt, H.val) ∨ t ∈ H.val := by
  change t ∈ (p, evt, H.val) :: H.val.toList ↔ _
  rw [List.mem_cons, mem_toList]

private theorem sequential_push {P E : Type} {H : History P E} {p q : P}
    {evt : MaybeEvent E} (h : isSequential q H.val) :
    isSequential q (push H p evt).val := by
  intro a b ha hb hpa hpb
  rcases mem_push.mp ha with rfl | ha <;>
    rcases mem_push.mp hb with rfl | hb
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl hb)
  · exact Or.inl ha
  · exact h a b ha hb hpa hpb

inductive Symbol where
  | propose | echo | vote (rank : Nat) | deliverSlow | deliverFast
  deriving DecidableEq

abbrev signature : Signature := ⟨Symbol, Unit, Fin 4⟩

def symbols : ProtocolSignature signature where
  liveSymb := ()
  correlationSymb := ()
  proposeSymb := .propose
  echoSymb := .echo
  voteSymb := Symbol.vote
  deliverSlowSymb := .deliverSlow
  deliverFastSymb := .deliverFast
  depthBound := fun _ => 1

/-- The same event and predicate vocabulary with arbitrary decision budgets. -/
def symbolsAtBudget (budget : Fin 4 → Nat) : ProtocolSignature signature :=
  { symbols with depthBound := budget }

def params : Params signature (Fin 3) where
  f := fun i => ⟨i % 3, Nat.mod_lt _ (by omega)⟩
  g := fun i => ⟨i % 4, Nat.mod_lt _ (by omega)⟩
  D := 2
  f_inj := by
    intro i j hi hj h
    have := congrArg Fin.val h
    simp only at this
    omega
  g_inj := by
    intro i j hi hj h
    have := congrArg Fin.val h
    simp only at this
    omega
  D_pos := by omega

theorem distinct_symbols : DistinctSymbols symbols := by
  constructor <;> simp [symbols]

private abbrev W := World (Fin 3) signature.EventType
private abbrev H := History (Fin 3) signature.EventType
private def atom (s : Symbol) (args : List (Fin 4)) : MaybeEvent signature.EventType :=
  .some ⟨s, args⟩

-- The value-0 branch: the hub and fuse 1 echo 0; fuse 1 votes for L1 and L.
private def h0 : H := emptyHist
private def a0 : W := (0, atom .propose [0], h0.val)
private def h1 : H := push h0 0 (atom .propose [0])
private def a1 : W := (0, atom .echo [0], h1.val)
private def h2 : H := push h1 0 (atom .echo [0])
private def a2 : W := (1, atom .echo [0], h2.val)
private def h3 : H := push h2 1 (atom .echo [0])
private def a3 : W := (1, atom (.vote 0) [1, 0], h3.val)
private def h4 : H := push h3 1 (atom (.vote 0) [1, 0])
private def a4 : W := (1, atom (.vote 0) [0, 0], h4.val)
private def h5 : H := push h4 1 (atom (.vote 0) [0, 0])

-- The value-1 branch: both fuses echo 1, then fuse 2 observes their certificate.
private def b0 : W := (2, atom .propose [1], h0.val)
private def k1 : H := push h0 2 (atom .propose [1])
private def b1 : W := (1, atom .echo [1], k1.val)
private def k2 : H := push k1 1 (atom .echo [1])
private def b2 : W := (2, atom .echo [1], k2.val)
private def k3 : H := push k2 2 (atom .echo [1])
private def trigger : W := (2, †, k3.val)
private def k4 : H := push k3 2 †

-- Fuse 2 next copies the hidden value-0 vote for L, exposing fuse 1's fork.
private def joined : H := unionHist h5 k4
private def later : W := (2, atom (.vote 0) [0, 0], joined.val)
private def history : H := push joined 2 (atom (.vote 0) [0, 0])

def model : Model signature (Fin 3) := params.mkModel symbols.toBase history ∅

@[local simp] private theorem mem_h0 (t : W) : t ∉ h0.val := mem_emptyHist t
@[local simp] private theorem mem_h1 (t : W) : t ∈ h1.val ↔ t = a0 := by
  simp [h1, a0]
@[local simp] private theorem mem_h2 (t : W) : t ∈ h2.val ↔ t = a1 ∨ t = a0 := by
  simp [h2, a1]
@[local simp] private theorem mem_h3 (t : W) : t ∈ h3.val ↔ t = a2 ∨ t = a1 ∨ t = a0 := by
  simp [h3, a2]
@[local simp] private theorem mem_h4 (t : W) :
    t ∈ h4.val ↔ t = a3 ∨ t = a2 ∨ t = a1 ∨ t = a0 := by
  simp [h4, a3]
@[local simp] private theorem mem_h5 (t : W) :
    t ∈ h5.val ↔ t = a4 ∨ t = a3 ∨ t = a2 ∨ t = a1 ∨ t = a0 := by
  simp [h5, a4]
@[local simp] private theorem mem_k1 (t : W) : t ∈ k1.val ↔ t = b0 := by
  simp [k1, b0]
@[local simp] private theorem mem_k2 (t : W) : t ∈ k2.val ↔ t = b1 ∨ t = b0 := by
  simp [k2, b1]
@[local simp] private theorem mem_k3 (t : W) : t ∈ k3.val ↔ t = b2 ∨ t = b1 ∨ t = b0 := by
  simp [k3, b2]
@[local simp] private theorem mem_k4 (t : W) :
    t ∈ k4.val ↔ t = trigger ∨ t = b2 ∨ t = b1 ∨ t = b0 := by
  simp [k4, trigger]
@[local simp] private theorem mem_joined (t : W) :
    t ∈ joined.val ↔ t ∈ h5.val ∨ t ∈ k4.val := mem_unionHist
@[local simp] private theorem mem_history (t : W) :
    t ∈ model.history.val ↔ t = later ∨ t ∈ h5.val ∨ t ∈ k4.val := by
  change t ∈ history.val ↔ _
  simp [history, later]

private theorem branch_sequential (p : Fin 3) :
    isSequential p h5.val ∧ isSequential p k4.val := by
  have he : isSequential p h0.val := by intro a b ha; exact False.elim (mem_h0 a ha)
  constructor
  · exact sequential_push (sequential_push (sequential_push (sequential_push (sequential_push he))))
  · exact sequential_push (sequential_push (sequential_push (sequential_push he)))

private theorem hub_sequential : isSequential (0 : Fin 3) model.history.val := by
  apply sequential_push
  apply isSequential_of_events_in (H' := h5.val)
  · intro t ht hp
    rcases mem_joined t |>.mp ht with h | h
    · exact h
    · simp only [mem_k4] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        simp [trigger, b2, b1, b0] at hp
  · exact (branch_sequential 0).1

private theorem live_sequential : isSequential (2 : Fin 3) model.history.val := by
  apply sequential_push
  apply isSequential_of_events_in (H' := k4.val)
  · intro t ht hp
    rcases mem_joined t |>.mp ht with h | h
    · simp only [mem_h5] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        simp [a4, a3, a2, a1, a0] at hp
    · exact h
  · exact (branch_sequential 2).2

private theorem topology : model.learner = params.T := rfl
private theorem correlation : corrOf symbols.toBase model = params.κ := params.mkModel_corrOf _ _

private theorem environment : Env symbols model := by
  have hE : EnvOK symbols.toBase model := by
    apply params.envOK_of topology correlation
    intro t ht
    have hs : isSequential (0 : Fin 3) t ∧ isSequential (2 : Fin 3) t := by
      rcases (PreHistory.happensBeforeEq_iff _ _).mp ht with h | rfl
      · exact ⟨History.sequentiality_of_predecessor h hub_sequential,
          History.sequentiality_of_predecessor h live_sequential⟩
      · exact ⟨hub_sequential, live_sequential⟩
    exact ⟨hs.1, 2, by simp [Params.isFuse, params], hs.2⟩
  exact env_of_budget symbols (B := 1) (by intro l; exact Nat.le_refl _)
    model hE (params.coherent correlation)
    (params.depthLE_of_envOK topology correlation hE)

private theorem echo_cases {w : W} {v : Fin 4}
    (h : ⟪w⟫ ⊨[model] symbols.echo v) :
    (w = a1 ∧ v = 0) ∨ (w = a2 ∧ v = 0) ∨
      (w = b1 ∧ v = 1) ∨ (w = b2 ∧ v = 1) := by
  obtain ⟨he, hm⟩ := ofEvent_iff.mp h
  simp only [mem_history, mem_h5, mem_k4] at hm
  rcases hm with rfl | (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp [symbols, atom, later, a4, a3, a2, a1, a0, trigger, b2, b1, b0] at he ⊢ <;>
    simp_all

private theorem vote_cases {w : W} {l v : Fin 4} {n : Nat}
    (h : ⟪w⟫ ⊨[model] symbols.vote l v n) :
    v = 0 ∧ n = 0 ∧
      ((w = a3 ∧ l = 1) ∨ (w = a4 ∧ l = 0) ∨ (w = later ∧ l = 0)) := by
  obtain ⟨he, hm⟩ := ofEvent_iff.mp h
  simp only [mem_history, mem_h5, mem_k4] at hm
  rcases hm with rfl | (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp [symbols, atom, later, a4, a3, a2, a1, a0, trigger, b2, b1, b0] at he ⊢ <;>
    simp_all <;> omega

private theorem no_delivery {w : W} {l v : Fin 4} :
    ¬ (⟪w⟫ ⊨[model] symbols.deliverSlow l v) ∧
    ¬ (⟪w⟫ ⊨[model] symbols.deliverFast l v) := by
  constructor <;> intro h <;> obtain ⟨he, hm⟩ := ofEvent_iff.mp h <;>
    simp only [mem_history, mem_h5, mem_k4] at hm <;>
    rcases hm with rfl | (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp [symbols, atom, later, a4, a3, a2, a1, a0, trigger, b2, b1, b0] at he

private theorem backward : BackwardRules model symbols where
  echo? := by
    intro w hw v hs
    apply (observed_iff hw _).mpr
    rcases echo_cases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a0, by simp [a1], rfl⟩
    · exact ⟨a0, by simp [a2], rfl⟩
    · exact ⟨b0, by simp [b1], rfl⟩
    · exact ⟨b0, by simp [b2], rfl⟩
  vote0? := by
    intro w hw l v hs
    obtain ⟨rfl, _, hc⟩ := vote_cases hs
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      apply (cert_iff hw _ _).mpr
      refine ⟨params.base 1, (fun _ hp => hp), ?_⟩
      intro p hp
      have hp' : p = 1 ∨ p = 0 :=
        (params.mem_base_fuse (i := 1) (by simp [Params.isFuse, params])).mp hp
      rcases hp' with rfl | rfl
      · exact ⟨a2, by simp [a3], rfl, rfl⟩
      · exact ⟨a1, by simp [a3], rfl, rfl⟩
    · right
      refine ⟨1, 0, ?_, (observed_iff hw _).mpr ⟨a3, by simp [a4], rfl⟩⟩
      apply (params.correlated_iff correlation _ _ _).mpr
      refine Or.inr ⟨Or.inl rfl, Or.inr ⟨1, by simp [Params.isFuse, params], rfl, ?_⟩⟩
      exact Params.isSequential_mono (fun t ht => mem_h5 t |>.mpr (Or.inr ((mem_h4 t).mp ht)))
        (branch_sequential 1).1
    · right
      refine ⟨0, 0, ?_, (observed_iff hw _).mpr ⟨a4, by simp [later], rfl⟩⟩
      exact (params.correlated_iff correlation _ _ _).mpr (Or.inl rfl)
  voteN? := by
    intro w _ l v n hs
    have hn := (vote_cases hs).2.1
    omega
  deliverSlow? := by intro w _ l v hs; exact False.elim (no_delivery.1 hs)
  deliverFast? := by intro w _ l v hs; exact False.elim (no_delivery.2 hs)
  echoNE := by
    intro w hw v u hs hpast
    obtain ⟨t, ht, htp, he⟩ := (past_iff hw _).mp hpast
    rcases echo_cases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [a1, a2, b1, b2] at ht
    · subst t; simp [a0, atom, symbols] at he
    · rcases ht with rfl | rfl
      · simp [a2] at htp
      · simp [a0, atom, symbols] at he
    · subst t; simp [b0, atom, symbols] at he
    · rcases ht with rfl | rfl
      · simp [b2] at htp
      · simp [b0, atom, symbols] at he
  voteNE := by
    intro w _ l b v u n hs hpast _ hne
    obtain ⟨t, _, _, ht⟩ := (Sat.past model w _).mp hpast
    exact False.elim (hne ((vote_cases ht).1.trans (vote_cases hs).1.symm))

private theorem backward_at_budget (budget : Fin 4 → Nat) :
    BackwardRules model (symbolsAtBudget budget) where
  echo? := backward.echo?
  vote0? := backward.vote0?
  voteN? := backward.voteN?
  deliverSlow? := by intro w _ l v hs; exact False.elim (no_delivery.1 hs)
  deliverFast? := backward.deliverFast?
  echoNE := backward.echoNE
  voteNE := backward.voteNE

private theorem environment_at_budget (budget : Fin 4 → Nat)
    (hbudget : ∀ l, 1 ≤ budget l) : Env (symbolsAtBudget budget) model :=
  ⟨{
    depthBound_dominates := fun l =>
      Nat.le_trans (environment.1.depthBound_dominates l) (hbudget l)
    correlationSeq := environment.1.correlationSeq
    correlationSymm := environment.1.correlationSymm
    correlationTrans := environment.1.correlationTrans
    correlationPast := environment.1.correlationPast }, environment.2⟩

private theorem trigger_no_votes (N : Model signature (Fin 3)) (l v : Fin 4) (n : Nat) :
    ¬ ObservedAt N trigger (symbols.vote l v n) := by
  rintro ⟨t, ht, hs⟩
  have he := (ofEvent_iff.mp hs).1
  have ht' : t = b2 ∨ t = b1 ∨ t = b0 := (mem_k3 t).mp ht
  rcases ht' with rfl | rfl | rfl <;>
    simp [b2, b1, b0, atom, symbols] at he

private theorem trigger_uoo (N : Model signature (Fin 3)) :
    UncontestedOrOutranked N symbols trigger 0 1 := by
  intro b u n _ _ ho
  exact False.elim (trigger_no_votes N b u n ho)

private theorem main_base (p : Fin 3) : p ∈ params.base 0 ↔ p = 1 ∨ p = 2 := by
  constructor
  · intro hp
    obtain ⟨i, hi, hpi⟩ := params.mem_Q.mp hp
    have hi' : i = 1 ∨ i = 2 := by
      have := hi.1
      have : i ≤ 2 := hi.2
      omega
    rcases hi' with rfl | rfl
    · exact Or.inl hpi
    · exact Or.inr hpi
  · rintro (rfl | rfl)
    · exact params.mem_Q.mpr ⟨1, by simp [Params.isFuse, params], rfl⟩
    · exact params.mem_Q.mpr ⟨2, by simp [Params.isFuse, params], rfl⟩

private theorem trigger_certificate {N : Model signature (Fin 3)}
    (hT : N.learner = model.learner) (hsub : model.history.val ⊆ N.history.val) :
    ⟪trigger⟫ ⊨[N] symbols.echoCertificate 0 1 := by
  have ht : trigger ∈ N.history.val := hsub _ (by simp)
  apply (cert_iff (N.time_le_of_mem ht) _ _).mpr
  refine ⟨params.base 0, ?_, ?_⟩
  · rw [hT]; exact fun _ hp => hp
  · intro p hp
    rcases (main_base p).mp hp with rfl | rfl
    · exact ⟨b1, by simp [trigger], rfl, rfl⟩
    · exact ⟨b2, by simp [trigger], rfl, rfl⟩

private theorem original_no_vote_one {w : W} (hw : w ∈ model.history.val)
    (l : Fin 4) (n : Nat) :
    w.event ≠ .some ⟨symbols.voteSymb n, [l, 1]⟩ := by
  intro he
  have h : ⟪w⟫ ⊨[model] symbols.vote l 1 n := ofEvent_iff.mpr ⟨he, hw⟩
  have := (vote_cases h).1
  contradiction

private theorem no_positive_vote_one {budget : Fin 4 → Nat} {N : Model signature (Fin 3)}
    (hN : BackwardRules N (symbolsAtBudget budget)) (hT : N.learner = model.learner)
    (hnew : ∀ w ∈ N.history.val, w ∉ model.history.val → w.place = 2)
    {w : W} {l : Fin 4} {n : Nat} (hn : 0 < n)
    (hs : ⟪w⟫ ⊨[N] symbols.vote l 1 n) : False := by
  cases n with
  | zero => omega
  | succ n =>
    have hw : w ∈ N.history.val := (ofEvent_iff.mp hs).2
    have hcert := hN.voteN? (N.time_le_of_mem hw) hs
    obtain ⟨Q, hQ, hvotes⟩ := (cert_iff (N.time_le_of_mem hw) l _).mp hcert
    have frozen : ∃ p ∈ params.base l, p ≠ (2 : Fin 3) := by
      by_cases hl : l = 0
      · subst l
        exact ⟨1, (main_base 1).mpr (Or.inl rfl), by decide⟩
      · exact ⟨0, Or.inl ⟨hl, rfl⟩, by decide⟩
    obtain ⟨p, hp, hpne⟩ := frozen
    rw [hT] at hQ
    obtain ⟨e, he, hep, hevent⟩ := hvotes p (hQ p hp)
    have heN : e ∈ N.history.val := N.history.time_subset hw e he
    by_cases heM : e ∈ model.history.val
    · exact original_no_vote_one heM l n hevent
    · exact hpne (hep.symm.trans (hnew e heN heM))

/-- The displayed prefix has no fair extension in which only fuse 2 acts
further and fuse 2 is live. This excludes stronger completion requirements as
well, including any requirement to hide additional events. -/
theorem no_fair_extension {budget : Fin 4 → Nat} {N : Model signature (Fin 3)}
    (hN : BackwardRules N (symbolsAtBudget budget))
    (hfair : Fair (symbolsAtBudget budget) N)
    (hT : N.learner = model.learner) (hκ : corrOf symbols.toBase N = params.κ)
    (hlive : ∀ h, IsLive symbols.toBase N (2 : Fin 3) h)
    (hsub : model.history.val ⊆ N.history.val)
    (hnew : ∀ w ∈ N.history.val, w ∉ model.history.val → w.place = 2) : False := by
  have htM : trigger ∈ model.history.val := by simp
  have hwM : later ∈ model.history.val := by simp
  have htN : trigger ∈ N.history.val := hsub trigger htM
  have hwN : later ∈ N.history.val := hsub later hwM
  have htLive : ⟪trigger⟫ ⊨[N] symbols.live :=
    hlive trigger.time
  have forced := hfair.2.vote0E! htN htLive (trigger_uoo N) (trigger_certificate hT hsub)
  obtain ⟨e, he, hep, hev⟩ := (Sat.sometime N trigger _).mp forced
  have heNew : e ∉ model.history.val := fun heM =>
    original_no_vote_one heM 0 0 (ofEvent_iff.mp hev).1
  have hLive : IsLive symbols.toBase N (2 : Fin 3) N.history.val :=
    hlive N.history.val
  have hseq : isSequential (2 : Fin 3) N.history.val := by
    have hax := thyLive_liveSeq hfair.1 (t := (2, †, N.history.val))
      (PreHistory.happensBeforeEq_refl _)
    exact (Sat.seq N _).mp (Sat.imp_elim N _ hax hLive)
  have hwe : later ≪ e := by
    rcases hseq later e hwN he rfl hep with h | h | h
    · exact h
    · exact False.elim (heNew (model.history.time_subset hwM e h))
    · exact False.elim (heNew (h ▸ hwM))
  have hpast : ⟪e⟫ ⊨[N] ↓ᶠ (symbols.vote 0 0 0) :=
    (Sat.past N e _).mpr ⟨later, hwe, hep.symm, ofEvent_iff.mpr ⟨rfl, hwN⟩⟩
  have hself : Correlated N symbols.correlationSymb e (0 : Fin 4) 0 :=
    (params.correlated_iff hκ _ _ _).mpr (Or.inl rfl)
  obtain ⟨c, m, hm, _, hobs⟩ := hN.voteNE (N.time_le_of_mem he) hev hpast hself (by decide)
  obtain ⟨z, _, hz⟩ := observedAt_iff.mpr hobs
  exact no_positive_vote_one hN hT hnew hm hz

/-- On the displayed finite fuse topology, raising the decision budgets does
not repair fair completion: every budget assignment at least one fails. -/
theorem not_completion_of_budget (budget : Fin 4 → Nat)
    (hbudget : ∀ l, 1 ≤ budget l) :
    ¬ Completion (symbolsAtBudget budget) params.T params.κ := by
  intro hc
  let Live : Set (Fin 3) := fun p => p = 2
  obtain ⟨N, hN, hfair, _, hT, hκ, hlive, hsub, hnew⟩ :=
    hc model (backward_at_budget budget) (environment_at_budget budget hbudget)
      topology correlation Live
      (by intro p hp; rw [show p = 2 from hp]; exact live_sequential)
  exact no_fair_extension hN hfair hT (hκ.trans correlation)
    (fun h => (hlive 2 h).mpr rfl) hsub (fun w hw hn => (hnew w hw hn).1)

/-- A finite fuse topology with three participants, four learners/values, and
budget one does not satisfy the existing fair-completion property. All protocol
event symbols in this example are distinct, including the vote ranks. -/
theorem not_completion : ¬ Completion symbols params.T params.κ :=
  not_completion_of_budget (fun _ => 1) (fun _ => Nat.le_refl _)

/-! ## The capped driver candidate

The same prefix uses only rank zero and quorum members, with no hub vote.
It therefore also meets the driver's stricter backward permissions at `D = 2`.
Its historical echo-certificate obligation cannot be discharged by a live
sequential fuse when all higher vote ranks are forbidden.
-/

theorem driver_prefix_backward : BackwardRules model (symbolsAtBudget (fun _ => 0)) :=
  backward_at_budget _

theorem driver_prefix_environment : Env symbols model ∧ model.learner = params.T ∧
    corrOf symbols.toBase model = params.κ ∧ isSequential (2 : Fin 3) model.history.val :=
  ⟨environment, topology, correlation, live_sequential⟩

theorem driver_prefix_voters {w : World (Fin 3) signature.EventType} {l v : Fin 4} {n : Nat}
    (h : ⟪w⟫ ⊨[model] symbols.vote l v n) :
    n = 0 ∧ w.place ∈ params.base l ∧ w.place ≠ (0 : Fin 3) := by
  obtain ⟨_, hn, hc⟩ := vote_cases h
  refine ⟨hn, ?_, ?_⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (params.mem_base_fuse (i := 1) (by simp [Params.isFuse, params])).mpr (Or.inl rfl)
    · exact (main_base _).mpr (Or.inl rfl)
    · exact (main_base _).mpr (Or.inr rfl)
  · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem driver_prefix_events (Pr : MaybeEvent signature.EventType → Prop)
    (hnull : Pr †) (hprop : ∀ v, Pr (.some ⟨symbols.proposeSymb, [v]⟩))
    (hecho : ∀ v, Pr (.some ⟨symbols.echoSymb, [v]⟩))
    (hvote : ∀ l v, Pr (.some ⟨symbols.voteSymb 0, [l, v]⟩)) :
    ∀ w ∈ model.history.val, Pr w.event := by
  intro w hw
  simp only [mem_history, mem_h5, mem_k4] at hw
  rcases hw with rfl | (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact hvote 0 0
  · exact hvote 0 0
  · exact hvote 1 0
  · exact hecho 0
  · exact hecho 0
  · exact hprop 0
  · exact hnull
  · exact hecho 1
  · exact hecho 1
  · exact hprop 1

theorem driver_prefix_trigger :
    ∃ t ∈ model.history.val, t.place = (2 : Fin 3) ∧
      ∀ N : Model signature (Fin 3), N.learner = model.learner →
        model.history.val ⊆ N.history.val →
        (⟪t⟫ ⊨[N] symbols.echoCertificate 0 1) ∧
        UncontestedOrOutranked N symbols t 0 1 ∧
        ∀ b u n, ¬ (⟪t⟫ ⊨[N] ↓ᶠ (symbols.vote b u n)) := by
  refine ⟨trigger, by simp, rfl, ?_⟩
  intro N hT hsub
  refine ⟨trigger_certificate hT hsub, trigger_uoo N, ?_⟩
  intro b u n h
  obtain ⟨e, he, _, hE⟩ := (Sat.past ..).mp h
  exact trigger_no_votes N b u n ⟨e, he, hE⟩

/-- The driver's historical zero-rank obligation is incompatible with every
rank-capped extension preserving fuse 2's sequentiality. This uses no fairness
model-checking assumption and places no restriction on the other new actors. -/
theorem driver_no_rank_zero_extension {N : Model signature (Fin 3)}
    (hN : BackwardRules N (symbolsAtBudget (fun _ => 0)))
    (hκ : corrOf symbols.toBase N = params.κ)
    (hsub : model.history.val ⊆ N.history.val)
    (hseq : isSequential (2 : Fin 3) N.history.val)
    (hcap : ∀ {w : World (Fin 3) signature.EventType} {l v : Fin 4} {n : Nat},
      (⟪w⟫ ⊨[N] symbols.vote l v n) → n = 0)
    (hforced : OccursAt N (2 : Fin 3) (symbols.vote 0 1 0)) : False := by
  have hwM : later ∈ model.history.val := by simp
  have hwN : later ∈ N.history.val := hsub later hwM
  obtain ⟨e, he, hep, hev⟩ := hforced
  have heNew : e ∉ model.history.val := fun heM =>
    original_no_vote_one heM 0 0 (ofEvent_iff.mp hev).1
  have hwe : later ≪ e := by
    rcases hseq later e hwN he rfl hep with h | h | h
    · exact h
    · exact False.elim (heNew (model.history.time_subset hwM e h))
    · exact False.elim (heNew (h ▸ hwM))
  have hpast : ⟪e⟫ ⊨[N] ↓ᶠ (symbols.vote 0 0 0) :=
    (Sat.past N e _).mpr ⟨later, hwe, hep.symm, ofEvent_iff.mpr ⟨rfl, hwN⟩⟩
  have hself : Correlated N symbols.correlationSymb e (0 : Fin 4) 0 :=
    (params.correlated_iff hκ _ _ _).mpr (Or.inl rfl)
  obtain ⟨c, m, hm, _, hobs⟩ := hN.voteNE (N.time_le_of_mem he) hev hpast hself (by decide)
  obtain ⟨z, _, hz⟩ := observedAt_iff.mpr hobs
  have hm0 := hcap hz
  omega

/-- info: 'ModalDistribution.LowerBound.CompletionCounterexample.not_completion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_completion

end ModalDistribution.LowerBound.CompletionCounterexample
