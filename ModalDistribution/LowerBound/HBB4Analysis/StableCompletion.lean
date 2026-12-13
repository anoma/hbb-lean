import ModalDistribution.LowerBound.HBB4Analysis.StableFairness
import ModalDistribution.LowerBound.HBB4Analysis.BudgetDepth
import ModalDistribution.LowerBound.FiniteHistories.ObservationClosure

/-!
# Finite extension steps for stable HBB4 fairness

The constructors in this file preserve an arbitrary valid finite prefix. They
add only protocol events by the designated live participants, and preserve the
sequentiality status of every participant. Null observation layers close each
extension under the restricted knowledge axioms.
-/

namespace ModalDistribution.LowerBound.HBB4.Stable.Construction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- The finite set of event types that completion may add. -/
inductive Action (V : Type) (B : Nat) where
  | echo (v : V)
  | vote (l v : V) (n : Fin (B + 1))
  | slow (l v : V)
  | fast (l v : V)

def Action.atom {B : Nat} : Action V B → (signature V).EventType
  | .echo v => ⟨.echo, [v]⟩
  | .vote l v n => ⟨.vote n.val, [l, v]⟩
  | .slow l v => ⟨.deliverSlow, [l, v]⟩
  | .fast l v => ⟨.deliverFast, [l, v]⟩

def Present {B : Nat} (H : History P (signature V).EventType) (p : P) (a : Action V B) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w.event = .some a.atom

def run (π : Params (signature V) P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) : Model (signature V) P :=
  π.mkModel (symbols B).toBase H Live

def VotePrerequisite (M : Model (signature V) P) (B : Nat) (p : P) (l v : V) (n : Nat) : Prop :=
  (n = 0 ∧ ((⟪finalWorld M p⟫ ⊨[M] (symbols B).echoCertificate l v) ∨
    ∃ s, Correlated M (symbols B).correlationSymb (finalWorld M p) l s ∧
      ObservedAt M (finalWorld M p) ((symbols B).vote s v B))) ∨
  ∃ k, n = k + 1 ∧ (⟪finalWorld M p⟫ ⊨[M] (symbols B).voteCertificate l v k)

/-- A missing action can be appended above the entire current history when its
backward prerequisites hold there. Echoes are added only for participants that
have never echoed. Voting uses the stable, final-world `UoO` guard. -/
def Eligible (π : Params (signature V) P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) (p : P) (a : Action V B) : Prop :=
  p ∈ Live ∧
    match a with
    | .echo v => ObservedAt (run π B Live H) (finalWorld (run π B Live H) p) ((symbols B).propose v) ∧
        ∀ u, ¬ OccursAt (run π B Live H) p ((symbols B).echo u)
    | .vote l v n =>
        UncontestedOrOutranked (run π B Live H) (symbols B)
          (finalWorld (run π B Live H) p) l v ∧
        VotePrerequisite (run π B Live H) B p l v n.val
    | .slow l v =>
        ⟪finalWorld (run π B Live H) p⟫ ⊨[run π B Live H] (symbols B).voteCertificate l v B
    | .fast _ v =>
        ⟪finalWorld (run π B Live H) p⟫ ⊨[run π B Live H] (symbols B).seqEchoes v

/-- Extensions considered by the finite saturation argument. -/
structure Good (π : Params (signature V) P) (B : Nat)
    (M₀ : Model (signature V) P) (Live : Set P) (H : History P (signature V).EventType) : Prop where
  backward : BackwardRules (run π B Live H) (symbols B)
  environment : Env (symbols B) (run π B Live H)
  thyLive : Theory.Valid (M := run π B Live H) (ThyLive (symbols B).liveSymb)
  subset : M₀.history.val ⊆ H.val
  sequential : ∀ p, isSequential (Event := (signature V).EventType) p H.val ↔
    isSequential (Event := (signature V).EventType) p M₀.history.val
  newOnly : ∀ w ∈ H.val, w ∉ M₀.history.val →
    w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨(symbols B).proposeSymb, [v]⟩

section Histories

variable {E : Type}

def append (H : History P E) (p : P) (e : MaybeEvent E) : History P E :=
  ⟨.mk ((p, e, H.val) :: H.val.toList), by
    apply hered_of_closed
    · intro t ht u hu
      rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_cons_of_mem _ (mem_toList.mpr hu)
      · exact List.mem_cons_of_mem _ (mem_toList.mpr (H.time_subset (mem_toList.mp ht) u hu))
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact H.hered
      · exact H.time_hered (mem_toList.mp ht)⟩

omit [Nonempty P] in
theorem mem_append {H : History P E} {p : P} {e : MaybeEvent E} {t : World P E} :
    t ∈ (append H p e).val ↔ t = (p, e, H.val) ∨ t ∈ H.val := by
  change t ∈ (p, e, H.val) :: H.val.toList ↔ _
  rw [List.mem_cons, mem_toList]

omit [Nonempty P] in
theorem append_subset (H : History P E) (p : P) (e : MaybeEvent E) :
    H.val ⊆ (append H p e).val := fun _ ht => mem_append.mpr (Or.inr ht)

omit [Nonempty P] in
theorem append_mem (H : History P E) (p : P) (e : MaybeEvent E) :
    (p, e, H.val) ∈ (append H p e).val := mem_append.mpr (Or.inl rfl)

omit [Nonempty P] in
theorem append_sequential_iff {H : History P E} {p q : P} {e : MaybeEvent E} :
    isSequential (Event := E) q (append H p e).val ↔ isSequential (Event := E) q H.val := by
  constructor
  · intro hs t u ht hu htp hup
    exact hs t u (append_subset H p e t ht) (append_subset H p e u hu) htp hup
  · intro hs t u ht hu htp hup
    rcases mem_append.mp ht with rfl | ht
    · rcases mem_append.mp hu with rfl | hu
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl hu)
    · rcases mem_append.mp hu with rfl | hu
      · exact Or.inl ht
      · exact hs t u ht hu htp hup

end Histories

variable (π : Params (signature V) P) (B : Nat) (Live : Set P)

theorem distinct_symbols : DistinctSymbols (symbols (V := V) B) := by
  constructor <;> intros <;> simp [symbols]

theorem run_live (H : History P (signature V).EventType) (w : World P (signature V).EventType) :
    (⟪w⟫ ⊨[run π B Live H] (symbols B).live) ↔ w.place ∈ Live :=
  π.mkModel_isLive H Live w.place w.time

theorem run_correlation (H : History P (signature V).EventType) :
    corrOf (symbols B).toBase (run π B Live H) = π.κ := π.mkModel_corrOf H Live

/-- Preserving final sequentiality is sufficient to preserve the fuse
environment; its budget bound is `D - 1`. -/
theorem environment_of_final (hD : π.D = B + 1) (M₀ : Model (signature V) P)
    (he : Env (symbols B) M₀) (hT : M₀.learner = π.T)
    (hκ : corrOf (symbols B).toBase M₀ = π.κ)
    (H : History P (signature V).EventType)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p M₀.history.val →
      isSequential (Event := (signature V).EventType) p H.val) :
    Env (symbols B) (run π B Live H) := by
  obtain ⟨hhub, i, hi, hfuse⟩ := π.envOKAt_of_envOK hT hκ he.1.correlationSeq
    (PreHistory.happensBeforeEq_refl _)
  have hs : ∀ h : PreHistory P (signature V).EventType,
      h ⪯ H.val → π.EnvOKAt h := by
    intro h hh
    have hpast : ∀ p, isSequential (Event := (signature V).EventType) p H.val →
        isSequential (Event := (signature V).EventType) p h := by
      intro p hp
      rcases (PreHistory.happensBeforeEq_iff _ _).mp hh with hh | hh
      · exact History.sequentiality_of_predecessor (H := H) hh hp
      · rw [hh]; exact hp
    exact ⟨hpast _ (hseq _ hhub), i, hi, hpast _ (hseq _ hfuse)⟩
  have henv : EnvOK (symbols B).toBase (run π B Live H) :=
    π.envOK_of rfl (run_correlation π B Live H) hs
  apply env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) (run π B Live H)
    henv (π.coherent (run_correlation π B Live H))
  intro l
  have hd := π.depthLE_of_envOK rfl (run_correlation π B Live H) henv l
  rw [hD] at hd
  simpa using hd

/-- Reinterpreting only topology/correlation-identical models preserves every
local backward rule. -/
theorem run_backward (M₀ : Model (signature V) P)
    (hb : BackwardRules M₀ (symbols B)) (hT : M₀.learner = π.T)
    (hκ : corrOf (symbols B).toBase M₀ = π.κ) :
    BackwardRules (run π B Live M₀.history) (symbols B) := by
  apply backwardRules_of_cover (distinct_symbols B)
  intro w hw E _ _
  exact ⟨M₀, hb, hT, hκ.trans (run_correlation π B Live M₀.history).symm, hw⟩

theorem twice_backward (H : History P (signature V).EventType) (ps : List P)
    (hb : BackwardRules (run π B Live H) (symbols B)) :
    BackwardRules (run π B Live (ObservationClosure.twice H ps)) (symbols B) := by
  apply backwardRules_of_cover (distinct_symbols B)
  intro w hw E he _
  exact ⟨run π B Live H, hb, rfl, rfl, ObservationClosure.twice_atom_original hw he⟩

/-- Closing a valid extension under the two null observation layers supplies
`ThyLive` without changing any event prerequisite or sequentiality status. -/
theorem close_good (hD : π.D = B + 1) (M₀ : Model (signature V) P)
    (H : History P (signature V).EventType) (ps : List P)
    (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hb : BackwardRules (run π B Live H) (symbols B))
    (he : Env (symbols B) (run π B Live H))
    (hsub : M₀.history.val ⊆ H.val)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p H.val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hnew : ∀ w ∈ H.val, w ∉ M₀.history.val →
      w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨(symbols B).proposeSymb, [v]⟩)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p H.val) :
    Good π B M₀ Live (ObservationClosure.twice H ps) where
  backward := twice_backward π B Live H ps hb
  environment := environment_of_final π B Live hD (run π B Live H) he rfl
    (run_correlation π B Live H) _ (fun _ hp => ObservationClosure.sequential_twice_iff.mpr hp)
  thyLive := ObservationClosure.thyLive rfl
    (fun w => (run_live π B Live _ w).trans (hps w.place).symm)
    (fun p hp => hlive p ((hps p).mp hp))
  subset := fun t ht => ObservationClosure.subset_twice H ps t (hsub t ht)
  sequential := fun p => ObservationClosure.sequential_twice_iff.trans (hseq p)
  newOnly := by
    intro w hw hnot
    by_cases hold : w ∈ H.val
    · exact hnew w hold hnot
    · obtain ⟨hp, he⟩ := ObservationClosure.twice_new hw hold
      exact ⟨(hps w.place).mp hp, fun v hh => by rw [he] at hh; cases hh⟩

/-- Every valid prefix has a good extension before any saturation step. -/
theorem initial_good (hD : π.D = B + 1) (M₀ : Model (signature V) P)
    (hb : BackwardRules M₀ (symbols B)) (he : Env (symbols B) M₀)
    (hT : M₀.learner = π.T) (hκ : corrOf (symbols B).toBase M₀ = π.κ)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live) :
    Good π B M₀ Live (ObservationClosure.twice M₀.history ps) := by
  apply close_good π B Live hD M₀ M₀.history ps hps
    (run_backward π B Live M₀ hb hT hκ)
    (environment_of_final π B Live hD M₀ he hT hκ M₀.history (fun _ hp => hp))
    (fun _ ht => ht) (fun _ => Iff.rfl)
  · intro w hw hn; exact (hn hw).elim
  · exact hlive

section LocalRules

variable {S : Signature} {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

/-- The backward constraints expressed entirely through the event label,
predecessor labels, topology, and correlation function. -/
structure LocalRules (σ : ThyHBB4C.ProtocolSignature S) (T : Topology S P)
    (κ : Correlation S P) (w : World P S.EventType) : Prop where
  echo : ∀ v, w.event = .some ⟨σ.echoSymb, [v]⟩ →
    ∃ t ∈ w.time, t.event = .some ⟨σ.proposeSymb, [v]⟩
  voteZero : ∀ l v, w.event = .some ⟨σ.voteSymb 0, [l, v]⟩ →
    HasCert T l w ⟨σ.echoSymb, [v]⟩ ∨
      ∃ s m, κ w.place w.time l s ∧ ∃ t ∈ w.time, t.event = .some ⟨σ.voteSymb m, [s, v]⟩
  voteSucc : ∀ l v n, w.event = .some ⟨σ.voteSymb (n + 1), [l, v]⟩ →
    HasCert T l w ⟨σ.voteSymb n, [l, v]⟩
  slow : ∀ l v, w.event = .some ⟨σ.deliverSlowSymb, [l, v]⟩ →
    HasCert T l w ⟨σ.voteSymb (σ.depthBound l), [l, v]⟩
  fast : ∀ l v, w.event = .some ⟨σ.deliverFastSymb, [l, v]⟩ →
    ∀ q, isSequential (Event := S.EventType) q w.time →
      ∃ t ∈ w.time, t.place = q ∧ t.event = .some ⟨σ.echoSymb, [v]⟩
  echoNE : ∀ v u, w.event = .some ⟨σ.echoSymb, [v]⟩ →
    (∃ t ∈ w.time, t.place = w.place ∧ t.event = .some ⟨σ.echoSymb, [u]⟩) → v = u
  voteNE : ∀ l b v u n, w.event = .some ⟨σ.voteSymb n, [l, v]⟩ →
    (∃ t ∈ w.time, t.place = w.place ∧ t.event = .some ⟨σ.voteSymb n, [b, u]⟩) →
    κ w.place w.time l b → u ≠ v →
    ∃ c m, n < m ∧ κ w.place w.time l c ∧
      ∃ t ∈ w.time, t.event = .some ⟨σ.voteSymb m, [c, v]⟩

theorem local_of_backward (hb : BackwardRules M σ) {w : World P S.EventType}
    (hw : w ∈ M.history.val) : LocalRules σ M.learner (corrOf σ.toBase M) w := by
  have hp := M.time_le_of_mem hw
  have ev {E : S.EventType} (he : w.event = .some E) : ⟪w⟫ ⊨[M] Formula.ofEvent E :=
    ofEvent_iff'.mpr ⟨he, hw⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v he
    exact (observed_iff hp _).mp (hb.echo? hp (ev he))
  · intro l v he
    rcases hb.vote0? hp (ev he) with hc | ⟨s, m, hls, ho⟩
    · exact Or.inl ((cert_iff hp _ _).mp hc)
    · exact Or.inr ⟨s, m, hls, (observed_iff hp _).mp ho⟩
  · intro l v n he
    exact (cert_iff hp _ _).mp (hb.voteN? hp (ev he))
  · intro l v he
    exact (cert_iff hp _ _).mp (hb.deliverSlow? hp (ev he))
  · intro l v he
    exact (seqEchoes_iff hp _).mp (hb.deliverFast? hp (ev he))
  · intro v u he hu
    exact hb.echoNE hp (ev he) ((past_iff hp _).mpr hu)
  · intro l b v u n he hu hc hne
    obtain ⟨c, m, hm, hlc, ho⟩ := hb.voteNE hp (ev he) ((past_iff hp _).mpr hu) hc hne
    exact ⟨c, m, hm, hlc, (observed_iff hp _).mp ho⟩

theorem backward_of_local
    (h : ∀ w ∈ M.history.val, LocalRules σ M.learner (corrOf σ.toBase M) w) :
    BackwardRules M σ := by
  have get {w : World P S.EventType} {E : S.EventType}
      (he : ⟪w⟫ ⊨[M] Formula.ofEvent E) :
      LocalRules σ M.learner (corrOf σ.toBase M) w ∧ w.event = .some E :=
    ⟨h w (ofEvent_iff'.mp he).2, (ofEvent_iff'.mp he).1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw v he
    obtain ⟨hh, he⟩ := get he
    exact (observed_iff hw _).mpr (hh.echo v he)
  · intro w hw l v he
    obtain ⟨hh, he⟩ := get he
    rcases hh.voteZero l v he with hc | ⟨s, m, hls, ho⟩
    · exact Or.inl ((cert_iff hw _ _).mpr hc)
    · exact Or.inr ⟨s, m, hls, (observed_iff hw _).mpr ho⟩
  · intro w hw l v n he
    obtain ⟨hh, he⟩ := get he
    exact (cert_iff hw _ _).mpr (hh.voteSucc l v n he)
  · intro w hw l v he
    obtain ⟨hh, he⟩ := get he
    exact (cert_iff hw _ _).mpr (hh.slow l v he)
  · intro w hw l v he
    obtain ⟨hh, he⟩ := get he
    exact (seqEchoes_iff hw _).mpr (hh.fast l v he)
  · intro w hw v u he hu
    obtain ⟨hh, he⟩ := get he
    exact hh.echoNE v u he ((past_iff hw _).mp hu)
  · intro w hw l b v u n he hu hc hne
    obtain ⟨hh, he⟩ := get he
    obtain ⟨c, m, hm, hlc, ho⟩ := hh.voteNE l b v u n he ((past_iff hw _).mp hu) hc hne
    exact ⟨c, m, hm, hlc, (observed_iff hw _).mpr ho⟩

end LocalRules

theorem append_backward (H : History P (signature V).EventType) (p : P) (a : Action V B)
    (hb : BackwardRules (run π B Live H) (symbols B))
    (hnew : LocalRules (symbols B) π.T π.κ (p, .some a.atom, H.val)) :
    BackwardRules (run π B Live (append H p (.some a.atom))) (symbols B) := by
  apply backward_of_local
  intro w hw
  rw [run_correlation]
  rcases mem_append.mp hw with rfl | hw
  · exact hnew
  · have hh := local_of_backward hb hw
    rw [run_correlation] at hh
    exact hh

/-- Every eligible action satisfies all local backward and non-equivocation
constraints above the current final history. -/
theorem eligible_local (H : History P (signature V).EventType) (p : P) (a : Action V B)
    (henv : Env (symbols B) (run π B Live H)) (ha : Eligible π B Live H p a) :
    LocalRules (symbols B) π.T π.κ (p, .some a.atom, H.val) := by
  let M := run π B Live H
  have hp : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have raw {E : (signature V).EventType} (h : ObservedAt M (finalWorld M p) (Formula.ofEvent E)) :
      ∃ t ∈ H.val, t.event = .some E := by
    obtain ⟨t, ht, he⟩ := h
    exact ⟨t, ht, (ofEvent_iff'.mp he).1⟩
  have corr {l s : V} : Correlated M (symbols B).correlationSymb (finalWorld M p) l s ↔
      π.κ p H.val l s := π.correlated_iff (run_correlation π B Live H) _ _ _
  cases a with
  | echo v₀ =>
    obtain ⟨_, hprop, hnone⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
      subst v
      exact raw hprop
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro v u _ hu
      obtain ⟨t, ht, htp, he⟩ := hu
      exact (hnone u ⟨t, ht, htp, ofEvent_iff'.mpr ⟨he, ht⟩⟩).elim
    · intro l b v u n he
      simp [World.event, Action.atom, symbols] at he
  | vote l₀ v₀ rank =>
    obtain ⟨_, huoo, hpre⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨hn, rfl, rfl⟩ := he
      have hn' := EventSymbol.vote.inj hn
      rcases hpre with ⟨_, hc⟩ | ⟨k, hk, _⟩
      · rcases hc with hc | ⟨s, hls, ho⟩
        · exact Or.inl ((cert_iff hp _ _).mp hc)
        · exact Or.inr ⟨s, B, corr.mp hls, raw ho⟩
      · omega
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨hn, rfl, rfl⟩ := he
      have hn' := EventSymbol.vote.inj hn
      rcases hpre with ⟨hzero, _⟩ | ⟨k, hk, hc⟩
      · omega
      · have hkn : k = n := by omega
        subst k
        exact (cert_iff hp _ _).mp hc
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro v u he
      simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he hu hlb hne
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨_, rfl, rfl⟩ := he
      obtain ⟨t, ht, _, hev⟩ := hu
      have hbl : Correlated M (symbols B).correlationSymb (finalWorld M p) b l₀ :=
        henv.1.correlationSymm hp (corr.mpr hlb)
      have hobs : ObservedAt M (finalWorld M p) ((symbols B).vote b u n) :=
        ⟨t, ht, ofEvent_iff'.mpr ⟨hev, ht⟩⟩
      obtain ⟨c, m, hm, hcl, ho⟩ := huoo b u n hbl hne hobs
      exact ⟨c, m, hm, corr.mp (henv.1.correlationSymm hp hcl), raw ho⟩
  | slow l₀ v₀ =>
    obtain ⟨_, hc⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (cert_iff hp _ _).mp hc
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro v u he
      simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he
      simp [World.event, Action.atom, symbols] at he
  | fast l₀ v₀ =>
    obtain ⟨_, hc⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (seqEchoes_iff hp _).mp hc
    · intro v u he
      simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he
      simp [World.event, Action.atom, symbols] at he

/-- Adding an eligible action and closing under observation yields another good
extension, with that participant/event pair present. -/
theorem grow_good (hD : π.D = B + 1) (M₀ : Model (signature V) P)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (H : History P (signature V).EventType) (hg : Good π B M₀ Live H)
    (p : P) (a : Action V B) (ha : Eligible π B Live H p a) :
    ∃ K : History P (signature V).EventType,
      Good π B M₀ Live K ∧ H.val ⊆ K.val ∧ Present K p a := by
  let J := append H p (.some a.atom)
  let K := ObservationClosure.twice J ps
  have hsub : H.val ⊆ J.val := append_subset H p _
  have hb : BackwardRules (run π B Live J) (symbols B) :=
    append_backward π B Live H p a hg.backward (eligible_local π B Live H p a hg.environment ha)
  have he : Env (symbols B) (run π B Live J) :=
    environment_of_final π B Live hD (run π B Live H) hg.environment rfl
      (run_correlation π B Live H) J (fun _ hp => append_sequential_iff.mpr hp)
  have hseq : ∀ q, isSequential (Event := (signature V).EventType) q J.val ↔
      isSequential (Event := (signature V).EventType) q M₀.history.val :=
    fun q => append_sequential_iff.trans (hg.sequential q)
  have hnew : ∀ w ∈ J.val, w ∉ M₀.history.val →
      w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨(symbols B).proposeSymb, [v]⟩ := by
    intro w hw hn
    rcases mem_append.mp hw with rfl | hw
    · refine ⟨ha.1, ?_⟩
      intro v
      cases a <;> simp [World.event, Action.atom, symbols]
    · exact hg.newOnly w hw hn
  have hlive : ∀ q ∈ Live, isSequential (Event := (signature V).EventType) q J.val := by
    intro q hq
    apply append_sequential_iff.mpr
    have hl := (run_live π B Live H (finalWorld (run π B Live H) q)).mpr hq
    exact thyLive_liveSeq hg.thyLive (PreHistory.happensBeforeEq_refl _) hl
  refine ⟨K, close_good π B Live hD M₀ J ps hps hb he
    (fun w hw => hsub w (hg.subset w hw)) hseq hnew hlive,
    fun w hw => ObservationClosure.subset_twice J ps w (hsub w hw), ?_⟩
  exact ⟨(p, .some a.atom, H.val), ObservationClosure.subset_twice J ps _ (append_mem H p _),
    rfl, rfl⟩

end ModalDistribution.LowerBound.HBB4.Stable.Construction
