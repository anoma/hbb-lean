import ModalDistribution.LowerBound.Recovery.SimpleRecoveryProtocol
import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryLiveness

/-! # Liveness of the simplified recovery protocol

`livenessOne`: with one proposal and a live quorum, every live participant
delivers. `livenessTwo`: a delivery reaches every live participant, for every
learner that is correlated at the end with the delivering learner and has a
live quorum.

Both are proved from `Saturated`: the obligations at a last tuple that need not
be a null event. `Fair` implies it (`Fair.saturated`), and so do the modal
forward rules of `SimpleRecoveryModal.lean`.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Progress

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery (Row)
open FrozenRecovery.Concrete (Matches signs safeSymbols safeModel)
open HeterogeneousRecovery.Concrete.Progress (Live live_signer)
open HeterogeneousRecovery.Concrete (GlobalCert)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P] {B : L → Nat} {r : Nat} {M : Model (Sig L X) P}

noncomputable def terminal (hf : Saturated B r M) (p : P) (hp : Live r M p) :=
  Classical.choose (hf.2 p hp)

theorem terminal_spec (hf : Saturated B r M) {p : P} (hp : Live r M p) :
    terminal hf p hp ∈ M.history.val ∧ (terminal hf p hp).place = p ∧
      ∀ u ∈ M.history.val, u.place = p → u ≪ terminal hf p hp ∨ u = terminal hf p hp :=
  ⟨(Classical.choose_spec (hf.2 p hp)).1,(Classical.choose_spec (hf.2 p hp)).2.1,
    (Classical.choose_spec (hf.2 p hp)).2.2.1⟩

/-- What a participant sees at one of its events, it sees at its last. -/
theorem terminal_past (hf : Saturated B r M) {p : P} (hp : Live r M p)
    {t u : World P (Sig L X).EventType} (ht : t ∈ M.history.val) (htp : t.place = p)
    (hu : u ≪ t) : u ≪ terminal hf p hp := by
  have τ := terminal_spec hf hp
  rcases τ.2.2 t ht htp with h | rfl
  · exact accessible_trans (M.time_le_of_mem τ.1) hu h
  · exact hu

theorem terminal_box (hf : Saturated B r M) {p : P} (hp : Live r M p)
    {t : World P (Sig L X).EventType} (ht : t ∈ M.history.val) (htp : t.place = p)
    {l : Val L X} {φ : Formula (Sig L X)} (hc : ⟪t⟫ ⊨[M] □ᶠ↓[[l]] φ) :
    ⟪terminal hf p hp⟫ ⊨[M] □ᶠ↓[[l]] φ := by
  have τ := terminal_spec hf hp
  rcases τ.2.2 t ht htp with h | rfl
  · exact quorum_lift (M.time_le_of_mem τ.1) h hc
  · exact hc

noncomputable abbrev here (hf : Saturated B r M) (p : P) (hp : Live r M p) : View P (Val L X) :=
  view (corrOf (symbols r).toBase M) p (terminal hf p hp).time

theorem saturate (hf : Saturated B r M) {p : P} (hp : Live r M p) (a : Action L X r)
    (hen : EnabledBy M.learner B (Did M.history p) (here hf p hp) a) : Present M.history p a :=
  (Classical.choose_spec (hf.2 p hp)).2.2.2 a hen

theorem present_iff {a : Action L X r} {p : P} :
    Present M.history p a ↔ OccursAt M p (Formula.ofEvent a.atom) := by
  constructor
  · rintro ⟨t,ht,hp,hE⟩; exact ⟨t,ht,hp,ofEvent_iff.mpr ⟨hE,ht⟩⟩
  · rintro ⟨t,ht,hp,hE⟩; exact ⟨t,ht,hp,(ofEvent_iff.mp hE).1⟩

theorem observed_here (hf : Saturated B r M) {p : P} (hp : Live r M p)
    {E : (Sig L X).EventType} (ho : ObservedAt M (terminal hf p hp) (Formula.ofEvent E)) :
    Seen (here hf p hp) E := by
  obtain ⟨e,he,hE⟩ := ho
  exact seen_iff.mpr ⟨e,he,(ofEvent_iff.mp hE).1⟩

theorem disseminate (hf : Saturated B r M) {p q : P} (hp : Live r M p) (hq : Live r M q)
    {E : (Sig L X).EventType} (hE : OccursAt M q (Formula.ofEvent E)) :
    Seen (here hf p hp) E := by
  obtain ⟨s,hs,hsq,hsE⟩ := hE
  have evt : ⟪finalWorld M p⟫ ⊨[M] ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ Formula.ofEvent E) :=
    observedAt_iff.mp ⟨s,hs,Sat.and_intro M s (live_at_event hf.1 hq hs hsq) hsE⟩
  have hk := knowledgeDiamond_sometime_at_end (M := M) (hTheory := hf.1) (hLive := hp) (hEvent := evt)
  obtain ⟨t,ht,htp,hobs⟩ := (Sat.sometime ..).mp hk
  obtain ⟨u,hu,h⟩ := observedAt_iff.mpr hobs
  exact observed_here hf hp ⟨u,terminal_past hf hp ht htp hu,h⟩

theorem disseminate_seen (hf : Saturated B r M) {p : P} (hp : Live r M p)
    {E : (Sig L X).EventType}
    (h : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧ ObservedAt M e (Formula.ofEvent E)) :
    Seen (here hf p hp) E := by
  obtain ⟨e,he,hl,ho⟩ := h
  have evt : ⟪finalWorld M p⟫ ⊨[M] ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ ♢ᶠ↓[[]] (Formula.ofEvent E)) :=
    observedAt_iff.mp ⟨e,he,Sat.and_intro M e hl (observedAt_iff.mp ho)⟩
  have hk := knowledgeDiamond_sometime_at_end_formula (M := M) (hTheory := hf.1)
    (hAllowed := .known _) (hLive := hp) (hEvent := evt)
  obtain ⟨t,ht,htp,hobs⟩ := (Sat.sometime ..).mp hk
  obtain ⟨u,hu,h1⟩ := observedAt_iff.mpr hobs
  obtain ⟨s,hs,h2⟩ := observedAt_iff.mpr h1
  exact observed_here hf hp ⟨s,terminal_past hf hp ht htp
    (accessible_trans (M.time_le_of_mem ht) hs hu),h2⟩

theorem gossip (hf : Saturated B r M) {p q : P} (hp : Live r M p) (hq : Live r M q)
    {E : (Sig L X).EventType} (h : Seen (here hf q hq) E) : Seen (here hf p hp) E := by
  have ht := terminal_spec hf hq
  obtain ⟨s,hs,hE⟩ := seen_iff.mp h
  exact disseminate_seen hf hp ⟨_,ht.1,live_at_event hf.1 hq ht.1 ht.2.1,
    s,hs,ofEvent_iff.mpr ⟨hE,M.history.time_subset ht.1 s hs⟩⟩

/-- A live participant sees an event with the label of each thing it has done. -/
theorem did_seen (hf : Saturated B r M) {p : P} (hp : Live r M p)
    {E : (Sig L X).EventType} (h : Did M.history p E) : Seen (here hf p hp) E := by
  obtain ⟨e,he,hpl,hE⟩ := h
  exact disseminate hf hp hp ⟨e,he,hpl,ofEvent_iff.mpr ⟨hE,he⟩⟩

theorem live_quorum_cert (hf : Saturated B r M) {p : P} (hp : Live r M p)
    {l : Val L X} {Q : Set P} (hQ : Q ∈ (M.learner l).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {E : (Sig L X).EventType} (occ : ∀ q ∈ Q, OccursAt M q (Formula.ofEvent E)) :
    Cert M.learner (here hf p hp) l E := by
  have hb : ⊨[M] □ᶠ↓[[l]] ((symbols r).live ∧ᶠ Formula.ofEvent E) := by
    intro z
    apply quorum_exists_iff.mpr
    refine ⟨Q,hQ,fun q hq => ?_⟩
    obtain ⟨w,hw,hp',hE⟩ := occ q hq
    exact ⟨w,hw,hp',Sat.and_intro M w (live_at_event hf.1 (hl q hq) hw hp') hE⟩
  have hk := live_eventually_knows_box (M := M) (hTheory := hf.1) (hAllowed := .event E) (hQuorum := hb)
  obtain ⟨t,ht,htp,hobs⟩ := (Sat.sometime ..).mp (hk p hp)
  have spec := terminal_spec hf hp
  have has := (HBB4.cert_iff (M.time_le_of_mem spec.1) l E).mp
    (terminal_box hf hp ht htp hobs)
  obtain ⟨U,hU,h⟩ := has
  refine ⟨U,hU,fun q hq => ?_⟩
  obtain ⟨e,he,hep,hE⟩ := h q hq
  exact ⟨e,hep,⟨he,by rw [hE]; exact fun h => nomatch h⟩,hE⟩

def Unblocked (hf : Saturated B r M) (p : P) (hp : Live r M p) (b : L) (v : X) : Prop :=
  (∀ (n : Nat) (a : L) (u : X), Did M.history p ⟨.vote n,[.inl a,.inr u]⟩ →
     (here hf p hp).row (.inl b) (.inl a) → u ≠ v →
     ∃ (c : L) (m : Nat), n < m ∧ (here hf p hp).row (.inl b) (.inl c) ∧
       Seen (here hf p hp) ⟨.vote m,[.inl c,.inr v]⟩) ∧
  (∀ c : L, (here hf p hp).row (.inl b) (.inl c) →
     ¬ Did M.history p ((Action.seal c : Action L X r).atom))

/-- Once all live quorum members have the rank-zero premise and their votes
are unblocked, the original `ThyLive` quorum schemes give every rank and delivery. -/
theorem ascend (hf : Saturated B r M) (bound : ∀ b, rk B b ≤ r) {b : L} {v : X} {Q : Set P}
    (hQ : Q ∈ (M.learner (.inl b)).quorums) (hl : ∀ q ∈ Q, Live r M q)
    (free : ∀ q (hq : q ∈ Q), Unblocked hf q (hl q hq) b v)
    (base : ∀ q (hq : q ∈ Q), Cert M.learner (here hf q (hl q hq)) (.inl b) ⟨.echo,[.inr v]⟩ ∨
      ∃ (a : L) (m : Nat), (here hf q (hl q hq)).row (.inl b) (.inl a) ∧
        Seen (here hf q (hl q hq)) ⟨.vote m,[.inl a,.inr v]⟩)
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  have boundB := bound b
  have votes (n : Nat) (hn : n ≤ rk B b+1) :
      ∀ q ∈ Q, OccursAt M q (Formula.ofEvent ⟨.vote n,[.inl b,.inr v]⟩) := by
    induction n with
    | zero =>
        intro q hq
        have hh := free q hq
        exact present_iff.mp (saturate hf (hl q hq) (.vote b v ⟨0,by omega⟩)
          ⟨⟨base q hq,hh.1 0,hh.2⟩,trivial⟩)
    | succ n ih =>
        have hprev := ih (by omega)
        intro q hq
        have hh := free q hq
        exact present_iff.mp (saturate hf (hl q hq) (.vote b v ⟨n+1,by omega⟩)
          ⟨⟨live_quorum_cert hf (hl q hq) hQ hl hprev,hh.1 _,hh.2⟩,trivial⟩)
  have cert := live_quorum_cert hf hp hQ hl (votes (rk B b+1) (Nat.le_refl _))
  exact present_iff.mp (saturate hf hp (.deliver b v) ⟨Or.inl ⟨.high,cert⟩,trivial⟩)

/-- **Liveness 1.** One proposed value, seen by a live participant, and a live
quorum of `b`: every live participant delivers the value for `b`. -/
theorem livenessOne (bound : ∀ b, rk B b ≤ r) (hb : Executions B r M)
    (he : Env (budgetSymbols B r) M) (hf : Saturated B r M)
    {b : L} {v : X} (hQ : ∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Live r M q)
    (hunique : UniqueOccurrence M (symbols r).propose)
    (hseen : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧
      ObservedAt M e ((symbols r).propose (.inr v)))
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  obtain ⟨Q,hQ,hl⟩ := hQ
  obtain ⟨_,_,hu⟩ := hunique
  obtain ⟨s,hs,hsl,t,ht,hpv⟩ := hseen
  have hv := hu (.inr v) ⟨t,M.history.time_subset hs t ht,hpv⟩
  have vote_val {w} (hw : w ∈ M.history.val) {a u : Val L X} {n : Nat}
      (h : Matches ⟨.vote n,[a,u]⟩ w) : u = .inr v := by
    have safe := safetyVM hb he
    have vote : ⟪w⟫ ⊨[safeModel r M] (safeSymbols r M).vote a u n :=
      ofEvent_iff.mpr ⟨h,hw⟩
    obtain ⟨z,hz,hp'⟩ := vote_provenance safe.toBaseProtocol (M.time_le_of_mem hw) vote
    exact (hu u ⟨z,M.history.time_subset hw z hz,hp'⟩).trans hv.symm
  have no_seal {w : World P (Sig L X).EventType} (hw : w ∈ M.history.val) (c : L)
      (h : Matches ((Action.seal c : Action L X r).atom) w) : False := by
    obtain ⟨_,_,x,y,m,k,_,_,hne,_,_,hx,hy⟩ := permitted_of_matches (hb w hw) (a := .seal c) h
    obtain ⟨e,he,heE⟩ := seen_iff.mp hx
    obtain ⟨f,hf',hfE⟩ := seen_iff.mp hy
    exact hne (Sum.inr.inj ((vote_val (M.history.time_subset hw e he) heE).trans
      (vote_val (M.history.time_subset hw f hf') hfE).symm))
  have echo (q : P) (hq : Live r M q) :
      OccursAt M q (Formula.ofEvent ⟨.echo,[.inr v]⟩) := by
    have τ := terminal_spec hf hq
    by_cases had : ∃ u : X, Did M.history q ⟨.echo,[.inr u]⟩
    · obtain ⟨u,e,heM,heq,hE⟩ := had
      have prem := permitted_of_matches (hb e heM) (a := .echo u) hE
      obtain ⟨z,hz,hZ⟩ := seen_iff.mp prem.1
      have hzM := M.history.time_subset heM z hz
      have huv : u = v := Sum.inr.inj
        ((hu (.inr u) ⟨z,hzM,ofEvent_iff.mpr ⟨hZ,hzM⟩⟩).trans hv.symm)
      exact huv ▸ ⟨e,heM,heq,ofEvent_iff.mpr ⟨hE,heM⟩⟩
    · have none : ∀ u : X, ¬ Did M.history q ⟨.echo,[.inr u]⟩ := fun u h => had ⟨u,h⟩
      have ob := disseminate_seen hf hq (E := ⟨.propose,[.inr v]⟩) ⟨s,hs,hsl,t,ht,hpv⟩
      exact present_iff.mp (saturate hf hq (.echo v) ⟨⟨ob,fun u h => (none u h).elim⟩,none⟩)
  apply ascend hf bound hQ hl (p := p) (hp := hp)
  · intro q hq
    have τ := terminal_spec hf (hl q hq)
    constructor
    · rintro n a u ⟨e,heM,_,hE⟩ _ hne
      exact (hne (Sum.inr.inj (vote_val heM hE))).elim
    · rintro c _ ⟨e,heM,_,hE⟩
      exact no_seal heM c hE
  · intro q hq
    exact Or.inl (live_quorum_cert hf (hl q hq) hQ hl (fun z hz => echo z (hl z hz)))

theorem here_eq_ctx (hf : Saturated B r M) {p} (hp : Live r M p) :
    here hf p hp = ctx r M (terminal hf p hp) :=
  congrArg (fun q => view (corrOf (symbols r).toBase M) q (terminal hf p hp).time)
    (terminal_spec hf hp).2.1.symm

/-- The row that a live participant sees at its last event. -/
theorem here_row (hf : Saturated B r M) {p} (hp : Live r M p) {i j : Val L X} :
    (here hf p hp).row i j ↔ Row (safeModel r M) (safeSymbols r M) (terminal hf p hp) i j := by
  rw [here_eq_ctx hf hp]
  exact row_iff.symm

theorem here_symm (hb : Executions B r M) (he : Env (budgetSymbols B r) M) (hf : Saturated B r M)
    {p} (hp : Live r M p) {i j : Val L X} (h : (here hf p hp).row i j) : (here hf p hp).row j i :=
  (here_row hf hp).mpr ((safetyVM hb he).correlationSymm
    (M.time_le_of_mem (terminal_spec hf hp).1) ((here_row hf hp).mp h))

theorem here_trans (hb : Executions B r M) (he : Env (budgetSymbols B r) M) (hf : Saturated B r M)
    {p} (hp : Live r M p) {i j k : Val L X} (h : (here hf p hp).row i j)
    (h' : (here hf p hp).row j k) : (here hf p hp).row i k :=
  (here_row hf hp).mpr ((safetyVM hb he).correlationTrans
    (M.time_le_of_mem (terminal_spec hf hp).1) ((here_row hf hp).mp h) ((here_row hf hp).mp h'))

/-- Correlation at the end is correlation at the last event of a live participant. -/
theorem final_here (he : Env (budgetSymbols B r) M) (hf : Saturated B r M) {z} (hz : Live r M z)
    {a b : Val L X} (corr : Correlated M (symbols r).correlationSymb (finalWorld M z) a b) :
    (here hf z hz).row a b := by
  have ht := terminal_spec hf hz
  have hh := he.2 (PreHistory.happensBeforeEq_refl _) corr (u := terminal hf z hz) ht.1
  change corrOf (symbols r).toBase M z _ _ _
  exact (congrArg (fun p => corrOf (symbols r).toBase M p (terminal hf z hz).time a b) ht.2.1) ▸ hh

/-- A live participant that sees a seal is itself permitted to seal. -/
theorem seal_permitted (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hf : Saturated B r M) {c : L} {p} (hp : Live r M p)
    (seen : Seen (here hf p hp) ((Action.seal c : Action L X r).atom))
    (own : (Sig L X).EventType → Prop) :
    PermittedBy M.learner B own (here hf p hp) (Action.seal c : Action L X r) := by
  rw [here_eq_ctx hf hp] at seen ⊢
  exact seal_visible hb he (M.time_le_of_mem (terminal_spec hf hp).1) seen

/-- A live participant that sees a recovery ready is itself permitted to send it. -/
theorem ready_permitted (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hf : Saturated B r M) {c : L} {v : X} {p} (hp : Live r M p)
    (seen : Seen (here hf p hp) ((Action.readyR c v : Action L X r).atom))
    (own : (Sig L X).EventType → Prop) :
    PermittedBy M.learner B own (here hf p hp) (Action.readyR c v : Action L X r) := by
  rw [here_eq_ctx hf hp] at seen ⊢
  exact ready_visible hb he (M.time_le_of_mem (terminal_spec hf hp).1) seen

/-- Some live participant sees a seal of `c`. -/
def SharedTag (hf : Saturated B r M) (c : L) : Prop :=
  ∃ q, ∃ hq : Live r M q, Seen (here hf q hq) ((Action.seal c : Action L X r).atom)

theorem visible_tag (hf : Saturated B r M) {c : L} (tag : SharedTag hf c) {p} (hp : Live r M p) :
    Seen (here hf p hp) ((Action.seal c : Action L X r).atom) := by
  obtain ⟨q,hq,seen⟩ := tag
  exact gossip hf hp hq seen

/-- Once a live participant sees a seal of `c`, every live participant shows
the final row of `c` at its last event. -/
theorem tag_here (hb : Executions B r M) (he : Env (budgetSymbols B r) M) (hf : Saturated B r M)
    {c : L} (tag : SharedTag hf c) {z} (hz : Live r M z) (q : P) {i : Val L X} :
    (here hf z hz).row (.inl c) i ↔
      Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl c) i := by
  have seen := visible_tag hf tag hz
  rw [here_eq_ctx hf hz] at seen
  rw [here_row hf hz,sealed_row hb he (M.time_le_of_mem (terminal_spec hf hz).1) seen q]

theorem recovery_finish (hb : Executions B r M) (he : Env (budgetSymbols B r) M) (hf : Saturated B r M)
    {b c : L} {v : X} {Q : Set P} (hQ : Q ∈ (M.learner (.inl b)).quorums)
    (hl : ∀ q ∈ Q, Live r M q)
    (ready : ∀ q ∈ Q, OccursAt M q (Formula.ofEvent ((Action.readyR c v : Action L X r).atom)))
    {p} (hp : Live r M p) (pcb : (here hf p hp).row (.inl c) (.inl b)) :
    OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  have pbc := here_symm hb he hf hp pcb
  exact present_iff.mp (saturate hf hp (.deliver b v) ⟨Or.inr
    ⟨c,b,pbc,here_trans hb he hf hp pbc pcb,live_quorum_cert hf hp hQ hl ready⟩,trivial⟩)

theorem sealed_recovery (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hf : Saturated B r M) {b c : L} {v : X} (tag : SharedTag hf c) {p} (hp : Live r M p)
    (hcb : Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c) (.inl b))
    {Q : Set P} (hQ : Q ∈ (M.learner (.inl b)).quorums) (hl : ∀ q ∈ Q, Live r M q)
    (nominates : ∀ q (hq : Live r M q), Cert M.learner (here hf q hq) (.inl b)
      ((Action.seal c : Action L X r).atom) → handoff M.learner B r (here hf q hq) c v)
    (unique_echo : ∀ {e}, e ∈ M.history.val → ∀ (c' : L) (u : X),
      Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c) (.inl c') →
      Matches ((Action.echoR c' u : Action L X r).atom) e → u = v) :
    OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  have vm := safetyVM hb he
  have hfp : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have cc : Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c) (.inl c) :=
    vm.correlationTrans hfp hcb (vm.correlationSymm hfp hcb)
  have seals q (hq : q ∈ Q) := present_iff.mp (saturate hf (hl q hq) (.seal c)
    ⟨seal_permitted hb he hf (hl q hq) (visible_tag hf tag (hl q hq)) _,trivial⟩)
  have echoes (q) (hq : q ∈ Q) :
      OccursAt M q (Formula.ofEvent ((Action.echoR c v : Action L X r).atom)) := by
    let H := here hf q (hl q hq)
    have τ := terminal_spec hf (hl q hq)
    by_cases prev : ∃ u, Did M.history q ((Action.echoR c u : Action L X r).atom)
    · obtain ⟨u,e,heM,heq,heE⟩ := prev
      exact unique_echo heM c u cc heE ▸ ⟨e,heM,heq,ofEvent_iff.mpr ⟨heE,heM⟩⟩
    · have absent : ∀ u, ¬ Did M.history q ((Action.echoR c u : Action L X r).atom) :=
        fun u hu => prev ⟨u,hu⟩
      have cert := live_quorum_cert hf (hl q hq) hQ hl seals
      refine present_iff.mp (saturate hf (hl q hq) (.echoR c v)
        ⟨⟨nominates q (hl q hq) cert,fun c' u hrow hown => ?_⟩,absent⟩)
      obtain ⟨e,heM,_,heE⟩ := hown
      exact (unique_echo heM c' u ((tag_here hb he hf tag (hl q hq) p).mp hrow) heE).symm
  have ready (q) (hq : q ∈ Q) := present_iff.mp (saturate hf (hl q hq) (.readyR c v)
    ⟨⟨b,(tag_here hb he hf tag (hl q hq) p).mpr hcb,
      live_quorum_cert hf (hl q hq) hQ hl echoes⟩,trivial⟩)
  exact recovery_finish hb he hf hQ hl ready hp ((tag_here hb he hf tag hp p).mpr hcb)

theorem normal_no_tag (bound : ∀ b, rk B b ≤ r) (hb : Executions B r M)
    (he : Env (budgetSymbols B r) M) (hf : Saturated B r M)
    {a b : L} {v : X} {n : Nat} (hn : rk B a ≤ n)
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) (.inl a) (.inl b))
    {Q : Set P} (hQ : Q ∈ (M.learner (.inl b)).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {q : P} (hq : Live r M q) (hsrc : OccursAt M q (Formula.ofEvent ⟨.vote n,[.inl a,.inr v]⟩))
    {p} (hp : Live r M p)
    (none : ∀ c : L, Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c) (.inl b) →
      ¬ SharedTag hf c) :
    OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  have ab (z) (hz : Live r M z) : (here hf z hz).row (.inl a) (.inl b) :=
    final_here he hf hz (corr z)
  have ba (z) (hz : Live r M z) : (here hf z hz).row (.inl b) (.inl a) :=
    here_symm hb he hf hz (ab z hz)
  apply ascend hf bound hQ hl _ _ hp
  · intro z hz
    constructor
    · intro m k u own bk hne
      by_cases low : m < n
      · exact ⟨a,n,low,ba z (hl z hz),disseminate hf (hl z hz) hq hsrc⟩
      · have action : EnabledBy M.learner B (Did M.history z) (here hf z (hl z hz))
            (.seal a : Action L X r) :=
          ⟨⟨a,k,v,u,n,m,here_trans hb he hf (hl z hz) (ab z (hl z hz)) (ba z (hl z hz)),
            here_trans hb he hf (hl z hz) (ab z (hl z hz)) bk,Ne.symm hne,hn,by omega,
            disseminate hf (hl z hz) hq hsrc,did_seen hf (hl z hz) own⟩,trivial⟩
        have performed := present_iff.mp (saturate hf (hl z hz) (.seal a) action)
        exact (none a ((stripLive_correlated M _ _ _ _).mpr (corr p))
          ⟨z,hl z hz,disseminate hf (hl z hz) (hl z hz) performed⟩).elim
    · intro c hc own
      have tag : SharedTag hf c := ⟨z,hl z hz,did_seen hf (hl z hz) own⟩
      exact none c ((tag_here hb he hf tag (hl z hz) p).mp (here_symm hb he hf (hl z hz) hc)) tag
  · exact fun z hz => Or.inr ⟨a,n,ba z (hl z hz),disseminate hf (hl z hz) hq hsrc⟩

/-- **Liveness 2.** A delivery for `a` reaches every live participant, for every
learner `b` that is correlated with `a` at the end and has a live quorum. -/
theorem livenessTwo (bound : ∀ b, rk B b ≤ r) (hb : Executions B r M)
    (he : Env (budgetSymbols B r) M) (hf : Saturated B r M)
    {a b : L} {v : X}
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) (.inl a) (.inl b))
    (hQ : ∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Live r M q)
    (hdel : Occurs M ((symbols r).deliverSlow (.inl a) (.inr v)))
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  obtain ⟨Q,hQ,hl⟩ := hQ
  obtain ⟨d,hd,hE⟩ := hdel
  have vm := safetyVM hb he
  have fin (z : P) : (finalWorld M z).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have fab (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl a) (.inl b) :=
    (stripLive_correlated M _ _ _ _).mpr (corr z)
  have perm := permitted_of_matches (hb d hd) (a := .deliver a v) (ofEvent_iff.mp hE).1
  rcases perm with ⟨band,U,hU,hsg⟩ | ⟨c,k,hc,hk,U,hU,hsg⟩
  · have source : GlobalCert M (vrk B) band (.inl a) (.inr v) := by
      refine ⟨U,hU,fun q hq => ?_⟩
      obtain ⟨u,hp,hu,hs⟩ := hsg q hq
      exact ⟨u,hp,M.history.time_subset hd u hu.1,hs⟩
    by_cases shared : ∃ c : L,
        Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c) (.inl b) ∧ SharedTag hf c
    · obtain ⟨c,hcb,tag⟩ := shared
      obtain ⟨z,hz,hseen⟩ := tag
      obtain ⟨t,ht,htE⟩ := seen_iff.mp hseen
      have htM := M.history.time_subset (terminal_spec hf hz).1 t ht
      -- the final row of `c` is the same for every participant
      have same (q : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl c) =
          Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c) :=
        (row_final hb he htM htE q (M.time_le_of_mem htM) (Or.inr rfl)).symm.trans
          (row_final hb he htM htE p (M.time_le_of_mem htM) (Or.inr rfl))
      have hca : Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c) (.inl a) :=
        vm.correlationTrans (fin p) hcb (vm.correlationSymm (fin p) (fab p))
      apply sealed_recovery hb he hf ⟨z,hz,hseen⟩ hp hcb hQ hl
      · intro q hq hcert
        have hck := (tag_here hb he hf ⟨z,hz,hseen⟩ hq p).mpr hcb
        rw [here_eq_ctx hf hq] at hcert hck ⊢
        exact handoff_decided hb he source (terminal_spec hf hq).1 (same _ ▸ hca) hck hcert
      · intro e heM c' u hcc' hE'
        have hc'a : Row (safeModel r M) (safeSymbols r M) (finalWorld M p) (.inl c') (.inl a) :=
          vm.correlationTrans (fin p) (vm.correlationSymm (fin p) hcc') hca
        -- move to the final world of the echoing participant
        have hcc'' : Row (safeModel r M) (safeSymbols r M) (finalWorld M e.place) (.inl c) (.inl c') :=
          same _ ▸ hcc'
        have hca'' : Row (safeModel r M) (safeSymbols r M) (finalWorld M e.place) (.inl c) (.inl a) :=
          same _ ▸ hca
        exact echoR_agrees_decided hb he source heM hE'
          (vm.correlationTrans (fin _) (vm.correlationSymm (fin _) hcc'') hca'')
    · have ss : ∃ n, rk B a ≤ n ∧ signs M.learner (.inl a)
          (fun e => e ∈ M.history.val ∧ Matches ⟨.vote n,[.inl a,.inr v]⟩ e) := by
        cases band with
        | high => exact ⟨rk B a+1,by omega,source⟩
        | direct =>
          refine ⟨rk B a,Nat.le_refl _,U,hU,fun q hq => ?_⟩
          obtain ⟨u,hp,hu,hs⟩ := hsg q hq
          exact ⟨u,hp,M.history.time_subset hd u hu.1,hs.1⟩
      obtain ⟨n,hn,ss⟩ := ss
      obtain ⟨q,hq,hvote⟩ := live_signer he corr hQ hl ss
      exact normal_no_tag bound hb he hf hn corr hQ hl hq hvote hp
        (fun c hc tag => shared ⟨c,hc,tag⟩)
  · -- a seal of `c` lies before the delivery
    obtain ⟨q0,hq0,_⟩ := (M.learner (.inl k)).pairwiseInter hU hU
    obtain ⟨e0,_,he0,he0E⟩ := hsg q0 hq0
    have he0M := M.history.time_subset hd e0 he0.1
    obtain ⟨s,hs,hsE⟩ := readyR_seal hb he0M he0E
    have hsM := M.history.time_subset he0M s hs
    have hd' := M.time_le_of_mem hd
    have hsd : s ≪ d := accessible_trans hd' hs he0.1
    have cls (z : P) := row_final hb he hsM hsE z hd' (Or.inl hsd)
    have dca : Row (safeModel r M) (safeSymbols r M) d (.inl c) (.inl a) :=
      vm.correlationSymm hd' (row_iff.mpr hc)
    have hca (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl c) (.inl a) :=
      cls z ▸ dca
    have hck (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl c) (.inl k) :=
      cls z ▸ vm.correlationTrans hd' dca (row_iff.mpr hk)
    have hcb (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl c) (.inl b) :=
      vm.correlationTrans (fin z) (hca z) (fab z)
    have kb (z : P) : Correlated M (symbols r).correlationSymb (finalWorld M z) (.inl k) (.inl b) :=
      (stripLive_correlated M _ _ _ _).mp (final_pair hb he hsM hsE z _ (hck z) _ (hcb z))
    have ss : signs M.learner (.inl k) (fun u => u ∈ M.history.val ∧
        Matches ((Action.readyR c v : Action L X r).atom) u) := by
      refine ⟨U,hU,fun q hq => ?_⟩
      obtain ⟨u,hp,hu,hs⟩ := hsg q hq
      exact ⟨u,hp,M.history.time_subset hd u hu.1,hs⟩
    obtain ⟨q,hq,hready⟩ := live_signer he kb hQ hl ss
    have ready (z) (hz : z ∈ Q) := present_iff.mp (saturate hf (hl z hz) (.readyR c v)
      ⟨ready_permitted hb he hf (hl z hz) (disseminate hf (hl z hz) hq hready) _,trivial⟩)
    have hroom := disseminate hf hp hq hready
    rw [here_eq_ctx hf hp] at hroom
    have htag := ready_seal hb (M.time_le_of_mem (terminal_spec hf hp).1) hroom
    have tag : SharedTag hf c := ⟨p,hp,(here_eq_ctx hf hp).symm ▸ htag⟩
    exact recovery_finish hb he hf hQ hl ready hp ((tag_here hb he hf tag hp p).mpr (hcb p))

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Progress
