import ModalDistribution.LowerBound.HeterogeneousPooledProtocol
import ModalDistribution.LowerBound.HeterogeneousRecoveryLiveness

/-! # Terminal knowledge and progress of frozen-row recovery -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Progress

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery.Pooled (Action)
open FrozenRecovery.Concrete (Matches signs safeSymbols safeModel)
open HeterogeneousRecovery.Concrete.Progress (Live)
open HeterogeneousRecovery.Concrete (GlobalCert)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {code : Code V} {r : Nat} {M : Model (signature V) P}

noncomputable def terminal (hf : Fair code r M) (p : P) (hp : Live r M p) :=
  Classical.choose (hf.2 p hp)

theorem terminal_spec (hf : Fair code r M) {p : P} (hp : Live r M p) :
    OwnVoteRecovery.Terminal M p (terminal hf p hp) :=
  (Classical.choose_spec (hf.2 p hp)).1

noncomputable abbrev here (hf : Fair code r M) (p : P) (hp : Live r M p) : View P V :=
  view (corrOf (symbols r).toBase M) p (terminal hf p hp).time

theorem saturate (hf : Fair code r M) {p : P} (hp : Live r M p) (a : Action V r)
    (good : Qualified code a) (hen : Enabled code M.learner p (here hf p hp) a) : Present code.toCode M.history p a :=
  (Classical.choose_spec (hf.2 p hp)).2 a good hen

theorem present_iff {a : Action V r} {p : P} :
    Present code.toCode M.history p a ↔ OccursAt M p (Formula.ofEvent (a.atom code)) := by
  constructor
  · rintro ⟨t,ht,hp,hE⟩; exact ⟨t,ht,hp,ofEvent_iff.mpr ⟨hE,ht⟩⟩
  · rintro ⟨t,ht,hp,hE⟩; exact ⟨t,ht,hp,(ofEvent_iff.mp hE).1⟩

theorem observed_here (hf : Fair code r M) {p : P} (hp : Live r M p)
    {E : (signature V).EventType} (ho : ObservedAt M (terminal hf p hp) (Formula.ofEvent E)) :
    Seen (here hf p hp) E := by
  obtain ⟨e,he,hE⟩ := ho
  exact seen_iff.mpr ⟨e,he,(ofEvent_iff.mp hE).1⟩

theorem disseminate (hf : Fair code r M) {p q : P} (hp : Live r M p) (hq : Live r M q)
    {E : (signature V).EventType} (hE : OccursAt M q (Formula.ofEvent E)) :
    Seen (here hf p hp) E := by
  obtain ⟨s,hs,hsq,hsE⟩ := hE
  have evt : ⟪finalWorld M p⟫ ⊨[M] ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ Formula.ofEvent E) :=
    observedAt_iff.mp ⟨s,hs,Sat.and_intro M s (live_at_event hf.1 hq hs hsq) hsE⟩
  have hk := knowledgeDiamond_sometime_at_end (M := M) (hTheory := hf.1) (hLive := hp) (hEvent := evt)
  obtain ⟨t,ht,htp,hobs⟩ := (Sat.sometime ..).mp hk
  obtain ⟨u,hu,h⟩ := observedAt_iff.mpr hobs
  exact observed_here hf hp ⟨u,OwnVoteRecovery.Progress.terminal_past (terminal_spec hf hp) ht htp hu,h⟩

theorem disseminate_seen (hf : Fair code r M) {p : P} (hp : Live r M p)
    {E : (signature V).EventType}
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
  exact observed_here hf hp ⟨s,OwnVoteRecovery.Progress.terminal_past (terminal_spec hf hp) ht htp
    (accessible_trans (M.time_le_of_mem ht) hs hu),h2⟩

theorem gossip (hf : Fair code r M) {p q : P} (hp : Live r M p) (hq : Live r M q)
    {E : (signature V).EventType} (h : Seen (here hf q hq) E) : Seen (here hf p hp) E := by
  have ht := terminal_spec hf hq
  obtain ⟨s,hs,hE⟩ := seen_iff.mp h
  exact disseminate_seen hf hp ⟨_,ht.1,live_at_event hf.1 hq ht.1 ht.2.1,
    s,hs,ofEvent_iff.mpr ⟨hE,M.history.time_subset ht.1 s hs⟩⟩

theorem live_quorum_cert (hf : Fair code r M) {p : P} (hp : Live r M p)
    {l : V} {Q : Set P} (hQ : Q ∈ (M.learner l).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {E : (signature V).EventType} (occ : ∀ q ∈ Q, OccursAt M q (Formula.ofEvent E)) :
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
    (OwnVoteRecovery.Progress.terminal_box spec ht htp hobs)
  obtain ⟨U,hU,h⟩ := has
  refine ⟨U,hU,fun q hq => ?_⟩
  obtain ⟨e,he,hep,hE⟩ := h q hq
  exact ⟨e,hep,⟨he,by rw [hE]; exact fun h => nomatch h⟩,hE⟩

def Unblocked (hf : Fair code r M) (p : P) (hp : Live r M p) (b v : V) : Prop :=
  (∀ n a u, Own (here hf p hp) p ⟨.vote n,[a,u]⟩ → (here hf p hp).row b a → u ≠ v →
     ∃ c m, n < m ∧ (here hf p hp).row b c ∧ Seen (here hf p hp) ⟨.vote m,[c,v]⟩) ∧
  (∀ C, b ∈ C → ¬ Own (here hf p hp) p ((Action.seal C : Action V r).atom code))

/-- Once all live quorum members have the rank-zero premise and their votes
are unblocked, the original `ThyLive` quorum schemes give every rank and delivery. -/
theorem ascend (hf : Fair code r M) (bound : ∀ b ∈ code.targets, code.rank b ≤ r) {b v : V} (good : b ∈ code.targets) {Q : Set P}
    (hQ : Q ∈ (M.learner b).quorums) (hl : ∀ q ∈ Q, Live r M q)
    (free : ∀ q (hq : q ∈ Q), Unblocked hf q (hl q hq) b v)
    (base : ∀ q (hq : q ∈ Q), Cert M.learner (here hf q (hl q hq)) b ⟨.echo,[v]⟩ ∨
      ∃ a m, (here hf q (hl q hq)).row b a ∧ Seen (here hf q (hl q hq)) ⟨.vote m,[a,v]⟩)
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) := by
  have boundB := bound b good
  have votes (n : Nat) (hn : n ≤ code.rank b+1) : ∀ q ∈ Q, OccursAt M q (Formula.ofEvent ⟨.vote n,[b,v]⟩) := by
    induction n with
    | zero =>
        intro q hq
        have hh := free q hq
        exact present_iff.mp (saturate hf (hl q hq) (.vote b v ⟨0,by omega⟩) good
          ⟨⟨base q hq,hh.1 0,fun C hc hs => (hh.2 C hc hs).elim⟩,trivial⟩)
    | succ n ih =>
        have hprev := ih (by omega)
        intro q hq
        have hh := free q hq
        exact present_iff.mp (saturate hf (hl q hq) (.vote b v ⟨n+1,by omega⟩) good
          ⟨⟨live_quorum_cert hf (hl q hq) hQ hl hprev,hh.1 _,fun C hc hs => (hh.2 C hc hs).elim⟩,trivial⟩)
  have cert := live_quorum_cert hf hp hQ hl (votes (code.rank b+1) (Nat.le_refl _))
  exact present_iff.mp (saturate hf hp (.deliver b v) good ⟨Or.inl ⟨.high,cert⟩,trivial⟩)

theorem livenessOne (bound : ∀ b ∈ code.targets, code.rank b ≤ r) (hb : Executions code r M) (he : Env (budgetSymbols code r) M) (hf : Fair code r M)
    {b v : V} (good : b ∈ code.targets) (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Live r M q)
    (hunique : UniqueOccurrence M (symbols r).propose)
    (hseen : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧ ObservedAt M e ((symbols r).propose v))
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) := by
  obtain ⟨Q,hQ,hl⟩ := hQ
  obtain ⟨_,_,hu⟩ := hunique
  obtain ⟨s,hs,hsl,t,ht,hpv⟩ := hseen
  have hv := hu v ⟨t,M.history.time_subset hs t ht,hpv⟩
  have vote_val {w} (hw : w ∈ M.history.val) {a u : V} {n : Nat}
      (h : Matches ⟨.vote n,[a,u]⟩ w) : u = v := by
    have safe := safetyVM hb he
    have vote : ⟪w⟫ ⊨[safeModel r M] (safeSymbols r M).vote a u n :=
      ofEvent_iff.mpr ⟨h,hw⟩
    obtain ⟨z,hz,hp'⟩ := vote_provenance safe.toBaseProtocol (M.time_le_of_mem hw) vote
    exact (hu u ⟨z,M.history.time_subset hw z hz,hp'⟩).trans hv.symm
  have no_trigger {w} (hw : w ∈ M.history.val) (C : Set V) (a : V)
      (h : Matches ((Action.trigger C a : Action V r).atom code) w) : False := by
    obtain ⟨_,i,j,x,y,n,k,_,_,hne,_,_,hx,hy⟩ := permitted_of_matches (hb w hw) (a := .trigger C a) h
    obtain ⟨e,he,heE⟩ := seen_iff.mp hx
    obtain ⟨f,hf',hfE⟩ := seen_iff.mp hy
    exact hne ((vote_val (M.history.time_subset hw e he) heE).trans
      (vote_val (M.history.time_subset hw f hf') hfE).symm)
  have echo (q : P) (hq : Live r M q) :
      OccursAt M q (Formula.ofEvent ⟨.echo,[v]⟩) := by
    have τ := terminal_spec hf hq
    by_cases had : ∃ u, Own (here hf q hq) q ⟨.echo,[u]⟩
    · obtain ⟨u,hu'⟩ := had
      obtain ⟨e,he',heq,hE⟩ := own_iff.mp hu'
      have heM := M.history.time_subset τ.1 e he'
      have prem := permitted_of_matches (hb e heM) (a := .echo u) hE
      obtain ⟨z,hz,hZ⟩ := seen_iff.mp prem.1
      have hzM := M.history.time_subset heM z hz
      have huv := (hu u ⟨z,hzM,ofEvent_iff.mpr ⟨hZ,hzM⟩⟩).trans hv.symm
      exact huv ▸ ⟨e,heM,heq,ofEvent_iff.mpr ⟨hE,heM⟩⟩
    · have none : ∀ u, ¬ Own (here hf q hq) q ⟨.echo,[u]⟩ := fun u h => had ⟨u,h⟩
      have ob := disseminate_seen hf hq (E := ⟨.propose,[v]⟩) ⟨s,hs,hsl,t,ht,hpv⟩
      exact present_iff.mp (saturate hf hq (.echo v) trivial ⟨⟨ob,fun u h => (none u h).elim⟩,none⟩)
  apply ascend hf bound good hQ hl (p := p) (hp := hp)
  · intro q hq
    have τ := terminal_spec hf (hl q hq)
    constructor
    · intro n a u ho _ hne
      obtain ⟨e,he',_,hE⟩ := own_iff.mp ho
      exact (hne (vote_val (M.history.time_subset τ.1 e he') hE)).elim
    · intro C _ ho
      obtain ⟨e,he',_,hE⟩ := own_iff.mp ho
      have heM := M.history.time_subset τ.1 e he'
      obtain ⟨a,ha⟩ := permitted_of_matches (hb e heM) (a := .seal C) hE
      obtain ⟨t,ht',hT⟩ := seen_iff.mp ha
      exact no_trigger (M.history.time_subset heM t ht') C a hT
  · intro q hq
    exact Or.inl (live_quorum_cert hf (hl q hq) hQ hl (fun z hz => echo z (hl z hz)))

def SharedTag (hf : Fair code r M) (C : Set V) : Prop :=
  ∃ q, ∃ hq : Live r M q, ∃ k, Seen (here hf q hq) ((Action.trigger C k : Action V r).atom code)

theorem visible_tag (hf : Fair code r M) {C : Set V} (tag : SharedTag hf C) {p} (hp : Live r M p) :
    ∃ k, Seen (here hf p hp) ((Action.trigger C k : Action V r).atom code) := by
  obtain ⟨q,hq,k,seen⟩ := tag
  exact ⟨k,gossip hf hp hq seen⟩

theorem recovery_finish (hf : Fair code r M) {b v : V} {C : Set V}
    (valid : C ⊆ code.targets) (tag : SharedTag hf C) (hC : b ∈ C)
    {Q : Set P} (hQ : Q ∈ (M.learner b).quorums) (hl : ∀ q ∈ Q, Live r M q)
    (ready : ∀ q ∈ Q, OccursAt M q (Formula.ofEvent ((Action.readyR C v : Action V r).atom code)))
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) :=
  present_iff.mp (saturate hf hp (.deliver b v) (valid hC) ⟨Or.inr
    ⟨C,hC,visible_tag hf tag hp,b,hC,live_quorum_cert hf hp hQ hl ready⟩,trivial⟩)

theorem sealed_recovery (hf : Fair code r M) {b v : V} {C : Set V}
    (valid : C ⊆ code.targets) (tag : SharedTag hf C) (hC : b ∈ C)
    {Q : Set P} (hQ : Q ∈ (M.learner b).quorums) (hl : ∀ q ∈ Q, Live r M q)
    (nominates : ∀ q (hq : Live r M q), Cert M.learner (here hf q hq) b
      ((Action.seal C : Action V r).atom code) → handoff code M.learner r (here hf q hq) C v)
    (unique_echo : ∀ {e}, e ∈ M.history.val → ∀ u,
      Matches ((Action.echoR C u : Action V r).atom code) e → u = v)
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) := by
  have seals q (hq : q ∈ Q) := present_iff.mp (saturate hf (hl q hq) (.seal C) valid
    ⟨visible_tag hf tag (hl q hq),trivial⟩)
  have echoes (q) (hq : q ∈ Q) : OccursAt M q (Formula.ofEvent ((Action.echoR C v : Action V r).atom code)) := by
    let H := here hf q (hl q hq)
    by_cases prev : ∃ u, Own H q ((Action.echoR C u : Action V r).atom code)
    · obtain ⟨u,hu⟩ := prev
      obtain ⟨e,he',heq,heE⟩ := own_iff.mp hu
      have heM := M.history.time_subset (terminal_spec hf (hl q hq)).1 e he'
      exact unique_echo heM u heE ▸ ⟨e,heM,heq,ofEvent_iff.mpr ⟨heE,heM⟩⟩
    · have absent : ∀ u, ¬ Own H q ((Action.echoR C u : Action V r).atom code) :=
        fun u hu => prev ⟨u,hu⟩
      have cert := live_quorum_cert hf (hl q hq) hQ hl seals
      exact present_iff.mp (saturate hf (hl q hq) (.echoR C v) valid
        ⟨⟨nominates q (hl q hq) cert,fun u hu => (absent u hu).elim⟩,absent⟩)
  apply recovery_finish hf valid tag hC hQ hl _ hp
  intro q hq
  exact present_iff.mp (saturate hf (hl q hq) (.readyR C v) valid
    ⟨Or.inl ⟨b,hC,live_quorum_cert hf (hl q hq) hQ hl echoes⟩,trivial⟩)

/-- A decision signer in the live target quorum exists, without requiring observation
of that signer's particular tuple or even dissemination of its identity. -/
theorem live_signer (he : Env (budgetSymbols code r) M) {a b : V}
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    {Q : Set P} (hQ : Q ∈ (M.learner b).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {E : (signature V).EventType}
    (hs : signs M.learner a (fun e => e ∈ M.history.val ∧ Matches E e)) :
    ∃ q, Live r M q ∧ OccursAt M q (Formula.ofEvent E) := by
  obtain ⟨U,hU,source⟩ := hs
  let z : P := Classical.ofNonempty
  have hi := he.1.correlationSeq (PreHistory.happensBeforeEq_refl _) (corr z)
  obtain ⟨q,⟨hqu,hqb⟩,_⟩ := (sat_diamond_pair_iff M (finalWorld M z) a b Formula.seq).mp hi U hU Q hQ
  obtain ⟨e,hp,hm,hE⟩ := source q hqu
  exact ⟨q,hl q hqb,e,hm,hp,ofEvent_iff.mpr ⟨hE,hm⟩⟩

theorem normal_no_tag (bound : ∀ b ∈ code.targets, code.rank b ≤ r) (hb : Executions code r M) (he : Env (budgetSymbols code r) M) (hf : Fair code r M)
    (rows : ∀ p h a b, corrOf (symbols r).toBase M p h a b → b ∈ code.targets)
    {a b v : V} (good : b ∈ code.targets) {n : Nat} (hn : code.rank a ≤ n)
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    {Q : Set P} (hQ : Q ∈ (M.learner b).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {q : P} (hq : Live r M q) (hsrc : OccursAt M q (Formula.ofEvent ⟨.vote n,[a,v]⟩))
    (none : ∀ C, b ∈ C → ¬ SharedTag hf C)
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) := by
  have ba (z) (hz : Live r M z) : (here hf z hz).row b a := by
    have ht := terminal_spec hf hz
    have h := he.2 (PreHistory.happensBeforeEq_refl _) (corr z) (u := terminal hf z hz) ht.1
    have hs := he.1.correlationSymm (M.time_le_of_mem ht.1) h
    change corrOf (symbols r).toBase M z _ _ _
    exact (congrArg (fun p => corrOf (symbols r).toBase M p (terminal hf z hz).time b a) ht.2.1) ▸ hs
  have roweq (z) (hz : Live r M z) : (here hf z hz).row b = (here hf z hz).row a := by
    have ht := terminal_spec hf hz
    let t := terminal hf z hz
    have hr (i j : V) : (here hf z hz).row i j ↔
        Correlated M (symbols r).correlationSymb t i j := by
      change corrOf (symbols r).toBase M z _ i j ↔ corrOf (symbols r).toBase M t.place _ i j
      rw [show t.place = z from ht.2.1]
    have hab := (hr b a).mp (ba z hz)
    have pos := M.time_le_of_mem ht.1
    funext j
    exact propext ⟨fun x => (hr a j).mpr (he.1.correlationTrans pos (he.1.correlationSymm pos hab) ((hr b j).mp x)),
      fun x => (hr b j).mpr (he.1.correlationTrans pos hab ((hr a j).mp x))⟩
  have ab (z) (hz : Live r M z) : (here hf z hz).row a b := by
    have ht := terminal_spec hf hz
    have hh := he.2 (PreHistory.happensBeforeEq_refl _) (corr z) (u := terminal hf z hz) ht.1
    change corrOf (symbols r).toBase M z _ _ _
    exact (congrArg (fun p => corrOf (symbols r).toBase M p (terminal hf z hz).time a b) ht.2.1) ▸ hh
  apply ascend hf bound good hQ hl _ _ hp
  · intro z hz
    have t := terminal_spec hf (hl z hz)
    constructor
    · intro m k u own bk hne
      by_cases low : m < n
      · exact ⟨a,n,low,ba z (hl z hz),disseminate hf (hl z hz) hq hsrc⟩
      · let C := (here hf z (hl z hz)).row a
        have action : Enabled code M.learner z (here hf z (hl z hz)) (.trigger C a : Action V r) := by
          refine ⟨⟨rfl,a,k,v,u,n,m,(Eq.mp (congrFun (roweq z (hl z hz)) a) (ba z (hl z hz))),(Eq.mp (congrFun (roweq z (hl z hz)) k) bk),Ne.symm hne,hn,by omega,
            disseminate hf (hl z hz) hq hsrc,?_⟩,trivial⟩
          obtain ⟨s,hs,_,he'⟩ := own
          exact ⟨s,hs,he'⟩
        have performed := present_iff.mp (saturate hf (hl z hz) (.trigger C a) ⟨rows _ _ _,rows _ _ _ _ (ba z (hl z hz))⟩ action)
        exact (none C (ab z (hl z hz)) ⟨z,hl z hz,a,disseminate hf (hl z hz) (hl z hz) performed⟩).elim
    · intro C hC own
      obtain ⟨s,hs,_,hE⟩ := own_iff.mp own
      have hsm := M.history.time_subset t.1 s hs
      obtain ⟨k,hk⟩ := permitted_of_matches (hb s hsm) (a := .seal C) hE
      obtain ⟨e,he',heE⟩ := seen_iff.mp hk
      have het := accessible_trans (M.time_le_of_mem t.1) he' hs
      exact none C hC ⟨z,hl z hz,k,seen_iff.mpr ⟨e,het,heE⟩⟩
  · exact fun z hz => Or.inr ⟨a,n,ba z (hl z hz),disseminate hf (hl z hz) hq hsrc⟩

theorem here_eq_ctx (hf : Fair code r M) {p} (hp : Live r M p) :
    here hf p hp = ctx r M (terminal hf p hp) :=
  congrArg (fun q => view (corrOf (symbols r).toBase M) q (terminal hf p hp).time)
    (terminal_spec hf hp).2.1.symm

theorem livenessTwo (bound : ∀ b ∈ code.targets, code.rank b ≤ r) (hb : Executions code r M) (he : Env (budgetSymbols code r) M) (hf : Fair code r M)
    (rows : ∀ p h a b, corrOf (symbols r).toBase M p h a b → b ∈ code.targets)
    {a b v : V} (good : b ∈ code.targets) (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Live r M q)
    (hdel : Occurs M ((symbols r).deliverSlow a v))
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) := by
  obtain ⟨Q,hQ,hl⟩ := hQ
  obtain ⟨d,hd,hE⟩ := hdel
  have perm := permitted_of_matches (hb d hd) (a := .deliver a v) (ofEvent_iff.mp hE).1
  rcases perm with ⟨band,U,hU,hsg⟩ | ⟨C,ha,⟨l,hseen⟩,k,hk,U,hU,hsg⟩
  · have source : GlobalCert M code.rank band a v := by
      refine ⟨U,hU,fun q hq => ?_⟩
      obtain ⟨u,hp,hu,hs⟩ := hsg q hq
      exact ⟨u,hp,M.history.time_subset hd u hu.1,hs⟩
    by_cases triggered : ∃ C, b ∈ C ∧ SharedTag hf C
    · obtain ⟨C,hbC,tag⟩ := triggered
      obtain ⟨z,hz,l,hseen⟩ := tag
      obtain ⟨t,ht,htE⟩ := seen_iff.mp hseen
      have htM := M.history.time_subset (terminal_spec hf hz).1 t ht
      have glob : ∃ t ∈ M.history.val, ∃ a, Matches ((Action.trigger C a : Action V r).atom code) t :=
        ⟨t,htM,l,htE⟩
      have haC : a ∈ C := by
        rw [← final_class hb he htM htE p hbC]
        exact (stripLive_correlated M _ _ b a).mpr
          (he.1.correlationSymm (PreHistory.happensBeforeEq_refl _) (corr p))
      have valid := (qualified_of_matches (hb t htM) (a := .trigger C _) htE).1
      apply sealed_recovery hf valid ⟨z,hz,l,hseen⟩ hbC hQ hl _ _ hp
      · intro q hq hc
        rw [here_eq_ctx hf hq] at hc ⊢
        exact handoff_decided hb he haC hbC source glob (terminal_spec hf hq).1 hc
      · exact fun heM u hE => echoR_agrees_decided hb he haC source glob heM hE
    · have ss : ∃ n, code.rank a ≤ n ∧ signs M.learner a (fun e => e ∈ M.history.val ∧ Matches ⟨.vote n,[a,v]⟩ e) := by
        cases band with
        | high => exact ⟨code.rank a+1,by omega,source⟩
        | direct =>
          refine ⟨code.rank a,Nat.le_refl _,U,hU,fun q hq => ?_⟩
          obtain ⟨u,hp,hu,hs⟩ := hsg q hq
          exact ⟨u,hp,M.history.time_subset hd u hu.1,hs.1⟩
      obtain ⟨n,hn,ss⟩ := ss
      obtain ⟨q,hq,hvote⟩ := live_signer he corr hQ hl ss
      exact normal_no_tag bound hb he hf rows good hn corr hQ hl hq hvote (fun C hC tag => triggered ⟨C,hC,tag⟩) hp
  · obtain ⟨t,ht,htE⟩ := seen_iff.mp hseen
    have htM := M.history.time_subset hd t ht
    have hbC : b ∈ C := by
      rw [← final_class hb he htM htE p ha]
      exact (stripLive_correlated M _ _ a b).mpr (corr p)
    have kb (z : P) : Correlated M (symbols r).correlationSymb (finalWorld M z) k b := by
      apply (stripLive_correlated M _ _ k b).mp
      exact final_pair hb he ⟨t,htM,l,htE⟩ z k hk b hbC
    have ss : signs M.learner k (fun u => u ∈ M.history.val ∧
        Matches ((Action.readyR C v : Action V r).atom code) u) := by
      refine ⟨U,hU,fun q hq => ?_⟩
      obtain ⟨u,hp,hu,hs⟩ := hsg q hq
      exact ⟨u,hp,M.history.time_subset hd u hu.1,hs⟩
    obtain ⟨q,hq,hready⟩ := live_signer he kb hQ hl ss
    have hroom := disseminate hf hp hq hready
    rw [here_eq_ctx hf hp] at hroom
    obtain ⟨l,htag⟩ := ready_trigger hb (M.time_le_of_mem (terminal_spec hf hp).1) hroom
    have tag : SharedTag hf C := ⟨p,hp,l,(here_eq_ctx hf hp).symm ▸ htag⟩
    have valid := (qualified_of_matches (hb t htM) (a := .trigger C _) htE).1
    apply recovery_finish hf valid tag hbC hQ hl _ hp
    intro z hz
    exact present_iff.mp (saturate hf (hl z hz) (.readyR C v) valid
      ⟨Or.inr (disseminate hf (hl z hz) hq hready),trivial⟩)

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Progress.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessOne
/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Progress.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessTwo

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Progress
