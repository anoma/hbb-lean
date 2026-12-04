import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledLiveness

/-! # Original fast contracts with per-learner budgets and arbitrary values

Fast forwarding and termination are required for the protected learner pool,
exactly as in HBB4CLocal. The external fast permission and the seqQuorum safety
premise are unchanged. No finiteness assumption is imposed on proposed values.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery.Pooled (Action)
open FrozenRecovery.Concrete (Matches safeSymbols safeModel)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable {code : Code V} {r : Nat} {M : Model (signature V) P}

/-- No changed fast guard is hidden in the recovery construction. -/
theorem fast_permission_iff {w : World P (signature V).EventType}
    (hw : w.time ⪯ M.history.val) (a v : V) :
    Permitted code M.learner w.place (ctx r M w) (.fast a v : Action V r) ↔
      (⟪w⟫ ⊨[M] (symbols r).seqEchoes v) := by
  rw [sequentialEchoes_iff]
  constructor
  · intro h q hq
    obtain ⟨t,ht,hp,he⟩ := own_iff.mp (h q hq)
    exact ⟨t,ht,hp,ofEvent_iff.mpr ⟨he,past_mem hw ht⟩⟩
  · intro h q hq
    obtain ⟨t,ht,hp,he⟩ := h q hq
    exact own_iff.mpr ⟨t,ht,hp,(ofEvent_iff.mp he).1⟩

theorem fast_echoes (hb : Executions code r M)
    {d : World P (signature V).EventType} (hd : d ∈ M.history.val) {a v : V}
    (hv : ⟪d⟫ ⊨[M] (symbols r).deliverFast a v) :
    SequentialEchoes (safeModel r M) (safeSymbols r M) d v := by
  have hp := permitted_of_matches (hb d hd) (a := .fast a v) (ofEvent_iff.mp hv).1
  intro q hq
  obtain ⟨t,ht,htq,he⟩ := own_iff.mp (hp q hq)
  exact ⟨t,ht,htq,ofEvent_iff.mpr ⟨he,M.history.time_subset hd t ht⟩⟩

theorem fast_echoes_final (hb : Executions code r M) {a v : V}
    (hv : Occurs M ((symbols r).deliverFast a v)) (p : P) :
    SequentialEchoes (safeModel r M) (safeSymbols r M) (finalWorld M p) v := by
  obtain ⟨d,hd,hv⟩ := hv
  exact sequentialEchoes_lift (M := safeModel r M) (w := finalWorld M p)
    (PreHistory.happensBeforeEq_refl _) hd (fast_echoes hb hd hv)

theorem fast_quorum (he : Env (budgetSymbols code r) M) {a b : V}
    (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a) (p : P) :
    SequentialQuorumAt (safeModel r M) a (finalWorld M p) := by
  have hf : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have haa := he.1.correlationTrans hf (hc p) (he.1.correlationSymm hf (hc p))
  exact sequentialQuorumAt_of_seqQuorum (M := M) (σ := symbols r) (w := finalWorld M p)
    hf (hsafe p) haa

/-- A fast value excludes every normal conflicting vote in its final row. -/
theorem vote_value_of_fast (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {a b v : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v)) (p : P)
    {j u : V} {n : Nat} (hj : Correlated M (symbols r).correlationSymb (finalWorld M p) a j)
    {g : World P (signature V).EventType} (hg : g ∈ M.history.val)
    (hE : Matches ⟨.vote n,[j,u]⟩ g) : u = v := by
  exact value_of_echo_unanimity_at (safetyVM hb he).toBaseProtocol (safetyVM hb he).voteMonotone
    (PreHistory.happensBeforeEq_refl _) (fast_quorum he hc hsafe p) (fast_echoes_final hb hv p)
    ((stripLive_correlated M _ _ _ _).mpr hj) ⟨g,hg,ofEvent_iff.mpr ⟨hE,hg⟩⟩

/-- No class intersecting the final fast row can trigger recovery: its trigger
would exhibit two different normal values in that row. -/
theorem no_trigger_of_fast (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {a b v : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    {C : Set V} (hbC : b ∈ C) {t : World P (signature V).EventType}
    (ht : t ∈ M.history.val) {k : V}
    (hT : Matches ((Action.trigger C k : Action V r).atom code) t) : False := by
  have row := final_class hb he ht hT t.place hbC
  have hba := he.1.correlationSymm (PreHistory.happensBeforeEq_refl _) (hc t.place)
  have haC : a ∈ C := by
    rw [← row]
    exact (stripLive_correlated M _ _ _ _).mpr hba
  obtain ⟨_,i,j,x,y,n,m,hi,hj,hxy,_,_,hx,hy⟩ :=
    permitted_of_matches (hb t ht) (a := .trigger C k) hT
  have pair := final_pair hb he ⟨t,ht,k,hT⟩ t.place
  obtain ⟨e,he',heE⟩ := seen_iff.mp hx
  obtain ⟨f,hf,hfE⟩ := seen_iff.mp hy
  have ex := vote_value_of_fast hb he hc hsafe hv t.place
    ((stripLive_correlated M _ _ _ _).mp (pair a haC i hi)) (M.history.time_subset ht e he') heE
  have ey := vote_value_of_fast hb he hc hsafe hv t.place
    ((stripLive_correlated M _ _ _ _).mp (pair a haC j hj)) (M.history.time_subset ht f hf) hfE
  exact hxy (ex.trans ey.symm)

/-- Fast/slow agreement, including a recovery slow decision. -/
theorem agreement_fast_slow (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {a b v u : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    (hu : Occurs M ((symbols r).deliverSlow b u)) : v = u := by
  obtain ⟨d,hd,hD⟩ := hu
  rcases permitted_of_matches (hb d hd) (a := .deliver b u) (ofEvent_iff.mp hD).1 with
    ⟨band,Q,hQ,h⟩ | ⟨C,hbC,⟨k,ht⟩,_⟩
  · obtain ⟨q,hq,_⟩ := (M.learner b).pairwiseInter hQ hQ
    obtain ⟨e,_,he',hE⟩ := h q hq
    have heM := M.history.time_subset hd e he'.1
    cases band with
    | direct => exact (vote_value_of_fast hb he hc hsafe hv d.place (hc d.place) heM hE.1).symm
    | high => exact (vote_value_of_fast hb he hc hsafe hv d.place (hc d.place) heM hE).symm
  · obtain ⟨t,ht,hT⟩ := seen_iff.mp ht
    exact (no_trigger_of_fast hb he hc hsafe hv hbC (M.history.time_subset hd t ht) hT).elim

theorem agreement_fast_fast (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {a b v u : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    (hu : Occurs M ((symbols r).deliverFast b u)) : v = u := by
  let p : P := Classical.ofNonempty
  obtain ⟨Q,hQ,hseq⟩ := fast_quorum he hc hsafe p
  obtain ⟨q,hq,_⟩ := (M.learner a).pairwiseInter hQ hQ
  obtain ⟨e,he',hep,hE⟩ := fast_echoes_final hb hv p q (hseq q hq)
  obtain ⟨f,hf,hfp,hF⟩ := fast_echoes_final hb hu p q (hseq q hq)
  exact echo_unique_of_sequential (safetyVM hb he).toBaseProtocol
    (PreHistory.happensBeforeEq_refl _) (hseq q hq) he' hf hep hfp hE hF

/-- The complete original fast agreement contract. -/
theorem agreementFast (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {a b v u : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    (hu : Occurs M ((symbols r).deliver b u)) : v = u := by
  rcases occurs_deliver_iff.mp hu with hs | hf
  · exact agreement_fast_slow hb he hc hsafe hv hs
  · exact agreement_fast_fast hb he hc hsafe hv hf

/-- A historical fast permission at any own actual world remains a terminal
permission, so it incurs the original fast-delivery obligation. -/
theorem fast_forward (hf : Fair code r M) {p : P} (hp : Concrete.Progress.Live r M p)
    {t : World P (signature V).EventType} (ht : t ∈ M.history.val) (htp : t.place = p)
    {a v : V} (ha : a ∈ code.targets) (hE : ⟪t⟫ ⊨[M] (symbols r).seqEchoes v) :
    OccursAt M p ((symbols r).deliverFast a v) := by
  have spec := Progress.terminal_spec hf hp
  have hterm : SequentialEchoes M (symbols r) (Progress.terminal hf p hp) v := by
    rcases spec.2.2.2 t ht htp with h | rfl
    · exact sequentialEchoes_lift (M.time_le_of_mem spec.1) h (sequentialEchoes_iff.mp hE)
    · exact sequentialEchoes_iff.mp hE
  apply Progress.present_iff.mp (Progress.saturate hf hp (.fast a v) ha ?_)
  refine ⟨?_,trivial⟩
  intro q hq
  obtain ⟨e,he',heq,hEe⟩ := hterm q hq
  exact own_iff.mpr ⟨e,he',heq,(ofEvent_iff.mp hEe).1⟩

/-- A fast delivery propagates through every live quorum of every finally
correlated learner, under the unchanged source `seqQuorum` premise. -/
theorem livenessTwoFast (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    (hf : Fair code r M) (bound : ∀ b ∈ code.targets, code.rank b ≤ r)
    {a b v : V} (good : b ∈ code.targets)
    (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Concrete.Progress.Live r M q)
    (hv : Occurs M ((symbols r).deliverFast a v))
    {p : P} (hp : Concrete.Progress.Live r M p) :
    OccursAt M p ((symbols r).deliverSlow b v) := by
  obtain ⟨Q,hQ,hl⟩ := hQ
  have echo (q : P) (hq : Concrete.Progress.Live r M q) :
      OccursAt M q (Formula.ofEvent ⟨.echo,[v]⟩) := by
    have seq : isSequential q M.history.val :=
      thyLive_liveSeq hf.1 (t := finalWorld M q) (PreHistory.happensBeforeEq_refl _) hq
    obtain ⟨e,he',heq,hE⟩ := fast_echoes_final hb hv q q seq
    exact ⟨e,he',heq,ofEvent_iff.mpr ⟨(ofEvent_iff.mp hE).1,he'⟩⟩
  apply Progress.ascend hf bound good hQ hl (p := p) (hp := hp)
  · intro q hq
    have spec := Progress.terminal_spec hf (hl q hq)
    let t := Progress.terminal hf q (hl q hq)
    have ht : t ∈ M.history.val := spec.1
    have htpos := M.time_le_of_mem ht
    constructor
    · intro n j u ho hj hne
      obtain ⟨g,hg,_,hG⟩ := own_iff.mp ho
      rw [Progress.here_eq_ctx] at hj
      have hj' : Correlated M (symbols r).correlationSymb t b j := hj
      have hab : Correlated M (symbols r).correlationSymb t a b :=
        he.2 (w := finalWorld M t.place) (PreHistory.happensBeforeEq_refl _) (hc t.place) ht
      have haj := he.1.correlationTrans htpos hab hj'
      have val := value_of_echo_unanimity (safetyVM hb he).toBaseProtocol (safetyVM hb he).voteMonotone
        (w := finalWorld M t.place) (PreHistory.happensBeforeEq_refl _)
        (fast_quorum he hc hsafe t.place) (fast_echoes_final hb hv t.place)
        _ htpos (Or.inl ht) rfl hg ((stripLive_correlated M _ _ _ _).mpr haj)
        (ofEvent_iff.mpr ⟨hG,M.history.time_subset ht g hg⟩)
      exact (hne val).elim
    · intro C hbC ho
      obtain ⟨e,he',_,hE⟩ := own_iff.mp ho
      have heM := M.history.time_subset ht e he'
      obtain ⟨k,hk⟩ := permitted_of_matches (hb e heM) (a := .seal C) hE
      obtain ⟨s,hs,hS⟩ := seen_iff.mp hk
      exact no_trigger_of_fast hb he hc hsafe hv hbC (M.history.time_subset heM s hs) hS
  · intro q hq
    exact Or.inl (Progress.live_quorum_cert hf (hl q hq) hQ hl (fun z hz => echo z (hl z hz)))

theorem everyone_echoes (hb : Executions code r M) (hf : Fair code r M)
    (hAll : ∀ p : P, Concrete.Progress.Live r M p) {v : V}
    (hUnique : UniqueOccurrence M (symbols r).propose)
    (hProposed : Occurs M ((symbols r).propose v)) (q : P) :
    OccursAt M q (Formula.ofEvent ⟨.echo,[v]⟩) := by
  obtain ⟨_,_,hu⟩ := hUnique
  have hv := hu v hProposed
  have spec := Progress.terminal_spec hf (hAll q)
  by_cases had : ∃ u, Own (Progress.here hf q (hAll q)) q ⟨.echo,[u]⟩
  · obtain ⟨u,hu'⟩ := had
    obtain ⟨e,he',heq,hE⟩ := own_iff.mp hu'
    have heM := M.history.time_subset spec.1 e he'
    have prem := permitted_of_matches (hb e heM) (a := .echo u) hE
    obtain ⟨z,hz,hZ⟩ := seen_iff.mp prem.1
    have hzM := M.history.time_subset heM z hz
    have huv := (hu u ⟨z,hzM,ofEvent_iff.mpr ⟨hZ,hzM⟩⟩).trans hv.symm
    exact huv ▸ ⟨e,heM,heq,ofEvent_iff.mpr ⟨hE,heM⟩⟩
  · have none : ∀ u, ¬ Own (Progress.here hf q (hAll q)) q ⟨.echo,[u]⟩ := fun u h => had ⟨u,h⟩
    obtain ⟨s,hs,hS⟩ := hProposed
    have ob := Progress.disseminate hf (hAll q) (hAll s.place) ⟨s,hs,rfl,hS⟩
    exact Progress.present_iff.mp (Progress.saturate hf (hAll q) (.echo v) trivial
      ⟨⟨ob,fun u h => (none u h).elim⟩,none⟩)

/-- The original all-live, unique-value fast liveness follows from the empty
learner-list instance of the unchanged Knowledge-box scheme. -/
theorem livenessFast (hb : Executions code r M) (hf : Fair code r M)
    (hAll : ∀ p : P, Concrete.Progress.Live r M p) {a v : V} (ha : a ∈ code.targets)
    (hUnique : UniqueOccurrence M (symbols r).propose)
    (hProposed : Occurs M ((symbols r).propose v)) (p : P) :
    OccursAt M p ((symbols r).deliverFast a v) := by
  have hbox : ⊨[M] □ᶠ↓[[]] ((symbols r).live ∧ᶠ (symbols r).echo v) := by
    intro z
    apply (Sat.boxEmpty M _ _).mpr
    intro q
    obtain ⟨e,he',heq,hE⟩ := everyone_echoes hb hf hAll hUnique hProposed q
    exact (Sat.past M _ _).mpr
      ⟨e,he',heq,Sat.and_intro M e (live_at_event hf.1 (hAll q) he' heq) hE⟩
  have hax := thyLive_knowledgeBox hf.1 [] ((symbols r).echo v) (KnowledgeBody.event _)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have known := Sat.imp_elim M _ (Sat.imp_elim M _ hax ((Sat.atEnd M _ _).mpr (hbox p))) (hAll p)
  obtain ⟨t,ht,htp,hAllEcho⟩ := (Sat.sometime M _ _).mp known
  apply fast_forward hf (hAll p) ht htp ha
  apply sequentialEchoes_iff.mpr
  intro q _
  exact (Sat.past M _ _).mp ((Sat.boxEmpty M t _).mp hAllEcho q)


end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled
