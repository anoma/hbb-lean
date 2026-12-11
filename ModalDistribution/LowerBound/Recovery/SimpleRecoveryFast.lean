import ModalDistribution.LowerBound.Recovery.SimpleRecoveryLiveness

/-! # The fast path of the simplified recovery protocol

The fast delivery of `ThyHBB4C` is kept: its permission, its agreement with
slow and fast deliveries under the `seqQuorum` premise, its obligation and
its two liveness properties.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery (Row)
open FrozenRecovery.Concrete (Matches safeSymbols safeModel)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]
variable {B : L → Nat} {r : Nat} {M : Model (Sig L X) P}

/-- No changed fast guard is hidden in the recovery construction. -/
theorem fast_permission_iff {w : World P (Sig L X).EventType}
    (hw : w.time ⪯ M.history.val) (a : L) (v : X) :
    Permitted M.learner B w.place (ctx r M w) (.fast a v : Action L X r) ↔
      (⟪w⟫ ⊨[M] (symbols r).seqEchoes (.inr v)) := by
  rw [sequentialEchoes_iff]
  constructor
  · intro h q hq
    obtain ⟨t,ht,hp,he⟩ := own_iff.mp (h q hq)
    exact ⟨t,ht,hp,ofEvent_iff.mpr ⟨he,past_mem hw ht⟩⟩
  · intro h q hq
    obtain ⟨t,ht,hp,he⟩ := h q hq
    exact own_iff.mpr ⟨t,ht,hp,(ofEvent_iff.mp he).1⟩

theorem fast_echoes (hb : Executions B r M)
    {d : World P (Sig L X).EventType} (hd : d ∈ M.history.val) {a v : Val L X}
    (hv : ⟪d⟫ ⊨[M] (symbols r).deliverFast a v) :
    SequentialEchoes (safeModel r M) (safeSymbols r M) d v := by
  obtain ⟨l,x,rfl,rfl⟩ := fast_inv (hb d hd) (ofEvent_iff.mp hv).1
  have hp := permitted_of_matches (hb d hd) (a := .fast l x) (ofEvent_iff.mp hv).1
  intro q hq
  obtain ⟨t,ht,htq,he⟩ := own_iff.mp (hp q hq)
  exact ⟨t,ht,htq,ofEvent_iff.mpr ⟨he,M.history.time_subset hd t ht⟩⟩

theorem fast_echoes_final (hb : Executions B r M) {a v : Val L X}
    (hv : Occurs M ((symbols r).deliverFast a v)) (p : P) :
    SequentialEchoes (safeModel r M) (safeSymbols r M) (finalWorld M p) v := by
  obtain ⟨d,hd,hv⟩ := hv
  exact sequentialEchoes_lift (M := safeModel r M) (w := finalWorld M p)
    (PreHistory.happensBeforeEq_refl _) hd (fast_echoes hb hd hv)

theorem fast_quorum (he : Env (budgetSymbols B r) M) {a b : Val L X}
    (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a) (p : P) :
    SequentialQuorumAt (safeModel r M) a (finalWorld M p) := by
  have hf : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have haa := he.1.correlationTrans hf (hc p) (he.1.correlationSymm hf (hc p))
  exact sequentialQuorumAt_of_seqQuorum (M := M) (σ := symbols r) (w := finalWorld M p)
    hf (hsafe p) haa

/-- A fast value excludes every normal conflicting vote in its final row. -/
theorem vote_value_of_fast (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a b v : Val L X} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v)) (p : P)
    {j u : Val L X} {n : Nat} (hj : Correlated M (symbols r).correlationSymb (finalWorld M p) a j)
    {g : World P (Sig L X).EventType} (hg : g ∈ M.history.val)
    (hE : Matches ⟨.vote n,[j,u]⟩ g) : u = v := by
  exact value_of_echo_unanimity_at (safetyVM hb he).toBaseProtocol (safetyVM hb he).voteMonotone
    (PreHistory.happensBeforeEq_refl _) (fast_quorum he hc hsafe p) (fast_echoes_final hb hv p)
    ((stripLive_correlated M _ _ _ _).mpr hj) ⟨g,hg,ofEvent_iff.mpr ⟨hE,hg⟩⟩

/-- The sender of a seal saw two different values voted for in the row. -/
theorem seal_conflict (hb : Executions B r M) {c : L}
    {s : World P (Sig L X).EventType} (hs : s ∈ M.history.val)
    (hE : Matches ((Action.seal c : Action L X r).atom) s) :
    ∃ (i j : L) (x y : X) (m k : Nat), ∃ e f : World P (Sig L X).EventType,
      (ctx r M s).row (.inl c) (.inl i) ∧ (ctx r M s).row (.inl c) (.inl j) ∧ x ≠ y ∧
      e ∈ M.history.val ∧ f ∈ M.history.val ∧
      Matches ⟨.vote m,[.inl i,.inr x]⟩ e ∧ Matches ⟨.vote k,[.inl j,.inr y]⟩ f := by
  obtain ⟨i,j,x,y,m,k,hi,hj,hxy,_,_,hx,hy⟩ := permitted_of_matches (hb s hs) hE
  obtain ⟨e,he,heE⟩ := seen_iff.mp hx
  obtain ⟨f,hf,hfE⟩ := seen_iff.mp hy
  exact ⟨i,j,x,y,m,k,e,f,hi,hj,hxy,M.history.time_subset hs e he,
    M.history.time_subset hs f hf,heE,hfE⟩

/-- No learner whose final row meets the final fast row can be sealed: the
conflict behind the seal would exhibit two different values in that row. -/
theorem no_seal_of_fast (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a b v : Val L X} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    {c : L} {t : World P (Sig L X).EventType} (ht : t ∈ M.history.val)
    (hT : Matches ((Action.seal c : Action L X r).atom) t)
    (hcb : Row (safeModel r M) (safeSymbols r M) (finalWorld M t.place) (.inl c) b) : False := by
  have vm := safetyVM hb he
  have hf : (finalWorld M t.place).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have rt := row_final hb he ht hT t.place (M.time_le_of_mem ht) (Or.inr rfl)
  obtain ⟨i,j,x,y,n,m,e,f,hi,hj,hxy,heM,hfM,heE,hfE⟩ := seal_conflict hb ht hT
  have hac : Row (safeModel r M) (safeSymbols r M) (finalWorld M t.place) a (.inl c) :=
    vm.correlationTrans hf ((stripLive_correlated M _ _ _ _).mpr (hc t.place))
      (vm.correlationSymm hf hcb)
  have ci : Row (safeModel r M) (safeSymbols r M) (finalWorld M t.place) (.inl c) (.inl i) :=
    rt ▸ row_iff.mpr hi
  have cj : Row (safeModel r M) (safeSymbols r M) (finalWorld M t.place) (.inl c) (.inl j) :=
    rt ▸ row_iff.mpr hj
  have ex := vote_value_of_fast hb he hc hsafe hv t.place
    ((stripLive_correlated M _ _ _ _).mp (vm.correlationTrans hf hac ci)) heM heE
  have ey := vote_value_of_fast hb he hc hsafe hv t.place
    ((stripLive_correlated M _ _ _ _).mp (vm.correlationTrans hf hac cj)) hfM hfE
  exact hxy (Sum.inr.inj (ex.trans ey.symm))

/-- Fast/slow agreement, including a recovery slow decision. -/
theorem agreement_fast_slow (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a b v u : Val L X} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    (hu : Occurs M ((symbols r).deliverSlow b u)) : v = u := by
  obtain ⟨d,hd,hD⟩ := hu
  obtain ⟨b,u,rfl,rfl⟩ := deliver_inv (hb d hd) (ofEvent_iff.mp hD).1
  rcases permitted_of_matches (hb d hd) (a := .deliver b u) (ofEvent_iff.mp hD).1 with
    ⟨band,Q,hQ,h⟩ | ⟨c,k,hbc,_,cert⟩
  · obtain ⟨q,hq,_⟩ := (M.learner (.inl b)).pairwiseInter hQ hQ
    obtain ⟨e,_,he',hE⟩ := h q hq
    have heM := M.history.time_subset hd e he'.1
    cases band with
    | direct => exact (vote_value_of_fast hb he hc hsafe hv d.place (hc d.place) heM hE.1).symm
    | high => exact (vote_value_of_fast hb he hc hsafe hv d.place (hc d.place) heM hE).symm
  · have hd' := M.time_le_of_mem hd
    obtain ⟨t,ht,hT⟩ := seen_iff.mp (ready_seal hb hd' (seen_of_cert cert))
    have htM := M.history.time_subset hd t ht
    have rd := row_final hb he htM hT t.place hd' (Or.inl ht)
    exact (no_seal_of_fast hb he hc hsafe hv htM hT
      (rd ▸ (safetyVM hb he).correlationSymm hd' (row_iff.mpr hbc))).elim

theorem agreement_fast_fast (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a b v u : Val L X} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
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
theorem agreementFast (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a b v u : Val L X} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    (hu : Occurs M ((symbols r).deliver b u)) : v = u := by
  rcases occurs_deliver_iff.mp hu with hs | hf
  · exact agreement_fast_slow hb he hc hsafe hv hs
  · exact agreement_fast_fast hb he hc hsafe hv hf

/-- A historical fast permission at any own actual world remains a terminal
permission, so it incurs the original fast-delivery obligation. -/
theorem fast_forward (hf : Saturated B r M) {p : P} (hp : Concrete.Progress.Live r M p)
    {t : World P (Sig L X).EventType} (ht : t ∈ M.history.val) (htp : t.place = p)
    {a : L} {v : X} (hE : ⟪t⟫ ⊨[M] (symbols r).seqEchoes (.inr v)) :
    OccursAt M p ((symbols r).deliverFast (.inl a) (.inr v)) := by
  have spec := Progress.terminal_spec hf hp
  have hterm : SequentialEchoes M (symbols r) (Progress.terminal hf p hp) (.inr v) := by
    rcases spec.2.2 t ht htp with h | rfl
    · exact sequentialEchoes_lift (M.time_le_of_mem spec.1) h (sequentialEchoes_iff.mp hE)
    · exact sequentialEchoes_iff.mp hE
  apply Progress.present_iff.mp (Progress.saturate hf hp (.fast a v) ?_)
  refine ⟨?_,trivial⟩
  intro q hq
  obtain ⟨e,he',heq,hEe⟩ := hterm q hq
  exact own_iff.mpr ⟨e,he',heq,(ofEvent_iff.mp hEe).1⟩

/-- A fast delivery propagates through every live quorum of every finally
correlated learner, under the unchanged source `seqQuorum` premise. -/
theorem livenessTwoFast (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hf : Saturated B r M) (bound : ∀ b, rk B b ≤ r)
    {a : Val L X} {b : L} {v : X}
    (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a (.inl b))
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hQ : ∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Concrete.Progress.Live r M q)
    (hv : Occurs M ((symbols r).deliverFast a (.inr v)))
    {p : P} (hp : Concrete.Progress.Live r M p) :
    OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  obtain ⟨Q,hQ,hl⟩ := hQ
  have vm := safetyVM hb he
  have echo (q : P) (hq : Concrete.Progress.Live r M q) :
      OccursAt M q (Formula.ofEvent ⟨.echo,[.inr v]⟩) := by
    have seq : isSequential q M.history.val :=
      thyLive_liveSeq hf.1 (t := finalWorld M q) (PreHistory.happensBeforeEq_refl _) hq
    obtain ⟨e,he',heq,hE⟩ := fast_echoes_final hb hv q q seq
    exact ⟨e,he',heq,ofEvent_iff.mpr ⟨(ofEvent_iff.mp hE).1,he'⟩⟩
  apply Progress.ascend hf bound hQ hl (p := p) (hp := hp)
  · intro q hq
    have spec := Progress.terminal_spec hf (hl q hq)
    let t := Progress.terminal hf q (hl q hq)
    have ht : t ∈ M.history.val := spec.1
    have htpos := M.time_le_of_mem ht
    constructor
    · intro n j u ho hj hne
      obtain ⟨g,hg,hG⟩ := seen_iff.mp (Progress.did_seen hf (hl q hq) ho)
      rw [Progress.here_eq_ctx] at hj
      have hj' : Correlated M (symbols r).correlationSymb t (.inl b) (.inl j) := hj
      have hab : Correlated M (symbols r).correlationSymb t a (.inl b) :=
        he.2 (w := finalWorld M t.place) (PreHistory.happensBeforeEq_refl _) (hc t.place) ht
      have haj := he.1.correlationTrans htpos hab hj'
      have val := value_of_echo_unanimity (safetyVM hb he).toBaseProtocol (safetyVM hb he).voteMonotone
        (w := finalWorld M t.place) (PreHistory.happensBeforeEq_refl _)
        (fast_quorum he hc hsafe t.place) (fast_echoes_final hb hv t.place)
        _ htpos (Or.inl ht) rfl hg ((stripLive_correlated M _ _ _ _).mpr haj)
        (ofEvent_iff.mpr ⟨hG,M.history.time_subset ht g hg⟩)
      exact (hne (Sum.inr.inj val)).elim
    · rintro c hbc ⟨e,heM,hep,hE⟩
      have rt := row_final hb he heM hE e.place htpos (spec.2.2 e heM hep)
      have tcb := vm.correlationSymm htpos ((Progress.here_row hf (hl q hq)).mp hbc)
      exact no_seal_of_fast hb he hc hsafe hv heM hE (rt ▸ tcb)
  · intro q hq
    exact Or.inl (Progress.live_quorum_cert hf (hl q hq) hQ hl (fun z hz => echo z (hl z hz)))

theorem everyone_echoes (hb : Executions B r M) (hf : Saturated B r M)
    (hAll : ∀ p : P, Concrete.Progress.Live r M p) {v : X}
    (hUnique : UniqueOccurrence M (symbols r).propose)
    (hProposed : Occurs M ((symbols r).propose (.inr v))) (q : P) :
    OccursAt M q (Formula.ofEvent ⟨.echo,[.inr v]⟩) := by
  obtain ⟨_,_,hu⟩ := hUnique
  have hv := hu (.inr v) hProposed
  have spec := Progress.terminal_spec hf (hAll q)
  by_cases had : ∃ u : X, Did M.history q ⟨.echo,[.inr u]⟩
  · obtain ⟨u,e,heM,heq,hE⟩ := had
    have prem := permitted_of_matches (hb e heM) (a := .echo u) hE
    obtain ⟨z,hz,hZ⟩ := seen_iff.mp prem.1
    have hzM := M.history.time_subset heM z hz
    have huv : u = v := Sum.inr.inj
      ((hu (.inr u) ⟨z,hzM,ofEvent_iff.mpr ⟨hZ,hzM⟩⟩).trans hv.symm)
    exact huv ▸ ⟨e,heM,heq,ofEvent_iff.mpr ⟨hE,heM⟩⟩
  · have none : ∀ u : X, ¬ Did M.history q ⟨.echo,[.inr u]⟩ :=
      fun u h => had ⟨u,h⟩
    obtain ⟨s,hs,hS⟩ := hProposed
    have ob := Progress.disseminate hf (hAll q) (hAll s.place) ⟨s,hs,rfl,hS⟩
    exact Progress.present_iff.mp (Progress.saturate hf (hAll q) (.echo v)
      ⟨⟨ob,fun u h => (none u h).elim⟩,none⟩)

/-- The original all-live, unique-value fast liveness follows from the empty
learner-list instance of the unchanged Knowledge-box scheme. -/
theorem livenessFast (hb : Executions B r M) (hf : Saturated B r M)
    (hAll : ∀ p : P, Concrete.Progress.Live r M p) {a : L} {v : X}
    (hUnique : UniqueOccurrence M (symbols r).propose)
    (hProposed : Occurs M ((symbols r).propose (.inr v))) (p : P) :
    OccursAt M p ((symbols r).deliverFast (.inl a) (.inr v)) := by
  have hbox : ⊨[M] □ᶠ↓[[]] ((symbols r).live ∧ᶠ (symbols r).echo (.inr v)) := by
    intro z
    apply (Sat.boxEmpty M _ _).mpr
    intro q
    obtain ⟨e,he',heq,hE⟩ := everyone_echoes hb hf hAll hUnique hProposed q
    exact (Sat.past M _ _).mpr
      ⟨e,he',heq,Sat.and_intro M e (live_at_event hf.1 (hAll q) he' heq) hE⟩
  have hax := thyLive_knowledgeBox hf.1 [] ((symbols r).echo (.inr v)) (KnowledgeBody.event _)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have known := Sat.imp_elim M _ (Sat.imp_elim M _ hax ((Sat.atEnd M _ _).mpr (hbox p))) (hAll p)
  obtain ⟨t,ht,htp,hAllEcho⟩ := (Sat.sometime M _ _).mp known
  apply fast_forward hf (hAll p) ht htp
  apply sequentialEchoes_iff.mpr
  intro q _
  exact (Sat.past M _ _).mp ((Sat.boxEmpty M t _).mp hAllEcho q)

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple
