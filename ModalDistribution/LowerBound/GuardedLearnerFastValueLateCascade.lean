import ModalDistribution.LowerBound.GuardedLearnerFastValueContext
import ModalDistribution.LowerBound.GuardedLearnerFastValueProgress

/-! # Cascade from a generated guarded recovery decision

A quorum intersection exposes a live supporting tuple. Its checked guard
supplies the target learner's guard at the normalized visible history.
The ranked and frozen branches then use finite saturation.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (view Matches Seen Own Cert signs seen_iff own_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open FiniteFrontierExtension ExposureSeedSafety
open Progress (VisibleTag)
open GuardedLearnerFast.Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}
variable {A G : Hist P V} {live participants : List P} {M : Model (signature V) P}
variable {learners values : List V} {classes : List (Set V)}

/-- A globally certified event has an exact visible signer when the target
has a live quorum and the two learners remain correlated. -/
theorem Context.live_signer (ctx : Context cfg A G live participants M learners values classes)
    {a b : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums)
    (qlive : ∀ q ∈ Q, q ∈ live) {E : (signature V).EventType}
    (signed : signs cfg.topology a (fun e => e ∈ M.history.val ∧ Matches E e)) :
    ∃ q ∈ live, ∃ e ∈ (normalized A G live).val, e.place = q ∧ Matches E e := by
  obtain ⟨U,sourceQuorum,source⟩ := signed
  let z : P := Classical.ofNonempty
  have intersection := ctx.valid.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) (edge z)
  obtain ⟨q,⟨qU,qQ⟩,_⟩ := (sat_diamond_pair_iff M (finalWorld M z) a b Formula.seq).mp
    intersection U (ctx.valid.2.1.symm ▸ sourceQuorum) Q (ctx.valid.2.1.symm ▸ quorum)
  obtain ⟨e,author,member,label⟩ := source q qU
  exact ⟨q,qlive q qQ,e,ctx.liveAtom e member (author ▸ qlive q qQ) E label,author,label⟩

/-- A recovery ready fact traces to a same-value normal supporting vote
whose learner belongs to that frozen class. -/
theorem ready_source_vote {H : Hist P V}
    (fresh : Fresh cfg) (rules : Rules cfg H) {C : Set V} {v : V}
    (ready : ∃ e ∈ H.val,
      Matches ((Action.readyR C v : Action V cfg.ceiling).atom cfg.classCode cfg.tag) e) :
    ∃ e ∈ H.val, ∃ a ∈ C, ∃ n,
      Matches (⟨.vote n,[a,v]⟩ : (signature V).EventType) e := by
  let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) H
  let p : P := Classical.ofNonempty
  have possible : (finalWorld N p).time ⪯ N.history.val := PreHistory.happensBeforeEq_refl _
  obtain ⟨e,inside,label⟩ := ready
  obtain ⟨a,inClass,Q,quorum,echoes⟩ := LearnerEchoRecoverySafety.ready_origin
    (recoveryRules fresh rules (M := N) rfl) possible ⟨e,inside,inside,label⟩
  obtain ⟨q,member,_⟩ := (N.learner a).pairwiseInter quorum quorum
  obtain ⟨f,prior,_,echo⟩ := echoes q member
  have fH : f ∈ H.val := prior
  obtain ⟨R,reports,_,nomination⟩ :=
    (auxiliary_rule cfg fresh rules fH (act := .echoR C v) trivial echo.2).1
  have source : ∃ d, Reported cfg C R d v := by
    rcases nomination with high | ⟨_,direct⟩
    · exact ⟨.high,high⟩
    · exact ⟨.direct,direct⟩
  obtain ⟨d,t,reported,s,before,_,b,linked,support⟩ := source
  have tH : t ∈ H.val := H.time_subset fH t (reports t reported).1.1
  have sH : s ∈ H.val := H.time_subset tH s before
  cases d with
  | high => exact ⟨s,sH,b,linked,cfg.rank b+1,support⟩
  | direct => exact ⟨s,sH,b,linked,cfg.rank b,support.1⟩

/-- Handoff nomination only needs the visible report history to be a
hereditary subset of the global history, not an existing global event past. -/
theorem handoff_decided_at_history {H : Hist P V}
    (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation)
    (env : HBB4.Env cfg.symbols M) (sub : H.val ⊆ M.history.val)
    {C : Set V} {a b v : V} (sourceMember : a ∈ C) (targetMember : b ∈ C)
    {d : HBB4.FrozenRecovery.Band} (cert : GlobalCert cfg M d a v)
    (trigger : ∃ t ∈ M.history.val, ∃ c,
      Matches ((Action.trigger C c : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t)
    (p : P)
    (sealedCert : Cert cfg.topology (view cfg.correlation p H.val) b
      ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag)) :
    Handoff cfg (view cfg.correlation p H.val) C v := by
  let R := fun t : World P (signature V).EventType =>
    t ∈ (view cfg.correlation p H.val).evidence ∧
      Matches ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t
  have quorum : ∃ b ∈ C, signs cfg.topology b R := ⟨b,targetMember,sealedCert⟩
  let final := finalWorld M p
  have possible : final.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have reports : Seals cfg final C R := fun t ht => ⟨sub t ht.1.1,ht.2⟩
  have nomination := (LearnerEchoRecoverySafety.handoff_iff_decided
    (vote_rules fresh rules topology correlation env) env possible (fun c _ => depth_bound env c)
    (final_pair fresh rules topology correlation env trigger p)
    (cast_handoff fresh rules topology reports quorum) sourceMember
    ((raw_cert topology possible).mpr cert)).mpr rfl
  exact ⟨R,fun _ ht => ht,quorum,(cast_nomination topology possible reports).mp nomination⟩

/-- Every generated slow decision forces each correlated protected learner
with a live quorum to deliver at the saturated visible history. -/
theorem Context.late_cascade (ctx : Context cfg A G live participants M learners values classes)
    {d : World P (signature V).EventType} (memberD : d ∈ M.history.val)
    {a b v : V}
    (permission : Permitted cfg d.place ⟨d.time,M.history.time_hered memberD⟩ (.deliver a v))
    (value : v ∈ values)
    (memberB : b ∈ cfg.learners)
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums) (qlive : ∀ q ∈ Q, q ∈ live) :
    ∀ p ∈ live, Present cfg (normalized A G live) p (.deliver b v) := by
  classical
  let H := normalized A G live
  have env : HBB4.Env cfg.symbols M := ctx.valid.1
  have liveQuorum : ∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live := ⟨Q,quorum,qlive⟩
  rcases permission.2.2 with ⟨band,U,sourceQuorum,source⟩ |
    ⟨C,sourceMember,⟨l,trigger⟩,c,inClass,U,sourceQuorum,source⟩
  · have globalCert : GlobalCert cfg M band a v := by
      refine ⟨U,sourceQuorum,?_⟩
      intro q inside
      obtain ⟨e,author,before,support⟩ := source q inside
      exact ⟨e,author,M.history.time_subset memberD e before.1,support⟩
    have signed : ∃ n, cfg.rank a ≤ n ∧
        signs cfg.topology a (fun e => e ∈ M.history.val ∧ Matches ⟨.vote n,[a,v]⟩ e) := by
      cases band with
      | high => exact ⟨cfg.rank a+1,by omega,globalCert⟩
      | direct =>
        refine ⟨cfg.rank a,Nat.le_refl _,U,sourceQuorum,?_⟩
        intro q inside
        obtain ⟨e,author,before,support⟩ := source q inside
        exact ⟨e,author,M.history.time_subset memberD e before.1,support.1⟩
    obtain ⟨n,rank,signed⟩ := signed
    obtain ⟨q,liveQ,e,eH,_,label⟩ := ctx.live_signer edge quorum qlive signed
    have guard : cfg.guarded H b v := ctx.guard_from_vote eH label memberB (ctx.rowGlobalToH edge) liveQuorum
    have safe : Safe cfg.seed H cfg.topology cfg.correlation cfg.budget b v := ctx.laws.safe H b v guard
    by_cases tagged : ∃ C, b ∈ C ∧ VisibleTag cfg H C
    · obtain ⟨C,targetMember,tag⟩ := tagged
      obtain ⟨t,tH,k,tagLabel⟩ := tag
      have globalTag : ∃ t ∈ M.history.val, ∃ k,
          Matches ((Action.trigger C k : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t :=
        ⟨t,ctx.subH t tH,k,tagLabel⟩
      have aC : a ∈ C := by
        let p : P := Classical.ofNonempty
        rw [← final_class ctx.fresh ctx.rules ctx.valid.2.1 ctx.valid.2.2 env
          (ctx.subH t tH) tagLabel p targetMember]
        exact env.1.correlationSymm (PreHistory.happensBeforeEq_refl _) (edge p)
      apply Progress.sealed_recovery ctx.saturated ctx.names value
        (ctx.class_member memberB targetMember ⟨t,tH,k,tagLabel⟩) memberB safe ⟨t,tH,k,tagLabel⟩
        targetMember quorum qlive
      · intro p _ seals
        exact handoff_decided_at_history ctx.fresh ctx.rules ctx.valid.2.1 ctx.valid.2.2 env
          ctx.subH aC targetMember globalCert globalTag p seals
      · intro f fH u echo
        exact echoR_agrees_decided ctx.fresh ctx.rules ctx.valid.2.1 ctx.valid.2.2 env
          aC globalCert globalTag (ctx.subH f fH) echo
    · exact Progress.normal_no_tag ctx.saturated ctx.fresh ctx.rulesH ctx.validH rank ctx.names value ctx.rows
        (ctx.bound b memberB) memberB guard safe (ctx.rowGlobalToH edge) quorum qlive
        ⟨e,eH,label⟩ (fun C linked tag => tagged ⟨C,linked,tag⟩)
  · obtain ⟨t,before,tagLabel⟩ := seen_iff.mp trigger
    have tM := M.history.time_subset memberD t before
    have globalTag : ∃ t ∈ M.history.val, ∃ l,
        Matches ((Action.trigger C l : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t :=
      ⟨t,tM,l,tagLabel⟩
    have targetMember : b ∈ C := by
      let p : P := Classical.ofNonempty
      rw [← final_class ctx.fresh ctx.rules ctx.valid.2.1 ctx.valid.2.2 env tM tagLabel p sourceMember]
      exact edge p
    have cb : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) c b := by
      intro p
      exact final_pair ctx.fresh ctx.rules ctx.valid.2.1 ctx.valid.2.2 env globalTag p
        c inClass b targetMember
    have signed : signs cfg.topology c (fun e => e ∈ M.history.val ∧
        Matches ((Action.readyR C v : Action V cfg.ceiling).atom cfg.classCode cfg.tag) e) := by
      refine ⟨U,sourceQuorum,?_⟩
      intro q inside
      obtain ⟨e,author,before,label⟩ := source q inside
      exact ⟨e,author,M.history.time_subset memberD e before.1,label⟩
    obtain ⟨q,_,r,rH,_,readyLabel⟩ := ctx.live_signer cb quorum qlive signed
    obtain ⟨e,eH,k,kC,n,voteLabel⟩ := ready_source_vote ctx.fresh ctx.rulesH ⟨r,rH,readyLabel⟩
    have kb : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) k b := by
      intro p
      exact final_pair ctx.fresh ctx.rules ctx.valid.2.1 ctx.valid.2.2 env globalTag p k kC b targetMember
    have guard : cfg.guarded H b v := ctx.guard_from_vote eH voteLabel memberB (ctx.rowGlobalToH kb) liveQuorum
    have safe : Safe cfg.seed H cfg.topology cfg.correlation cfg.budget b v := ctx.laws.safe H b v guard
    let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) H
    have visibleReady (p : P) : Seen (view cfg.correlation p H.val)
        ((Action.readyR C v : Action V cfg.ceiling).atom cfg.classCode cfg.tag) :=
      seen_iff.mpr ⟨r,rH,readyLabel⟩
    have visibleTag : VisibleTag cfg H C := by
      let p : P := Classical.ofNonempty
      obtain ⟨k,seen⟩ := ready_trigger ctx.fresh ctx.rulesH (M := N) rfl
        (w := finalWorld N p) (PreHistory.happensBeforeEq_refl _) (visibleReady p)
      obtain ⟨s,sH,label⟩ := seen_iff.mp seen
      exact ⟨s,sH,k,label⟩
    apply Progress.recovery_finish ctx.saturated ctx.names value memberB safe visibleTag targetMember quorum
    intro p inside
    exact ctx.saturated p (qlive p inside) (.readyR C v) (ctx.class_member memberB targetMember visibleTag) value (Or.inr (visibleReady p))

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion.Context.late_cascade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Context.late_cascade

end ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion
