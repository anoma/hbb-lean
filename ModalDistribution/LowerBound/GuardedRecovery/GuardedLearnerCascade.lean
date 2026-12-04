import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerContext
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerProgress
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerPublicSafety

/-! # Fast-to-slow completion with changing visible rows

The fixed live target quorum supplies the public echoes used to determine
all earlier roots in its learner's visible row. Globally hidden forks may
make other participants sequential in the visible history; their public
echoes are not assumed.
-/

namespace ModalDistribution.LowerBound.GuardedLearner.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (view Matches Seen Own seen_iff own_iff)
open FiniteFrontierExtension SeedFamilySafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}

/-- Only the fixed sequential quorum needs public echoes. -/
theorem row_roots_of_public_quorum {N : Model (signature V) P}
    (fresh : Fresh cfg) (fast : cfg.fast = true) (rules : Rules cfg N.history)
    (env : HBB4.Env cfg.symbols N)
    {w : World P (signature V).EventType} (possible : w.time ⪯ N.history.val)
    {a v : V} {Q : Set P} (quorum : Q ∈ (N.learner a).quorums)
    (sequential : ∀ q ∈ Q, isSequential q w.time)
    (publicQ : ∀ q ∈ Q, ∃ f, f ≪ w ∧ f.place = q ∧ PublicEcho N f v) :
    LearnerEchoFastSafety.RowRootValue N cfg.symbols (Root cfg N) w a v := by
  intro e ePossible before b u edge root
  obtain ⟨R,qR,echoes⟩ := root
  obtain ⟨q,member,_⟩ := (sat_diamond_pair_iff N e a b Formula.seq).mp
    (env.1.correlationSeq ePossible edge) Q quorum R qR
  obtain ⟨s,prior,author,echo⟩ := echoes q member.2
  have inPast : s ≪ w := by
    rcases before with before | rfl
    · exact accessible_trans possible prior before
    · exact prior
  obtain ⟨f,fBefore,fAuthor,pub⟩ := publicQ q member.1
  exact public_agreement fresh rules fast q (sequential q member.1) s f inPast fBefore author fAuthor b u v echo pub

variable {A G : Hist P V} {live participants : List P} {M : Model (signature V) P}
variable {learners values : List V} {classes : List (Set V)}

/-- An original fast decision forces slow delivery for every protected
learner with a live quorum, without a source/target correlation premise. -/
theorem Context.fast_cascade (ctx : Context cfg A G live participants M learners values classes)
    (clean : NoFastSeed cfg) {a b v : V} (memberB : b ∈ cfg.learners)
    (delivery : Occurs M ((symbols 0).deliverFast a v))
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums) (qlive : ∀ q ∈ Q, q ∈ live) :
    ∀ p ∈ live, Present cfg (normalized A G live) p (.deliver b v) := by
  let H := normalized A G live
  have fast : cfg.fast = true := by
    obtain ⟨d,dM,delivered⟩ := delivery
    exact (fast_rule clean ctx.rules dM (ofEvent_iff.mp delivered).1).1
  let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) H
  have env : HBB4.Env cfg.symbols N := ctx.validH.1
  have corr := PaddedEcho.run_corr cfg.topology cfg.correlation (∅ : Set P) H
  have echoQ (q : P) (member : q ∈ Q) :
      ∃ e ∈ H.val, e.place = q ∧ e.event = .some ⟨.echo,[v]⟩ := by
    obtain ⟨e,eM,author,echo⟩ := fast_echoes_final clean ctx.rules delivery q (ctx.sequential q (qlive q member))
    have label := (ofEvent_iff.mp echo).1
    exact ⟨e,ctx.liveAtom e eM (author ▸ qlive q member) _ label,author,label⟩
  obtain ⟨q,memberQ,_⟩ := (cfg.topology b).pairwiseInter quorum quorum
  obtain ⟨e,eH,_,label⟩ := echoQ q memberQ
  have guard : cfg.guarded H b v := ctx.guard_from_public eH fast label memberB
  have safe : Safe cfg.seed H cfg.topology cfg.correlation cfg.budget b v := ctx.laws.safe H b v guard
  have roots (p : P) :
      LearnerEchoFastSafety.RowRootValue N cfg.symbols (Root cfg N) (finalWorld N p) b v := by
    apply row_roots_of_public_quorum (N := N) (w := finalWorld N p) ctx.fresh fast ctx.rulesH env
      (PreHistory.happensBeforeEq_refl _)
      quorum (fun q hq => ctx.seqH q (qlive q hq))
    intro q hq
    obtain ⟨f,fH,author,echo⟩ := echoQ q hq
    exact ⟨f,fH,author,ofEvent_iff.mpr ⟨echo,fH⟩⟩
  have voteValue {p : P} {c u : V} {n : Nat}
      (edge : cfg.correlation p H.val b c)
      (seen : ∃ t ∈ H.val, t.event = .some ⟨.vote n,[c,u]⟩) : u = v := by
    obtain ⟨t,tH,vote⟩ := seen
    exact LearnerEchoFastSafety.vote_value_at (vote_rules ctx.fresh ctx.rulesH rfl corr env) env
      (PreHistory.happensBeforeEq_refl _) (roots p)
      ((correlated_iff corr (finalWorld N p) b c).mpr edge)
      ⟨t,tH,ofEvent_iff.mpr ⟨vote,tH⟩⟩
  have noTag : ∀ C, b ∈ C → ¬ Progress.VisibleTag cfg H C := by
    intro C linked tag
    obtain ⟨t,tH,c,tagLabel⟩ := tag
    let p : P := Classical.ofNonempty
    have selfEdge : Correlated N cfg.symbols.correlationSymb (finalWorld N p) b b := by
      change LearnerEchoRecoverySafety.Row N cfg.symbols (finalWorld N p) b b
      rw [final_class ctx.fresh ctx.rulesH rfl corr env tH tagLabel p linked]
      exact linked
    exact LearnerEchoFastSafety.trigger_absent
      (vote_rules ctx.fresh ctx.rulesH rfl corr env) env (PreHistory.happensBeforeEq_refl _)
      (roots p) (depth_bound env) selfEdge linked tH
      (cast_trigger ctx.fresh ctx.rulesH corr tH tagLabel)
  have value : v ∈ values := by
    obtain ⟨d,memberD,labelD⟩ := delivery
    exact ctx.value_of_label memberD (ofEvent_iff.mp labelD).1 (List.mem_cons_of_mem _ List.mem_cons_self)
  apply Progress.ascend ctx.saturated ctx.names value (ctx.bound b memberB) memberB guard safe quorum qlive
  · intro p _
    refine ⟨?_,?_⟩
    · intro n c u own edge different
      obtain ⟨t,tH,_,label⟩ := own_iff.mp own
      exact (different (voteValue edge ⟨t,tH,label⟩)).elim
    · intro C linked own
      obtain ⟨t,tH,_,label⟩ := own_iff.mp own
      obtain ⟨c,trigger⟩ := auxiliary_rule cfg ctx.fresh ctx.rulesH tH (act := .seal C) trivial label
      obtain ⟨s,before,tagLabel⟩ := seen_iff.mp trigger
      exact noTag C linked ⟨s,H.time_subset tH s before,c,tagLabel⟩
  · intro p _
    apply Or.inl
    apply Progress.echo_quorum quorum _ p
    intro q hq
    obtain ⟨f,fH,author,label⟩ := echoQ q hq
    exact ⟨f,fH,author,Or.inr ⟨fast,label⟩⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearner.Completion.Context.fast_cascade'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Context.fast_cascade

end ModalDistribution.LowerBound.GuardedLearner.Completion
