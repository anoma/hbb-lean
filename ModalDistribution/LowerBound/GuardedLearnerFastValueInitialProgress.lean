import ModalDistribution.LowerBound.GuardedLearnerFastValueContext
import ModalDistribution.LowerBound.GuardedLearnerFastValueProgress

/-! # Unique-proposal and exact-seed progress at the normalized history -/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (view Matches Seen Own Cert seen_iff own_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension FiniteContinuationReachability ExposureSeedSafety
open GuardedLearnerFast.Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}
variable {A G : Hist P V} {live participants : List P} {M : Model (signature V) P}
variable {learners values : List V} {classes : List (Set V)}

omit [Nonempty P] in
theorem input_value {H : Hist P V} {v u : V}
    (unique : ∀ w ∈ H.val, ∀ x : V, w.event = .some ⟨.propose,[x]⟩ → x = v)
    {e : World P (signature V).EventType} (member : e ∈ H.val) (input : Input e.time u) : u = v := by
  rcases input with ⟨s,before,label⟩ | ⟨x,y,different,⟨s,before,left⟩,t,prior,right⟩
  · exact unique s (H.time_subset member s before) u label
  · exact (different ((unique s (H.time_subset member s before) x left).trans
      (unique t (H.time_subset member t prior) y right).symm)).elim

theorem unique_echo_value (fresh : Fresh cfg) {H : Hist P V} (rules : Rules cfg H) {v : V}
    (unique : ∀ w ∈ H.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v)
    {e : World P (signature V).EventType} (member : e ∈ H.val) {a u : V}
    (label : e.event = .some (echoAtom a u)) : u = v :=
  input_value unique member (auxiliary_rule cfg fresh rules member (act := .echo a u) trivial label).2.1

theorem unique_public_value (fresh : Fresh cfg) {H : Hist P V} (rules : Rules cfg H) {v : V}
    (unique : ∀ w ∈ H.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v)
    {e : World P (signature V).EventType} (member : e ∈ H.val) {u : V}
    (label : e.event = .some ⟨.echo,[u]⟩) : u = v :=
  input_value unique member (auxiliary_rule cfg fresh rules member (act := .publicEcho u) trivial label).1

theorem unique_root_value (fresh : Fresh cfg) (rules : Rules cfg M.history) {v : V}
    (unique : ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v) :
    LearnerEchoProvenance.RootValue M (Root M) v := by
  intro e _ a u root
  obtain ⟨Q,quorum,members⟩ := root
  obtain ⟨p,hp,_⟩ := (M.learner a).pairwiseInter quorum quorum
  obtain ⟨w,_,_,echo⟩ := members p hp
  obtain ⟨member,left | right⟩ := modelEcho_iff.mp echo
  · exact unique_echo_value fresh rules unique member left
  · exact unique_public_value fresh rules unique member right

theorem unique_vote_value (fresh : Fresh cfg) {H : Hist P V} (rules : Rules cfg H)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ H)) {v : V}
    (unique : ∀ w ∈ H.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v)
    {e : World P (signature V).EventType} (member : e ∈ H.val) {a u : V} {n : Nat}
    (label : e.event = .some ⟨.vote n,[a,u]⟩) : u = v :=
  LearnerEchoProvenance.vote_value
    (vote_rules fresh rules rfl (PaddedEcho.run_corr ..) valid.1)
    (unique_root_value fresh rules unique)
    ((PaddedEcho.run cfg.topology cfg.correlation ∅ H).time_le_of_mem member)
    (ofEvent_iff.mpr ⟨label,member⟩)

theorem Context.no_trigger_of_row_values (ctx : Context cfg A G live participants M learners values classes) {b v : V}
    (only : ∀ e ∈ (normalized A G live).val, ∀ a u n, e.event = .some ⟨.vote n,[a,u]⟩ →
      (∀ p, cfg.correlation p (normalized A G live).val b a) → u = v)
    {C : Set V} (linked : b ∈ C) : ¬ Progress.VisibleTag cfg (normalized A G live) C := by
  rintro ⟨t,member,a,label⟩
  let N := PaddedEcho.run cfg.topology cfg.correlation ∅ (normalized A G live)
  have row (p : P) : cfg.correlation p (normalized A G live).val b = C := by
    have frozen := final_class ctx.fresh ctx.rulesH rfl (PaddedEcho.run_corr ..)
      ctx.validH.1 member label p linked
    have encoded : LearnerEchoRecoverySafety.Row N cfg.symbols (finalWorld N p) b =
        cfg.correlation p (normalized A G live).val b :=
      funext fun c => propext (correlated_iff (PaddedEcho.run_corr ..) (finalWorld N p) b c)
    exact encoded.symm.trans frozen
  obtain ⟨_,i,j,x,y,n,k,hi,hj,different,_,_,left,right⟩ :=
    auxiliary_rule cfg ctx.fresh ctx.rulesH member (act := .trigger C a) trivial label
  obtain ⟨e,before,left⟩ := seen_iff.mp left
  obtain ⟨f,prior,right⟩ := seen_iff.mp right
  have ex := only e ((normalized A G live).time_subset member e before) i x n left
    (fun p => by rw [row p]; exact hi)
  have fy := only f ((normalized A G live).time_subset member f prior) j y k right
    (fun p => by rw [row p]; exact hj)
  exact different (ex.trans fy.symm)

theorem Context.uncontested_finish (ctx : Context cfg A G live participants M learners values classes) {b v : V}
    (member : b ∈ cfg.learners) (guarded : cfg.guarded (normalized A G live) b v)
    (input : Input (normalized A G live).val v) (value : v ∈ values)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums) (qlive : ∀ p ∈ Q, p ∈ live)
    (echoValues : ∀ e ∈ (normalized A G live).val, ∀ a u, e.event = .some (echoAtom a u) →
      (∀ p, cfg.correlation p (normalized A G live).val b a) → u = v)
    (publicValues : ∀ e ∈ (normalized A G live).val, ∀ u,
      e.event = .some ⟨.echo,[u]⟩ → u = v)
    (voteValues : ∀ e ∈ (normalized A G live).val, ∀ a u n, e.event = .some ⟨.vote n,[a,u]⟩ →
      (∀ p, cfg.correlation p (normalized A G live).val b a) → u = v) :
    ∀ p ∈ live, Present cfg (normalized A G live) p (.deliver b v) := by
  have echoes (q : P) (inside : q ∈ Q) : Present cfg (normalized A G live) q (.echo b v) := by
    apply ctx.saturated q (qlive q inside) (.echo b v) (ctx.names b member) value
    refine ⟨member,input,guarded,?_,?_⟩
    · intro a u own related
      obtain ⟨e,insideE,_,label⟩ := own_iff.mp own
      exact (echoValues e insideE a u label (ctx.rowUniformH related)).symm
    · intro u own
      obtain ⟨e,insideE,_,label⟩ := own_iff.mp own
      exact (publicValues e insideE u label).symm
  apply Progress.ascend ctx.saturated ctx.names value (ctx.bound b member) member guarded
    (ctx.laws.safe _ b v guarded) quorum qlive
  · intro q _
    refine ⟨?_,?_⟩
    · intro n a u own related different
      obtain ⟨e,inside,_,label⟩ := own_iff.mp own
      exact (different (voteValues e inside a u n label (ctx.rowUniformH related))).elim
    · intro C linked own
      obtain ⟨e,inside,_,label⟩ := own_iff.mp own
      obtain ⟨a,trigger⟩ := auxiliary_rule cfg ctx.fresh ctx.rulesH inside (act := .seal C) trivial label
      obtain ⟨t,before,tagLabel⟩ := seen_iff.mp trigger
      exact ctx.no_trigger_of_row_values voteValues linked
        ⟨t,(normalized A G live).time_subset inside t before,a,tagLabel⟩
  · intro q _
    apply Or.inl
    apply Progress.echo_quorum quorum _ q
    intro r hr
    obtain ⟨e,inside,author,label⟩ := echoes r hr
    exact ⟨e,inside,author,Or.inl label⟩

theorem Context.happy (ctx : Context cfg A G live participants M learners values classes) {b v : V}
    (member : b ∈ cfg.learners)
    (proposed : PaddedEcho.Proposed (normalized A G live).val v)
    (unique : ∀ w ∈ (normalized A G live).val, ∀ u : V,
      w.event = .some ⟨.propose,[u]⟩ → u = v)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums) (qlive : ∀ p ∈ Q, p ∈ live) :
    ∀ p ∈ live, Present cfg (normalized A G live) p (.deliver b v) := by
  have guarded := ctx.laws.happy G ctx.initial ctx.nonempty b member v ctx.validG ctx.seqG
    ⟨Q,quorum,qlive⟩ (fun w hw u label => unique w (normalized_subset A G live w hw) u label)
  apply ctx.uncontested_finish member guarded (Or.inl proposed) (ctx.value_of_proposed proposed) quorum qlive
  · intro e inside a u label _
    exact unique_echo_value ctx.fresh ctx.rulesH unique inside label
  · intro e inside u label
    exact unique_public_value ctx.fresh ctx.rulesH unique inside label
  · intro e inside a u n label _
    exact unique_vote_value ctx.fresh ctx.rulesH ctx.validH unique inside label

theorem Context.seed_cascade (ctx : Context cfg A G live participants M learners values classes)
    {d : World P (signature V).EventType} (seed : d ∈ cfg.seed.val) (present : d ∈ M.history.val)
    {a b v : V} (label : d.event = .some ⟨.deliverSlow,[a,v]⟩) (member : b ∈ cfg.learners)
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (input : Input (normalized A G live).val v)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums) (qlive : ∀ p ∈ Q, p ∈ live) :
    ∀ p ∈ live, Present cfg (normalized A G live) p (.deliver b v) := by
  let C := coneHist cfg.seed d seed
  have cSub : C.val ⊆ M.history.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact present
    · exact M.history.time_subset present w before
  have cSeed : C.val ⊆ cfg.seed.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact seed
    · exact cfg.seed.time_subset seed w before
  have sourceSub : (unionHist G C).val ⊆ M.history.val := by
    intro w hw
    exact (mem_unionHist.mp hw).elim (ctx.subG w) (cSub w)
  have keep (p : P) : isSequential p M.history.val → isSequential p (unionHist G C).val :=
    isSequential_of_events_in (fun w hw _ => sourceSub w hw)
  have validGraft : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ (unionHist G C)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono ctx.exposure ctx.stable ctx.valid
      rfl (PaddedEcho.run_corr ..) keep
  have rawEdge (p : P) : cfg.correlation p M.history.val a b :=
    (correlated_iff ctx.valid.2.2 (finalWorld M p) a b).mp (edge p)
  have edgeGraft (p : P) : cfg.correlation p (unionHist G C).val a b :=
    ExposureProfileOrder.correlation_of_sequential_mono ctx.exposure ctx.stable participants ctx.allP
      ctx.valid keep p p (rawEdge p)
  have guarded := ctx.laws.cascade G ctx.initial ctx.nonempty d seed a v label b member validGraft
    (fun p hp => keep p (ctx.sequential p hp))
    (fun w hw hp => ctx.seedVisibleG (cSeed w hw) (cSub w hw) hp) edgeGraft ⟨Q,quorum,qlive⟩
  have reverse (p : P) : cfg.correlation p M.history.val b a :=
    (correlated_iff ctx.valid.2.2 (finalWorld M p) b a).mp
      (ctx.valid.1.1.correlationSymm (PreHistory.happensBeforeEq_refl _) (edge p))
  have validRun : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono ctx.exposure ctx.stable ctx.valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  have matchSeed {u : V} (guard : cfg.guarded (normalized A G live) b u) : u = v :=
    safe_agrees_with_seed ctx.exposure ctx.stable participants ctx.allP ctx.subH validRun
      (ctx.laws.safe _ b u guard) reverse seed present label
  apply ctx.uncontested_finish member guarded input (ctx.value_of_label present label (List.mem_cons_of_mem _ List.mem_cons_self)) quorum qlive
  · intro e inside c u echo related
    exact matchSeed (ctx.guard_from_echo inside echo member
      (fun p => ctx.rowSymmH (related p)) ⟨Q,quorum,qlive⟩)
  · intro e inside u echo
    exact matchSeed (ctx.guard_from_public inside echo member)
  · intro e inside c u n vote related
    exact matchSeed (ctx.guard_from_vote inside vote member
      (fun p => ctx.rowSymmH (related p)) ⟨Q,quorum,qlive⟩)

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion.Context.seed_cascade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Context.seed_cascade

end ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion
