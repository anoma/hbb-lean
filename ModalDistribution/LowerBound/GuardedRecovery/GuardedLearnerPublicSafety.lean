import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerAgreement
import ModalDistribution.LowerBound.GuardedRecovery.LearnerEchoFastSafety

/-! # Original fast agreement for the guarded changing-row compiler -/

namespace ModalDistribution.LowerBound.GuardedLearner

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (own_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedFamilySafety ExposureSeedExtension
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}
variable {M : Model (signature V) P}

def NoFastSeed (cfg : Config P V) : Prop :=
  ∀ w, cfg.seed.member w → ∀ a v : V, w.event ≠ .some ⟨.deliverFast,[a,v]⟩

def PublicEcho (M : Model (signature V) P)
    (w : World P (signature V).EventType) (v : V) : Prop :=
  ⟪w⟫ ⊨[M] Formula.ofEvent ⟨.echo,[v]⟩

theorem fast_rule (clean : NoFastSeed cfg) (rules : Rules cfg M.history)
    {w : World P (signature V).EventType} (member : w ∈ M.history.val) {a v : V}
    (label : w.event = .some ⟨.deliverFast,[a,v]⟩) :
    cfg.fast = true ∧ a ∈ cfg.learners ∧ HubFast.CanFast w.time v := by
  rcases permitted_or_seed cfg rules member (act := .fast a v) label with old | ⟨_,permission⟩
  · exact (clean w old a v label).elim
  · exact permission

theorem fast_backward (clean : NoFastSeed cfg) (rules : Rules cfg M.history)
    {w : World P (signature V).EventType} (possible : w.time ⪯ M.history.val) {a v : V}
    (delivery : ⟪w⟫ ⊨[M] (symbols 0).deliverFast a v) :
    ⟪w⟫ ⊨[M] (symbols 0).seqEchoes v := by
  apply (HBB4.seqEchoes_iff possible v).mpr
  exact (fast_rule clean rules (ofEvent_iff.mp delivery).2 (ofEvent_iff.mp delivery).1).2.2

theorem public_agreement (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (fast : cfg.fast = true) {w : World P (signature V).EventType} :
    LearnerEchoFastSafety.SequentialPublicAgreement (ModelEcho cfg M) (PublicEcho M) w := by
  apply LearnerEchoFastSafety.sequential_public_agreement
  · intro e f _ before author a u v echo pub
    obtain ⟨member,left⟩ := echo
    have right := (ofEvent_iff.mp pub).1
    rcases left with left | ⟨_,left⟩
    · have permission := auxiliary_rule cfg fresh rules member (act := .echo a u) trivial left
      exact permission.2.2.2.2 fast v (own_iff.mpr ⟨f,before,author,right⟩)
    · have permission := auxiliary_rule cfg fresh rules member (act := .publicEcho u) fast left
      exact permission.2.2.2.2 v (own_iff.mpr ⟨f,before,author,right⟩)
  · intro e f _ before author a u v pub echo
    have member := (ofEvent_iff.mp pub).2
    have permission := auxiliary_rule cfg fresh rules member (act := .publicEcho v) fast
      (ofEvent_iff.mp pub).1
    rcases echo.2 with left | ⟨_,left⟩
    · exact (permission.2.2.2.1 a u (own_iff.mpr ⟨f,before,author,left⟩)).symm
    · exact (permission.2.2.2.2 u (own_iff.mpr ⟨f,before,author,left⟩)).symm
  · intro e a u v echo pub
    exact echoLabel_unique (b := a) echo.2 (Or.inr ⟨fast,(ofEvent_iff.mp pub).1⟩)

theorem fast_echoes_final (clean : NoFastSeed cfg) (rules : Rules cfg M.history)
    {a v : V} (delivery : Occurs M ((symbols 0).deliverFast a v)) (p : P)
    (sequential : isSequential p M.history.val) :
    ∃ e ∈ M.history.val, e.place = p ∧ PublicEcho M e v := by
  obtain ⟨d,member,delivered⟩ := delivery
  have permission := (fast_rule clean rules member (ofEvent_iff.mp delivered).1).2.2
  obtain ⟨e,before,author,label⟩ := permission p
    (isSequential_of_events_in (fun e he _ => M.history.time_subset member e he) sequential)
  have eM := M.history.time_subset member e before
  exact ⟨e,eM,author,ofEvent_iff.mpr ⟨label,eM⟩⟩

theorem fast_quorum (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {a b : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (safe : ⊨[M] (symbols 0).seqQuorum a) (p : P) :
    SequentialQuorumAt M a (finalWorld M p) := by
  have possible : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have selfEdge := valid.1.1.correlationTrans possible (edge p)
    (valid.1.1.correlationSymm possible (edge p))
  exact sequentialQuorumAt_of_seqQuorum possible (safe p) selfEdge

theorem fast_roots (fresh : Fresh cfg) (clean : NoFastSeed cfg) (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M) {a b v : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (safe : ⊨[M] (symbols 0).seqQuorum a)
    (delivery : Occurs M ((symbols 0).deliverFast a v)) (p : P) :
    LearnerEchoFastSafety.RowRootValue M cfg.symbols (Root cfg M) (finalWorld M p) a v := by
  apply LearnerEchoFastSafety.row_root_value_of_public valid.1
    (PreHistory.happensBeforeEq_refl _) (fast_quorum valid edge safe p)
  · intro q sequential
    exact fast_echoes_final clean rules delivery q sequential
  · obtain ⟨d,member,delivered⟩ := delivery
    exact public_agreement fresh rules (fast_rule clean rules member (ofEvent_iff.mp delivered).1).1

theorem agreement_fast_slow
    (fresh : Fresh cfg) (clean : NoFastSeed cfg)
    (guardSafe : ∀ H a v, cfg.guarded H a v →
      Safe cfg.seed H cfg.topology cfg.correlation cfg.budget a v)
    (exposure : ExposureBased cfg.correlation)
    (stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (safe : ⊨[M] (symbols 0).seqQuorum a)
    (left : Occurs M ((symbols 0).deliverFast a v))
    (right : Occurs M ((symbols 0).deliverSlow b u)) : v = u := by
  obtain ⟨e,member,delivered⟩ := right
  have label := (ofEvent_iff.mp delivered).1
  rcases permitted_or_seed cfg rules member (act := .deliver b u) label with old | ⟨_,permission⟩
  · obtain ⟨d,dM,fast⟩ := left
    obtain ⟨present,target,_⟩ := fast_rule clean rules dM (ofEvent_iff.mp fast).1
    obtain ⟨Q,qQ,sequential⟩ := fast_quorum valid edge safe e.place
    obtain ⟨q,hq,_⟩ := (M.learner a).pairwiseInter qQ qQ
    obtain ⟨f,fM,_,echo⟩ := fast_echoes_final clean rules ⟨d,dM,fast⟩ q (sequential q hq)
    have guarded := (auxiliary_rule cfg fresh rules fM (act := .publicEcho v) present
      (ofEvent_iff.mp echo).1).2.2.1 a target
    have envRun : Environment cfg.budget cfg.topology cfg.correlation 0
        (PaddedEcho.run cfg.topology cfg.correlation ∅ M.history) :=
      ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
        rfl (PaddedEcho.run_corr ..) (fun _ => id)
    apply safe_agrees_with_seed exposure stable participants allP
      (M.history.time_subset fM) envRun (guardSafe _ a v guarded) _ old member label
    intro p
    have corr := edge p
    change corrOf (symbols 0).toBase M p M.history.val a b at corr
    rwa [valid.2.2] at corr
  · exact (LearnerEchoFastSafety.outcome_value
      (vote_rules fresh rules valid.2.1 valid.2.2 valid.1) valid.1
      (PreHistory.happensBeforeEq_refl _) (fast_roots fresh clean rules valid edge safe left e.place)
      (depth_bound valid.1) (recoveryRules fresh rules valid.2.1) (edge e.place)
      (cast_decision fresh rules valid.2.1 valid.2.2 member permission e.place)).symm

theorem agreement_fast_fast
    (fresh : Fresh cfg) (clean : NoFastSeed cfg) (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (safe : ⊨[M] (symbols 0).seqQuorum a)
    (left : Occurs M ((symbols 0).deliverFast a v))
    (right : Occurs M ((symbols 0).deliverFast b u)) : v = u := by
  let p : P := Classical.ofNonempty
  obtain ⟨Q,qQ,sequential⟩ := fast_quorum valid edge safe p
  obtain ⟨q,hq,_⟩ := (M.learner a).pairwiseInter qQ qQ
  obtain ⟨e,eM,author,echo⟩ := fast_echoes_final clean rules left q (sequential q hq)
  obtain ⟨f,fM,authorF,echoF⟩ := fast_echoes_final clean rules right q (sequential q hq)
  obtain ⟨d,dM,delivered⟩ := left
  have fast := (fast_rule clean rules dM (ofEvent_iff.mp delivered).1).1
  exact public_agreement fresh rules fast (w := finalWorld M p) q (sequential q hq)
    e f eM fM author authorF a v u ⟨eM,Or.inr ⟨fast,(ofEvent_iff.mp echo).1⟩⟩ echoF

theorem agreementFast
    (fresh : Fresh cfg) (clean : NoFastSeed cfg)
    (guardSafe : ∀ H a v, cfg.guarded H a v →
      Safe cfg.seed H cfg.topology cfg.correlation cfg.budget a v)
    (exposure : ExposureBased cfg.correlation)
    (stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (safe : ⊨[M] (symbols 0).seqQuorum a)
    (left : Occurs M ((symbols 0).deliverFast a v))
    (right : Occurs M ((symbols 0).deliver b u)) : v = u := by
  rcases occurs_deliver_iff.mp right with slow | fast
  · exact agreement_fast_slow fresh clean guardSafe exposure stable participants allP
      rules valid edge safe left slow
  · exact agreement_fast_fast fresh clean rules valid edge safe left fast

/-- info: 'ModalDistribution.LowerBound.GuardedLearner.agreementFast'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreementFast

end ModalDistribution.LowerBound.GuardedLearner
