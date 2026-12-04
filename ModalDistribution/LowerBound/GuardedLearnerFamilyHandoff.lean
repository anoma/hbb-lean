import ModalDistribution.LowerBound.GuardedLearnerFamilySafety

/-! # Concrete frozen handoff for guarded learner-indexed votes -/

namespace ModalDistribution.LowerBound.GuardedLearnerFamily

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (View view Matches signs Seen Own Cert seen_iff own_iff cert_iff_has)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}
variable {M : Model (signature V) P}

private theorem normal_after_seal (fresh : Fresh cfg) (rules : Rules cfg M.history)
    {e t : World P (signature V).EventType} {C : Set V}
    (member : e ∈ M.history.val) (before : t ≪ e) (author : t.place = e.place)
    (sealLabel : Matches ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t)
    {a v : V} (linked : a ∈ C) (d : HBB4.FrozenRecovery.Band)
    (support : Support cfg d a v e) : False := by
  have own : Own (view cfg.correlation e.place e.time) e.place
      ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag) :=
    own_iff.mpr ⟨t,before,author,sealLabel⟩
  cases d with
  | high => exact ((vote_rule cfg fresh rules member support).2.2.2.2 C linked own).1 rfl
  | direct =>
    have forbidden := ((vote_rule cfg fresh rules member support.1).2.2.2.2 C linked own).2 rfl
    exact forbidden (echo_cert_iff.mpr support.2)

def Seals (cfg : Config P V) (w : World P (signature V).EventType) (C : Set V)
    (reports : Set (World P (signature V).EventType)) : Prop :=
  ∀ t ∈ reports, t ≪ w ∧ Matches ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t

theorem cast_handoff (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} {C : Set V}
    {R : Set (World P (signature V).EventType)}
    (seals : Seals cfg w C R) (quorum : ∃ a ∈ C, signs cfg.topology a R) :
    LearnerEchoRecoverySafety.Handoff M cfg.symbols (Root M) cfg.rank w C R := by
  refine ⟨?_,fun t ht => (seals t ht).1,?_,?_⟩
  · obtain ⟨a,member,Q,quorum,members⟩ := quorum
    refine ⟨a,member,Q,topology.symm ▸ quorum,?_⟩
    intro p hp
    obtain ⟨t,author,inside⟩ := members p hp
    exact ⟨t,inside,author⟩
  · intro t ht a _ v d supported
    have support := (support_iff topology (support_actual supported)).mp supported
    have sealLabel := (seals t ht).2
    cases d with
    | high => exact nomatch congrArg Signature.Event.args (MaybeEvent.some.inj (sealLabel.symm.trans support))
    | direct => exact nomatch congrArg Signature.Event.args (MaybeEvent.some.inj (sealLabel.symm.trans support.1))
  · intro t ht e before author a linked v d supported
    exact normal_after_seal fresh rules (support_actual supported) before author (seals t ht).2 linked d
      ((support_iff topology (support_actual supported)).mp supported)

theorem cast_report (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} {C : Set V}
    {R : Set (World P (signature V).EventType)} (possible : w.time ⪯ M.history.val)
    (seals : Seals cfg w C R) {d : HBB4.FrozenRecovery.Band} {v : V} :
    LearnerEchoRecoverySafety.Reported M cfg.symbols (Root M) cfg.rank C R d v ↔ Reported cfg C R d v := by
  constructor <;> rintro ⟨t,member,e,before,author,a,linked,support⟩ <;>
    refine ⟨t,member,e,before,author,a,linked,?_⟩
  · exact (support_iff topology (support_actual support)).mp support
  · exact (support_iff topology
      (HBB4.past_mem possible (accessible_trans possible before (seals t member).1))).mpr support

theorem cast_nomination (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} {C : Set V}
    {R : Set (World P (signature V).EventType)} (possible : w.time ⪯ M.history.val)
    (seals : Seals cfg w C R) {v : V} :
    LearnerEchoRecoverySafety.Nominates M cfg.symbols (Root M) cfg.rank C R v ↔
      (Reported cfg C R .high v ∨ ((∀ u, ¬ Reported cfg C R .high u) ∧ Reported cfg C R .direct v)) := by
  unfold LearnerEchoRecoverySafety.Nominates
  simp only [cast_report topology possible seals]
  rfl

def recoveryRules (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology) :
    LearnerEchoRecoverySafety.RecoveryRules M cfg.symbols (Root M) cfg.rank where
  echo C v e := e ∈ M.history.val ∧
    Matches ((Action.echoR C v : Action V cfg.ceiling).atom cfg.classCode cfg.tag) e
  ready C v e := e ∈ M.history.val ∧
    Matches ((Action.readyR C v : Action V cfg.ceiling).atom cfg.classCode cfg.tag) e
  echoSame := by
    intro C v u e left right
    have qualified := auxiliary_qualified cfg fresh rules left.1 (act := .echoR C v) trivial left.2
    have same := Action.atom_injective cfg.classCode cfg.tag qualified
      (MaybeEvent.some.inj (left.2.symm.trans right.2))
    exact (Action.echoR.inj same).2
  echoNE := by
    intro C v u e f before author left right
    have permission := auxiliary_rule cfg fresh rules right.1 (act := .echoR C u) trivial right.2
    exact (permission.2 v (own_iff.mpr ⟨e,before,author,left.2⟩)).symm
  echoReport := by
    intro C v e member echo
    obtain ⟨R,reports,quorum,nomination⟩ :=
      (auxiliary_rule cfg fresh rules member (act := .echoR C v) trivial echo.2).1
    have seals : Seals cfg e C R := fun t ht => ⟨(reports t ht).1.1,(reports t ht).2⟩
    exact ⟨R,cast_handoff fresh rules topology seals quorum,
      (cast_nomination topology (M.time_le_of_mem member) seals).mpr nomination⟩
  readyPast := by
    intro C v e member ready
    rcases auxiliary_rule cfg fresh rules member (act := .readyR C v) trivial ready.2 with
      ⟨a,linked,cert⟩ | observed
    · exact Or.inl ⟨a,linked,(raw_signed topology (M.time_le_of_mem member) _).mpr cert⟩
    · obtain ⟨f,before,label⟩ := seen_iff.mp observed
      exact Or.inr ⟨f,before,M.history.time_subset member f before,label⟩

theorem depth_bound (env : HBB4.Env cfg.symbols M) (a : V) :
    maxDepth M (Correlated M cfg.symbols.correlationSymb) a ≤ cfg.rank a+1 := by
  have depth := env.1.depthBound_dominates a
  change maxDepth M (Correlated M cfg.symbols.correlationSymb) a ≤ cfg.budget a at depth
  unfold Config.rank
  omega

theorem final_class (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation) (env : HBB4.Env cfg.symbols M)
    {t : World P (signature V).EventType} (member : t ∈ M.history.val)
    {C : Set V} {a : V}
    (trigger : Matches ((Action.trigger C a : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t)
    (p : P) {b : V} (linked : b ∈ C) :
    LearnerEchoRecoverySafety.Row M cfg.symbols (finalWorld M p) b = C :=
  LearnerEchoRankSafety.frozen_class (vote_rules fresh rules topology correlation env) env (depth_bound env)
    (t := finalWorld M p) (M.time_le_of_mem member) (PreHistory.happensBeforeEq_refl _) member
    (cast_trigger fresh rules correlation member trigger) linked

theorem final_pair (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation) (env : HBB4.Env cfg.symbols M)
    {C : Set V} (trigger : ∃ t ∈ M.history.val, ∃ a,
      Matches ((Action.trigger C a : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t)
    (p : P) : ∀ a ∈ C, ∀ b ∈ C, LearnerEchoRecoverySafety.Row M cfg.symbols (finalWorld M p) a b := by
  obtain ⟨t,member,a,label⟩ := trigger
  intro b linked c included
  rw [final_class fresh rules topology correlation env member label p linked]
  exact included

def GlobalCert (cfg : Config P V) (M : Model (signature V) P)
    (d : HBB4.FrozenRecovery.Band) (a v : V) : Prop :=
  signs cfg.topology a (fun e => e ∈ M.history.val ∧ Support cfg d a v e)

theorem echoR_agrees_decided (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation) (env : HBB4.Env cfg.symbols M)
    {C : Set V} {a v u : V} (linked : a ∈ C) {d : HBB4.FrozenRecovery.Band}
    (cert : GlobalCert cfg M d a v)
    (trigger : ∃ t ∈ M.history.val, ∃ b,
      Matches ((Action.trigger C b : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t)
    {w : World P (signature V).EventType} (member : w ∈ M.history.val)
    (label : Matches ((Action.echoR C u : Action V cfg.ceiling).atom cfg.classCode cfg.tag) w) :
    u = v := by
  let final := finalWorld M w.place
  have possible : final.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  obtain ⟨R,handoff,nomination⟩ := (recoveryRules fresh rules topology).echoReport member ⟨member,label⟩
  have lifted : LearnerEchoRecoverySafety.Handoff M cfg.symbols (Root M) cfg.rank final C R :=
    { handoff with observed := fun t ht => M.history.time_subset member t (handoff.observed t ht) }
  exact (LearnerEchoRecoverySafety.handoff_iff_decided (vote_rules fresh rules topology correlation env) env
    possible (fun b _ => depth_bound env b) (final_pair fresh rules topology correlation env trigger w.place)
    lifted linked ((raw_cert topology possible).mpr cert)).mp nomination

theorem handoff_decided (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation) (env : HBB4.Env cfg.symbols M)
    {C : Set V} {a b v : V} (sourceMember : a ∈ C) (targetMember : b ∈ C)
    {d : HBB4.FrozenRecovery.Band} (cert : GlobalCert cfg M d a v)
    (trigger : ∃ t ∈ M.history.val, ∃ c,
      Matches ((Action.trigger C c : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t)
    {w : World P (signature V).EventType} (possible : w.time ⪯ M.history.val)
    (sealedCert : Cert cfg.topology (view cfg.correlation w.place w.time) b
      ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag)) :
    Handoff cfg (view cfg.correlation w.place w.time) C v := by
  let R := fun t : World P (signature V).EventType =>
    t ∈ (view cfg.correlation w.place w.time).evidence ∧
      Matches ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag) t
  have quorum : ∃ b ∈ C, signs cfg.topology b R := ⟨b,targetMember,sealedCert⟩
  let final := finalWorld M w.place
  have finalPossible : final.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have reports : Seals cfg final C R := fun t ht => ⟨HBB4.past_mem possible ht.1.1,ht.2⟩
  have nomination := (LearnerEchoRecoverySafety.handoff_iff_decided
    (vote_rules fresh rules topology correlation env) env finalPossible (fun c _ => depth_bound env c)
    (final_pair fresh rules topology correlation env trigger w.place)
    (cast_handoff fresh rules topology reports quorum) sourceMember
    ((raw_cert topology finalPossible).mpr cert)).mpr rfl
  exact ⟨R,fun _ ht => ht,quorum,(cast_nomination topology finalPossible reports).mp nomination⟩

theorem ready_trigger (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} (possible : w.time ⪯ M.history.val)
    {C : Set V} {v : V}
    (observed : Seen (view cfg.correlation w.place w.time)
      ((Action.readyR C v : Action V cfg.ceiling).atom cfg.classCode cfg.tag)) :
    ∃ a, Seen (view cfg.correlation w.place w.time)
      ((Action.trigger C a : Action V cfg.ceiling).atom cfg.classCode cfg.tag) := by
  obtain ⟨t,before,label⟩ := seen_iff.mp observed
  have ready : ∃ e, e ≪ w ∧ (recoveryRules fresh rules topology).ready C v e :=
    ⟨t,before,HBB4.past_mem possible before,label⟩
  obtain ⟨b,_,Q,quorum,echoes⟩ := LearnerEchoRecoverySafety.ready_origin
    (recoveryRules fresh rules topology) possible ready
  obtain ⟨q,member,_⟩ := (M.learner b).pairwiseInter quorum quorum
  obtain ⟨e,prior,_,inside,echo⟩ := echoes q member
  obtain ⟨R,reports,⟨a,_,T,quorumT,members⟩,_⟩ :=
    (auxiliary_rule cfg fresh rules inside (act := .echoR C v) trivial echo).1
  obtain ⟨p,memberT,_⟩ := (cfg.topology a).pairwiseInter quorumT quorumT
  obtain ⟨s,_,memberR⟩ := members p memberT
  obtain ⟨past,sealLabel⟩ := reports s memberR
  have sw := accessible_trans possible past.1 prior
  obtain ⟨c,trigger⟩ := auxiliary_rule cfg fresh rules (HBB4.past_mem possible sw)
    (act := .seal C) trivial sealLabel
  obtain ⟨g,gt,label⟩ := seen_iff.mp trigger
  exact ⟨c,seen_iff.mpr ⟨g,accessible_trans possible gt sw,label⟩⟩

theorem cast_decision (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation)
    {w : World P (signature V).EventType} (member : w ∈ M.history.val)
    {a v : V} (permission : Permitted cfg w.place ⟨w.time,M.history.time_hered member⟩ (.deliver a v))
    (p : P) :
    LearnerEchoRecoverySafety.Outcome M cfg.symbols (Root M) cfg.rank
      (recoveryRules fresh rules topology) (finalWorld M p) a v := by
  have possible : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  rcases permission.2.2 with ⟨d,Q,quorum,members⟩ | ⟨C,linked,⟨b,trigger⟩,c,inC,cert⟩
  · apply Or.inl
    refine ⟨d,(raw_cert topology possible).mpr ⟨Q,quorum,?_⟩⟩
    intro q hq
    obtain ⟨e,author,past,support⟩ := members q hq
    exact ⟨e,author,M.history.time_subset member e past.1,support⟩
  · obtain ⟨t,before,label⟩ := seen_iff.mp trigger
    have tM := M.history.time_subset member t before
    refine Or.inr ⟨C,linked,⟨t,tM,b,cast_trigger fresh rules correlation tM label⟩,c,inC,?_⟩
    obtain ⟨Q,quorum,members⟩ := cert
    refine ⟨Q,topology.symm ▸ quorum,?_⟩
    intro q hq
    obtain ⟨e,author,past,label⟩ := members q hq
    have eM := M.history.time_subset member e past.1
    exact ⟨e,eM,author,eM,label⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFamily.echoR_agrees_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms echoR_agrees_decided

end ModalDistribution.LowerBound.GuardedLearnerFamily
