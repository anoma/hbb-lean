import ModalDistribution.LowerBound.GuardedLearnerFamilyRules

/-! # Safety of the concrete guarded ranked layer -/

namespace ModalDistribution.LowerBound.GuardedLearnerFamily

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (View view Matches signs Seen Own Cert seen_iff own_iff cert_iff_has)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedFamilySafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}
variable {M : Model (signature V) P}

def ModelEcho (M : Model (signature V) P) (e : World P (signature V).EventType) (a v : V) : Prop :=
  (⟪e⟫ ⊨[M] Formula.ofEvent (echoAtom a v)) ∨
    (⟪e⟫ ⊨[M] Formula.ofEvent ⟨.echo,[v]⟩)

def Root (M : Model (signature V) P) (w : World P (signature V).EventType) (a v : V) : Prop :=
  LearnerEchoRankSafety.EchoCertificate M (ModelEcho M) w a v

theorem correlated_iff (correlation : corrOf (symbols 0).toBase M = cfg.correlation)
    (w : World P (signature V).EventType) (a b : V) :
    Correlated M cfg.symbols.correlationSymb w a b ↔ cfg.correlation w.place w.time a b := by
  change corrOf (symbols 0).toBase M w.place w.time a b ↔ _
  rw [correlation]

theorem modelEcho_iff {e : World P (signature V).EventType} {a v : V} :
    ModelEcho M e a v ↔ e ∈ M.history.val ∧ EchoLabel a v e := by
  constructor
  · rintro (left | right)
    · exact ⟨(ofEvent_iff.mp left).2,Or.inl (ofEvent_iff.mp left).1⟩
    · exact ⟨(ofEvent_iff.mp right).2,Or.inr (ofEvent_iff.mp right).1⟩
  · rintro ⟨member,left | right⟩
    · exact Or.inl (ofEvent_iff.mpr ⟨left,member⟩)
    · exact Or.inr (ofEvent_iff.mpr ⟨right,member⟩)

omit [Nonempty P] in
theorem echoLabel_unique {e : World P (signature V).EventType} {a b v u : V}
    (left : EchoLabel a v e) (right : EchoLabel b u e) : v = u := by
  rcases left with left | left <;> rcases right with right | right
  all_goals have args := congrArg Signature.Event.args (MaybeEvent.some.inj (left.symm.trans right))
  all_goals simp [echoAtom] at args
  · exact args.2
  · exact args

theorem echo_cert_iff {H : PreHistory P (signature V).EventType} {p : P} {a v : V} :
    EchoCert cfg (view cfg.correlation p H) a v ↔
      signs cfg.topology a (fun e => e ∈ H ∧ EchoLabel a v e) := by
  constructor <;> rintro ⟨Q,quorum,members⟩
  · refine ⟨Q,quorum,?_⟩
    intro q hq
    obtain ⟨e,author,before,echo⟩ := members q hq
    exact ⟨e,author,before.1,echo⟩
  · refine ⟨Q,quorum,?_⟩
    intro q hq
    obtain ⟨e,author,before,echo⟩ := members q hq
    refine ⟨e,author,⟨before,?_⟩,echo⟩
    intro impossible
    rcases echo with echo | echo <;> nomatch impossible.symm.trans echo

theorem root_iff (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} (possible : w.time ⪯ M.history.val) {a v : V} :
    Root M w a v ↔ EchoRoot cfg a v w := by
  constructor
  · rintro ⟨Q,quorum,members⟩
    refine ⟨Q,topology ▸ quorum,?_⟩
    intro p hp
    obtain ⟨e,before,author,echo⟩ := members p hp
    exact ⟨e,author,before,(modelEcho_iff.mp echo).2⟩
  · rintro ⟨Q,quorum,members⟩
    refine ⟨Q,topology.symm ▸ quorum,?_⟩
    intro p hp
    obtain ⟨e,author,before,echo⟩ := members p hp
    exact ⟨e,before,author,modelEcho_iff.mpr ⟨HBB4.past_mem possible before,echo⟩⟩

theorem vote_rules (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (topology : M.learner = cfg.topology)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation)
    (env : HBB4.Env cfg.symbols M) : LearnerEchoRankSafety.VoteRules M cfg.symbols (Root M) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w possible a v vote
    have member := (ofEvent_iff.mp vote).2
    have permission := (vote_rule cfg fresh rules member (ofEvent_iff.mp vote).1).2.2
    rcases permission.1 with cert | ⟨b,n,edge,seen⟩
    · exact Or.inl ((root_iff topology possible).mpr (echo_cert_iff.mp cert))
    · obtain ⟨e,before,label⟩ := seen_iff.mp seen
      exact Or.inr ⟨b,n,(correlated_iff correlation w a b).mpr edge,
        observedAt_iff.mp ⟨e,before,ofEvent_iff.mpr ⟨label,M.history.time_subset member e before⟩⟩⟩
  · intro w possible a v n vote
    have member := (ofEvent_iff.mp vote).2
    have permission := (vote_rule cfg fresh rules member (ofEvent_iff.mp vote).1).2.2
    apply (HBB4.cert_iff possible a ⟨.vote n,[a,v]⟩).mpr
    exact topology.symm ▸ cert_iff_has.mp permission.1
  · intro w _ a b v u n vote own edge different
    have member := (ofEvent_iff.mp vote).2
    have permission := (vote_rule cfg fresh rules member (ofEvent_iff.mp vote).1).2.2
    obtain ⟨e,before,author,previous⟩ := (Sat.past M w _).mp own
    obtain ⟨c,m,higher,linked,seen⟩ := permission.2.1 b u
      (own_iff.mpr ⟨e,before,author,(ofEvent_iff.mp previous).1⟩)
      ((correlated_iff correlation w a b).mp edge) different
    obtain ⟨s,prior,label⟩ := seen_iff.mp seen
    exact ⟨c,m,higher,(correlated_iff correlation w a c).mpr linked,
      observedAt_iff.mp ⟨s,prior,ofEvent_iff.mpr ⟨label,M.history.time_subset member s prior⟩⟩⟩
  · intro w e possible before a v root
    exact LearnerEchoRankSafety.echoCertificate_mono possible before root
  · intro w possible a b v u edge left right
    apply LearnerEchoRankSafety.echoCertificate_agree env (Echo := ModelEcho M) ?_ ?_
      possible edge left right
    · intro e _ c x echo f before author d y earlier linked
      obtain ⟨member,left⟩ := modelEcho_iff.mp echo
      have right := (modelEcho_iff.mp earlier).2
      rcases left with left | left
      · have permission := auxiliary_rule cfg fresh rules member (act := .echo c x) trivial left
        rcases right with right | right
        · exact permission.2.2.2.1 d y (own_iff.mpr ⟨f,before,author,right⟩)
            ((correlated_iff correlation e c d).mp linked)
        · exact permission.2.2.2.2 y (own_iff.mpr ⟨f,before,author,right⟩)
      · have permission := auxiliary_rule cfg fresh rules member (act := .publicEcho x) trivial left
        rcases right with right | right
        · exact permission.2.2.1 d y (own_iff.mpr ⟨f,before,author,right⟩)
        · exact permission.2.2.2 y (own_iff.mpr ⟨f,before,author,right⟩)
    · intro e c d x y left right
      exact echoLabel_unique (modelEcho_iff.mp left).2 (modelEcho_iff.mp right).2

theorem support_iff (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} (member : w ∈ M.history.val)
    {d : HBB4.FrozenRecovery.Band} {a v : V} :
    LearnerEchoRecoverySafety.Supports M cfg.symbols (Root M) cfg.rank d w a v ↔ Support cfg d a v w := by
  cases d with
  | high => exact ⟨fun h => (ofEvent_iff.mp h).1,fun h => ofEvent_iff.mpr ⟨h,member⟩⟩
  | direct =>
    exact and_congr ⟨fun h => (ofEvent_iff.mp h).1,fun h => ofEvent_iff.mpr ⟨h,member⟩⟩
      (root_iff topology (M.time_le_of_mem member))

theorem support_actual {w : World P (signature V).EventType}
    {d : HBB4.FrozenRecovery.Band} {a v : V}
    (support : LearnerEchoRecoverySafety.Supports M cfg.symbols (Root M) cfg.rank d w a v) :
    w ∈ M.history.val := by
  cases d with
  | high => exact (ofEvent_iff.mp support).2
  | direct => exact (ofEvent_iff.mp support.1).2

theorem cast_trigger (fresh : Fresh cfg) (rules : Rules cfg M.history)
    (correlation : corrOf (symbols 0).toBase M = cfg.correlation)
    {w : World P (signature V).EventType} (member : w ∈ M.history.val)
    {C : Set V} {a : V}
    (label : Matches ((Action.trigger C a : Action V cfg.ceiling).atom cfg.classCode cfg.tag) w) :
    LearnerEchoRecoverySafety.Trigger M cfg.symbols cfg.rank w a C := by
  obtain ⟨row,i,j,v,u,n,k,hi,hj,different,hn,hk,left,right⟩ :=
    auxiliary_rule cfg fresh rules member (act := .trigger C a) trivial label
  obtain ⟨e,before,left⟩ := seen_iff.mp left
  obtain ⟨f,prior,right⟩ := seen_iff.mp right
  refine ⟨?_,i,j,v,u,n,k,hi,hj,different,hn,hk,
    ⟨e,before,ofEvent_iff.mpr ⟨left,M.history.time_subset member e before⟩⟩,
    f,prior,ofEvent_iff.mpr ⟨right,M.history.time_subset member f prior⟩⟩
  exact row.trans (funext fun b => propext (correlated_iff correlation w a b).symm)

theorem raw_cert (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} (possible : w.time ⪯ M.history.val)
    {d : HBB4.FrozenRecovery.Band} {a v : V} :
    LearnerEchoRecoverySafety.DecisionCert M cfg.symbols (Root M) cfg.rank d w a v ↔
      signs cfg.topology a (fun e => e ≪ w ∧ Support cfg d a v e) := by
  constructor <;> rintro ⟨Q,quorum,members⟩
  · refine ⟨Q,topology ▸ quorum,?_⟩
    intro p hp
    obtain ⟨e,before,author,support⟩ := members p hp
    exact ⟨e,author,before,(support_iff topology (HBB4.past_mem possible before)).mp support⟩
  · refine ⟨Q,topology.symm ▸ quorum,?_⟩
    intro p hp
    obtain ⟨e,author,before,support⟩ := members p hp
    exact ⟨e,before,author,(support_iff topology (HBB4.past_mem possible before)).mpr support⟩

theorem raw_signed (topology : M.learner = cfg.topology)
    {w : World P (signature V).EventType} (possible : w.time ⪯ M.history.val)
    {a : V} (E : (signature V).EventType) :
    LearnerEchoRecoverySafety.SignedQuorum M w a (fun e => e ∈ M.history.val ∧ Matches E e) ↔
      Cert cfg.topology (view cfg.correlation w.place w.time) a E := by
  constructor <;> rintro ⟨Q,quorum,members⟩
  · refine ⟨Q,topology ▸ quorum,?_⟩
    intro p hp
    obtain ⟨e,before,author,_,label⟩ := members p hp
    exact ⟨e,author,⟨before,fun impossible => nomatch impossible.symm.trans label⟩,label⟩
  · refine ⟨Q,topology.symm ▸ quorum,?_⟩
    intro p hp
    obtain ⟨e,author,before,label⟩ := members p hp
    exact ⟨e,before.1,author,HBB4.past_mem possible before.1,label⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFamily.vote_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vote_rules

end ModalDistribution.LowerBound.GuardedLearnerFamily
