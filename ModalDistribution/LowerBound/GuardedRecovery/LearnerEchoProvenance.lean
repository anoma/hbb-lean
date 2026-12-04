import ModalDistribution.LowerBound.GuardedRecovery.LearnerEchoRecoverySafety

/-! # Value provenance for learner-indexed ranked recovery

Every vote traces to a root certificate. Consequently a unique value at all
roots rules out triggers and determines every normal or recovery outcome.
The result does not require global echo non-equivocation.
-/

namespace ModalDistribution.LowerBound.LearnerEchoProvenance

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open LearnerEchoRankSafety LearnerEchoRecoverySafety
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}
variable {Root : World P S.EventType → S.Value → S.Value → Prop}

private theorem before_of_before_le {w x e : World P S.EventType}
    (hw : w.time ⪯ M.history.val) (he : e ≪ x) (hx : x ≪ w ∨ x = w) : e ≪ w := by
  rcases hx with hx | rfl
  · exact accessible_trans hw he hx
  · exact he

/-- Rank descent and rank-zero transfer terminate at an actual root premise. -/
theorem vote_root (h : VoteRules M σ Root) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a v : S.Value} {n : Nat}
    (vote : ⟪w⟫ ⊨[M] σ.vote a v n) :
    ∃ e, (e ≪ w ∨ e = w) ∧ ∃ b, Root e b v := by
  let A := fun e : World P S.EventType => (e ≪ w ∨ e = w) ∧
    ∃ b n, ⟪e⟫ ⊨[M] σ.vote b v n
  obtain ⟨e,⟨before,b,k,vote⟩,minimal⟩ := exists_causally_minimal A
    ⟨w,Or.inr rfl,a,n,vote⟩
  have possible : e.time ⪯ M.history.val := by
    rcases before with before | rfl
    · exact predecessor_possible hw before
    · exact hw
  cases k with
  | zero =>
    rcases h.vote0? possible vote with root | ⟨c,m,_,source⟩
    · exact ⟨e,before,b,root⟩
    · obtain ⟨f,prior,source⟩ := observedAt_iff.mpr source
      exact (minimal f prior ⟨Or.inl (before_of_before_le hw prior before),c,m,source⟩).elim
  | succ k =>
    obtain ⟨f,prior,source⟩ := quorum_witness (h.voteN? possible vote)
    exact (minimal f prior ⟨Or.inl (before_of_before_le hw prior before),b,k,source⟩).elim

/-- This hypothesis is supplied by proposal validity when there is one value. -/
def RootValue (M : Model S P)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (v : S.Value) : Prop :=
  ∀ e, e.time ⪯ M.history.val → ∀ a u, Root e a u → u = v

theorem vote_value (h : VoteRules M σ Root) {v : S.Value} (roots : RootValue M Root v)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val) {a u : S.Value} {n : Nat}
    (vote : ⟪w⟫ ⊨[M] σ.vote a u n) : u = v := by
  obtain ⟨e,before,b,root⟩ := vote_root h hw vote
  apply roots e _ b u root
  rcases before with before | rfl
  · exact predecessor_possible hw before
  · exact hw

/-- A frozen-class trigger cannot exist when all roots have one value. -/
theorem trigger_absent (h : VoteRules M σ Root) {v : S.Value} (roots : RootValue M Root v)
    {rank : S.Value → Nat} {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a : S.Value} {C : Set S.Value} : ¬ Trigger M σ rank w a C := by
  rintro ⟨_,i,j,x,y,n,k,_,_,different,_,_,left,right⟩
  obtain ⟨e,before,left⟩ := left
  obtain ⟨f,prior,right⟩ := right
  exact different ((vote_value h roots (predecessor_possible hw before) left).trans
    (vote_value h roots (predecessor_possible hw prior) right).symm)

theorem support_value (h : VoteRules M σ Root) {v : S.Value} (roots : RootValue M Root v)
    {rank : S.Value → Nat} {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {d : Band} {a u : S.Value} (support : Supports M σ Root rank d w a u) : u = v := by
  cases d with
  | direct => exact vote_value h roots hw support.1
  | high => exact vote_value h roots hw support

theorem nomination_value (h : VoteRules M σ Root) {v : S.Value} (roots : RootValue M Root v)
    {rank : S.Value → Nat} {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {C : Set S.Value} {R : Set (World P S.EventType)} {u : S.Value}
    (handoff : Handoff M σ Root rank w C R) (nomination : Nominates M σ Root rank C R u) :
    u = v := by
  have report : ∃ d, Reported M σ Root rank C R d u := by
    rcases nomination with high | ⟨_,direct⟩
    · exact ⟨.high,high⟩
    · exact ⟨.direct,direct⟩
  obtain ⟨d,t,member,e,before,_,a,_,support⟩ := report
  exact support_value h roots
    (predecessor_possible hw (accessible_trans hw before (handoff.observed t member))) support

theorem recovery_echo_value (h : VoteRules M σ Root) {v : S.Value} (roots : RootValue M Root v)
    {rank : S.Value → Nat} (rules : RecoveryRules M σ Root rank)
    {w : World P S.EventType} (member : w ∈ M.history.val)
    {C : Set S.Value} {u : S.Value} (echo : rules.echo C u w) : u = v := by
  obtain ⟨R,handoff,nomination⟩ := rules.echoReport member echo
  exact nomination_value h roots (M.time_le_of_mem member) handoff nomination

/-- This covers the normal and frozen-recovery branches of delivery. -/
theorem outcome_value (h : VoteRules M σ Root) {v : S.Value} (roots : RootValue M Root v)
    {rank : S.Value → Nat} (rules : RecoveryRules M σ Root rank)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a u : S.Value} (outcome : Outcome M σ Root rank rules w a u) : u = v := by
  rcases outcome with ⟨d,Q,quorum,supports⟩ | ⟨C,_,_,b,_,Q,quorum,ready⟩
  · obtain ⟨p,member,_⟩ := (M.learner a).pairwiseInter quorum quorum
    obtain ⟨e,before,_,support⟩ := supports p member
    exact support_value h roots (predecessor_possible hw before) support
  · obtain ⟨p,member,_⟩ := (M.learner b).pairwiseInter quorum quorum
    obtain ⟨e,before,_,rdy⟩ := ready p member
    obtain ⟨c,_,R,qR,echoes⟩ := ready_origin rules hw ⟨e,before,rdy⟩
    obtain ⟨q,memberR,_⟩ := (M.learner c).pairwiseInter qR qR
    obtain ⟨f,prior,_,echo⟩ := echoes q memberR
    exact recovery_echo_value h roots rules
      (PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh)
        hw f prior) echo

/-- info: 'ModalDistribution.LowerBound.LearnerEchoProvenance.vote_root'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vote_root

/-- info: 'ModalDistribution.LowerBound.LearnerEchoProvenance.outcome_value'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outcome_value

end ModalDistribution.LowerBound.LearnerEchoProvenance
