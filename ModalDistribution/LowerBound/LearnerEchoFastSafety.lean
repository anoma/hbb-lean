import ModalDistribution.LowerBound.LearnerEchoProvenance

/-! # Public fast evidence with learner-indexed recovery roots

A public echo and a private learner echo must agree on a sequential author's
history. A sequential quorum for the fast learner then determines every root
in its earlier correlation rows. Rank descent and rank-zero transfer preserve
that value. No fixed-row hypothesis is used.
-/

namespace ModalDistribution.LowerBound.LearnerEchoFastSafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open LearnerEchoRankSafety LearnerEchoRecoverySafety
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}
variable {Root : World P S.EventType → S.Value → S.Value → Prop}

/-- Value uniqueness is needed only in the earlier rows of the fast learner. -/
def RowRootValue (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop)
    (w : World P S.EventType) (a v : S.Value) : Prop :=
  ∀ e, e.time ⪯ M.history.val → (e ≪ w ∨ e = w) → ∀ b u,
    Correlated M σ.correlationSymb e a b → Root e b u → u = v

theorem vote_value (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val) {a v : S.Value}
    (roots : RowRootValue M σ Root w a v) :
    ∀ (k : Nat) {f g : World P S.EventType}, f.time ⪯ M.history.val →
      (f ≪ w ∨ f = w) → PreHistory.height g.time = k → g ≪ f →
      ∀ {b u : S.Value} {n : Nat}, Correlated M σ.correlationSymb f a b →
      (⟪g⟫ ⊨[M] σ.vote b u n) → u = v := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro f g possible before height prior b u n edge vote
    have gPossible := predecessor_possible possible prior
    have gBefore : g ≪ w := by
      rcases before with before | rfl
      · exact accessible_trans hw prior before
      · exact prior
    have gEdge := env.2 possible edge prior
    cases n with
    | zero =>
      rcases h.vote0? gPossible vote with root | ⟨c,m,link,source⟩
      · exact roots g gPossible (Or.inl gBefore) b u gEdge root
      · obtain ⟨e,earlier,source⟩ := observedAt_iff.mpr source
        exact ih (PreHistory.height e.time)
          (height ▸ PreHistory.height_lt_of_accessible earlier)
          gPossible (Or.inl gBefore) rfl earlier
          (env.1.correlationTrans gPossible gEdge link) source
    | succ n =>
      obtain ⟨e,earlier,source⟩ := quorum_witness (h.voteN? gPossible vote)
      exact ih (PreHistory.height e.time)
        (height ▸ PreHistory.height_lt_of_accessible earlier)
        gPossible (Or.inl gBefore) rfl earlier gEdge source

theorem vote_value_at (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val) {a v : S.Value}
    (roots : RowRootValue M σ Root w a v) {b u : S.Value} {n : Nat}
    (edge : Correlated M σ.correlationSymb w a b)
    (vote : ObservedAt M w (σ.vote b u n)) : u = v := by
  obtain ⟨g,prior,vote⟩ := vote
  exact vote_value h env hw roots _ hw (Or.inr rfl) rfl prior edge vote

/-- A frozen class meeting the final fast row cannot exhibit a conflict. -/
theorem trigger_absent (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val) {a v : S.Value}
    (roots : RowRootValue M σ Root w a v) {rank : S.Value → Nat}
    (depth : ∀ b, maxDepth M (Correlated M σ.correlationSymb) b ≤ rank b+1)
    {b : S.Value} (edge : Correlated M σ.correlationSymb w a b)
    {C : Set S.Value} (member : b ∈ C) {t : World P S.EventType}
    (before : t ≪ w) {c : S.Value} (trigger : Trigger M σ rank t c C) : False := by
  have locked := LearnerEchoRankSafety.frozen_class h env depth
    (predecessor_possible hw before) hw before trigger member
  have aMember : a ∈ C := by
    rw [← locked]
    exact env.1.correlationSymm hw edge
  have aRow := LearnerEchoRankSafety.frozen_class h env depth
    (predecessor_possible hw before) hw before trigger aMember
  obtain ⟨_,i,j,x,y,n,k,hi,hj,different,_,_,left,right⟩ := trigger
  have ai : Correlated M σ.correlationSymb w a i := by
    change HBB4.HeterogeneousRecovery.Row M σ w a i
    rw [aRow]
    exact hi
  have aj : Correlated M σ.correlationSymb w a j := by
    change HBB4.HeterogeneousRecovery.Row M σ w a j
    rw [aRow]
    exact hj
  obtain ⟨e,eBefore,left⟩ := left
  obtain ⟨f,fBefore,right⟩ := right
  exact different ((vote_value_at h env hw roots ai
    ⟨e,accessible_trans hw eBefore before,left⟩).trans
    (vote_value_at h env hw roots aj
      ⟨f,accessible_trans hw fBefore before,right⟩).symm)

theorem outcome_value (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val) {a v : S.Value}
    (roots : RowRootValue M σ Root w a v) {rank : S.Value → Nat}
    (depth : ∀ b, maxDepth M (Correlated M σ.correlationSymb) b ≤ rank b+1)
    (rules : RecoveryRules M σ Root rank) {b u : S.Value}
    (edge : Correlated M σ.correlationSymb w a b)
    (outcome : Outcome M σ Root rank rules w b u) : u = v := by
  rcases outcome with ⟨band,Q,qQ,members⟩ | ⟨C,member,⟨t,before,c,trigger⟩,_⟩
  · obtain ⟨p,hp,_⟩ := (M.learner b).pairwiseInter qQ qQ
    obtain ⟨e,prior,_,support⟩ := members p hp
    cases band with
    | direct => exact vote_value_at h env hw roots edge ⟨e,prior,support.1⟩
    | high => exact vote_value_at h env hw roots edge ⟨e,prior,support⟩
  · exact (trigger_absent h env hw roots depth edge member before trigger).elim

/-- This is the exact cross-family condition used by fast agreement. -/
def SequentialPublicAgreement
    (Echo : World P S.EventType → S.Value → S.Value → Prop)
    (Public : World P S.EventType → S.Value → Prop)
    (w : World P S.EventType) : Prop :=
  ∀ p, isSequential p w.time → ∀ e f, e ≪ w → f ≪ w →
    e.place = p → f.place = p → ∀ a u v, Echo e a u → Public f v → u = v

theorem row_root_value_of_public
    {Echo : World P S.EventType → S.Value → S.Value → Prop}
    {Public : World P S.EventType → S.Value → Prop}
    (env : HBB4.Env σ M) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a v : S.Value}
    (quorum : SequentialQuorumAt M a w)
    (publicEchoes : ∀ p, isSequential p w.time →
      ∃ f, f ≪ w ∧ f.place = p ∧ Public f v)
    (ne : SequentialPublicAgreement Echo Public w) :
    RowRootValue M σ (EchoCertificate M Echo) w a v := by
  obtain ⟨Q,qQ,sequential⟩ := quorum
  intro e possible before b u edge root
  obtain ⟨R,qR,echoes⟩ := root
  obtain ⟨p,member,_⟩ := (sat_diamond_pair_iff M e a b Formula.seq).mp
    (env.1.correlationSeq possible edge) Q qQ R qR
  obtain ⟨s,prior,author,echo⟩ := echoes p member.2
  have priorW : s ≪ w := by
    rcases before with before | rfl
    · exact accessible_trans hw prior before
    · exact prior
  obtain ⟨f,fBefore,fAuthor,fPublic⟩ := publicEchoes p (sequential p member.1)
  exact ne p (sequential p member.1) s f priorW fBefore author fAuthor b u v echo fPublic

omit [Nonempty P] in
/-- Mutual own-chain checks imply cross-family agreement at every sequential
author, independently of the correlation relation. -/
theorem sequential_public_agreement
    {Echo : World P S.EventType → S.Value → S.Value → Prop}
    {Public : World P S.EventType → S.Value → Prop}
    {w : World P S.EventType}
    (privateNE : ∀ e f, e ≪ w → f ≪ e → f.place = e.place →
      ∀ a u v, Echo e a u → Public f v → u = v)
    (publicNE : ∀ e f, e ≪ w → f ≪ e → f.place = e.place →
      ∀ a u v, Public e v → Echo f a u → u = v)
    (same : ∀ e a u v, Echo e a u → Public e v → u = v) :
    SequentialPublicAgreement Echo Public w := by
  intro p sequential e f eBefore fBefore eAuthor fAuthor a u v echo pub
  rcases sequential e f eBefore fBefore eAuthor fAuthor with before | after | equal
  · exact publicNE f e fBefore before (eAuthor.trans fAuthor.symm) a u v pub echo
  · exact privateNE e f eBefore after (fAuthor.trans eAuthor.symm) a u v echo pub
  · subst f
    exact same e a u v echo pub

/-- info: 'ModalDistribution.LowerBound.LearnerEchoFastSafety.vote_value_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vote_value_at

/-- info: 'ModalDistribution.LowerBound.LearnerEchoFastSafety.row_root_value_of_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_root_value_of_public

/-- info: 'ModalDistribution.LowerBound.LearnerEchoFastSafety.outcome_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outcome_value

end ModalDistribution.LowerBound.LearnerEchoFastSafety
