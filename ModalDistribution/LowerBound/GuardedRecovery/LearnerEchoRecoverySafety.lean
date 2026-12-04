import ModalDistribution.LowerBound.GuardedRecovery.LearnerEchoCertificateSafety

/-! # Frozen-row handoff and recovery with learner-indexed roots -/

namespace ModalDistribution.LowerBound.LearnerEchoRecoverySafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open LearnerEchoRankSafety
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}
variable {Root : World P S.EventType → S.Value → S.Value → Prop}

abbrev Row (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (w : World P S.EventType) (a : S.Value) :=
  Correlated M σ.correlationSymb w a

/-- `rank a` is the decision support rank and `rank a+1` is its high support rank. -/
abbrev Trigger (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (rank : S.Value → Nat)
    (w : World P S.EventType) (a : S.Value) (C : Set S.Value) :=
  HBB4.FrozenRecovery.Trigger M σ (rank a) w a C

abbrev Band := HBB4.FrozenRecovery.Band

/-- Direct support carries a root certificate for its own learner and value. -/
def Supports (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (rank : S.Value → Nat)
    (s : Band) (e : World P S.EventType) (a v : S.Value) : Prop :=
  match s with
  | .direct => (⟪e⟫ ⊨[M] σ.vote a v (rank a)) ∧ Root e a v
  | .high => ⟪e⟫ ⊨[M] σ.vote a v (rank a+1)

/-- All signatures supporting one normal decision are in the observer's past. -/
def DecisionCert (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (rank : S.Value → Nat)
    (s : Band) (w : World P S.EventType) (a v : S.Value) : Prop :=
  ∃ Q ∈ (M.learner a).quorums, ∀ p ∈ Q, ∃ e, e ≪ w ∧ e.place = p ∧ Supports M σ Root rank s e a v

/-- The report tuples (possibly with redundant seals) cover the handoff quorum.
A seal is disjoint from both kinds of normal support and forbids the signer's
subsequent normal support for any member of the tagged class. -/
structure Handoff (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (rank : S.Value → Nat)
    (w : World P S.EventType) (C : Set S.Value) (reports : Set (World P S.EventType)) : Prop where
  quorum : ∃ a ∈ C, ∃ Q ∈ (M.learner a).quorums, ∀ p ∈ Q, ∃ t ∈ reports, t.place = p
  observed : ∀ t ∈ reports, t ≪ w
  distinct : ∀ t ∈ reports, ∀ a ∈ C, ∀ v s, ¬ Supports M σ Root rank s t a v
  sealed : ∀ t ∈ reports, ∀ e, t ≪ e → t.place = e.place → ∀ a ∈ C, ∀ v s,
    ¬ Supports M σ Root rank s e a v

/-- Reported support is an actual, earlier vote of the same signer. -/
def Reported (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (rank : S.Value → Nat)
    (C : Set S.Value) (reports : Set (World P S.EventType)) (s : Band) (v : S.Value) : Prop :=
  ∃ t ∈ reports, ∃ e, e ≪ t ∧ e.place = t.place ∧ ∃ a ∈ C, Supports M σ Root rank s e a v

/-- A high report takes precedence over every direct report. -/
def Nominates (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (rank : S.Value → Nat)
    (C : Set S.Value) (reports : Set (World P S.EventType)) (v : S.Value) : Prop :=
  Reported M σ Root rank C reports .high v ∨
    ((∀ u, ¬ Reported M σ Root rank C reports .high u) ∧ Reported M σ Root rank C reports .direct v)

variable {rank : S.Value → Nat} {w : World P S.EventType} {C : Set S.Value}
variable {R : Set (World P S.EventType)} {d : Band} {a v u : S.Value}

private theorem decided_reported (env : HBB4.Env σ M) (hw : w.time ⪯ M.history.val)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j)
    (hh : Handoff M σ Root rank w C R) (ha : a ∈ C) (hd : DecisionCert M σ Root rank d w a v) :
    Reported M σ Root rank C R d v := by
  obtain ⟨b,hb,T,hT,ht⟩ := hh.quorum
  obtain ⟨Q,hQ,hq⟩ := hd
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
    (φ := Formula.seq)).mp (env.1.correlationSeq hw (hc a ha b hb)) Q hQ T hT
  obtain ⟨e,he,hep,hv⟩ := hq p hp.1
  obtain ⟨t,ht,htp⟩ := ht p hp.2
  have hp' := hep.trans htp.symm
  rcases hs e t he (hh.observed t ht) hep htp with het | hte | rfl
  · exact ⟨t, ht, e, het, hp', a, ha, hv⟩
  · exact (hh.sealed t ht e hte hp'.symm a ha v d hv).elim
  · exact (hh.distinct e ht a ha v d hv).elim

private theorem support_agrees (h : VoteRules M σ Root) (env : HBB4.Env σ M) (hw : w.time ⪯ M.history.val)
    {e f : World P S.EventType} (he : e ≪ w) (hf : f ≪ w) {b : S.Value}
    (hc : Row M σ w a b) (hda : maxDepth M (Correlated M σ.correlationSymb) a ≤ rank a+1)
    (hdb : maxDepth M (Correlated M σ.correlationSymb) b ≤ rank b+1)
    (hv : Supports M σ Root rank d e a v) (hu : Supports M σ Root rank d f b u) : v = u := by
  cases d with
  | high =>
    apply Classical.byContradiction
    intro hn
    have hba := env.1.correlationSymm hw hc
    have x := LearnerEchoRankSafety.conflicting_rank_lt h env hw (env.1.correlationTrans hw hc hba) hc hn hda
      (n := rank a+1) (k := rank b+1) ⟨e,he,hv⟩ ⟨f,hf,hu⟩
    have y := LearnerEchoRankSafety.conflicting_rank_lt h env hw (env.1.correlationTrans hw hba hc) hba (Ne.symm hn) hdb
      (n := rank b+1) (k := rank a+1) ⟨f,hf,hu⟩ ⟨e,he,hv⟩
    omega
  | direct =>
    exact h.root_agree hw hc (h.root_mono hw he hv.2) (h.root_mono hw hf hu.2)

private theorem reports_agree (h : VoteRules M σ Root) (env : HBB4.Env σ M) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ rank k+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (hh : Handoff M σ Root rank w C R)
    (hv : Reported M σ Root rank C R d v) (hu : Reported M σ Root rank C R d u) : v = u := by
  obtain ⟨t,ht,e,het,_,a,ha,hev⟩ := hv
  obtain ⟨s,hs,f,hfs,_,b,hb,hfu⟩ := hu
  exact support_agrees h env hw (accessible_trans hw het (hh.observed t ht))
    (accessible_trans hw hfs (hh.observed s hs)) (hc a ha b hb) (hdepth a ha) (hdepth b hb) hev hfu

private theorem cert_below_vote (h : VoteRules M σ Root) (hw : w.time ⪯ M.history.val)
    {f : World P S.EventType} (hf : f ≪ w) {s m : Nat}
    (hlt : s < m) (hv : ⟪f⟫ ⊨[M] σ.vote a v m) : ⟪w⟫ ⊨[M] σ.voteCertificate a v s := by
  obtain ⟨g,hg,hcert⟩ := LearnerEchoCertificateSafety.cert_of_higher_vote h (predecessor_possible hw hf) hlt hv
  rcases hg with hg | rfl
  · exact quorum_lift hw (accessible_trans hw hg hf) hcert
  · exact quorum_lift hw hf hcert

private theorem direct_decision_high_report (h : VoteRules M σ Root) (env : HBB4.Env σ M) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ rank k+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (hh : Handoff M σ Root rank w C R)
    (ha : a ∈ C) (hv : DecisionCert M σ Root rank .direct w a v)
    (hu : Reported M σ Root rank C R .high u) : v = u := by
  obtain ⟨Q,hQ,hq⟩ := hv
  have hcert : ⟪w⟫ ⊨[M] σ.voteCertificate a v (rank a) := by
    apply quorum_exists_iff.mpr
    refine ⟨Q,hQ,?_⟩
    intro p hp
    obtain ⟨e,he,hep,hev⟩ := hq p hp
    exact ⟨e,he,hep,hev.1⟩
  obtain ⟨t,ht,f,hft,_,b,hb,hvote⟩ := hu
  have hf := accessible_trans hw hft (hh.observed t ht)
  by_cases hlt : rank a < rank b+1
  · exact LearnerEchoCertificateSafety.certificates_agree_at h env hw (hc a ha b hb) (hdepth a ha) hcert
      (cert_below_vote h hw hf hlt hvote)
  · apply Classical.byContradiction
    intro hne
    obtain ⟨e,he,hev⟩ := quorum_witness hcert
    have hbd := hdepth b hb
    have bad := LearnerEchoRankSafety.conflicting_rank_lt h env hw (hc b hb b hb) (hc b hb a ha) (Ne.symm hne) hbd
      (n := rank b+1) (k := rank a) ⟨f,hf,hvote⟩ ⟨e,he,hev⟩
    omega

/-- A whole quorum of seals nominates precisely the value of any normal
decision in the class. The reports need not see the decision or its quorum. -/
theorem handoff_iff_decided (h : VoteRules M σ Root) (env : HBB4.Env σ M) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ rank k+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (hh : Handoff M σ Root rank w C R)
    (ha : a ∈ C) (hv : DecisionCert M σ Root rank d w a v) :
    Nominates M σ Root rank C R u ↔ u = v := by
  classical
  have hr := decided_reported env hw hc hh ha hv
  cases d with
  | high =>
    constructor
    · rintro (hu | ⟨hn,_⟩)
      · exact reports_agree h env hw hdepth hc hh hu hr
      · exact (hn v hr).elim
    · rintro rfl
      exact Or.inl hr
  | direct =>
    constructor
    · rintro (hu | ⟨_,hu⟩)
      · exact (direct_decision_high_report h env hw hdepth hc hh ha hv hu).symm
      · exact reports_agree h env hw hdepth hc hh hu hr
    · rintro rfl
      by_cases hhi : ∃ x, Reported M σ Root rank C R .high x
      · obtain ⟨x,hx⟩ := hhi
        have hval := direct_decision_high_report h env hw hdepth hc hh ha hv hx
        exact Or.inl (hval ▸ hx)
      · exact Or.inr ⟨fun x hx => hhi ⟨x,hx⟩, hr⟩

/-- A quorum of tuples satisfying a predicate is observed strictly before `w`. -/
def SignedQuorum (M : Model S P) (w : World P S.EventType) (a : S.Value)
    (F : World P S.EventType → Prop) : Prop :=
  ∃ Q ∈ (M.learner a).quorums, ∀ p ∈ Q, ∃ e, e ≪ w ∧ e.place = p ∧ F e

private theorem signed_lift {e : World P S.EventType} {F : World P S.EventType → Prop}
    (hw : w.time ⪯ M.history.val) (he : e ≪ w) (hq : SignedQuorum M e a F) :
    SignedQuorum M w a F := by
  obtain ⟨Q,hQ,h⟩ := hq
  refine ⟨Q,hQ,fun p hp => ?_⟩
  obtain ⟨f,hfe,hfp,hf⟩ := h p hp
  exact ⟨f,accessible_trans hw hfe he,hfp,hf⟩

private theorem signed_witness {F : World P S.EventType → Prop}
    (hq : SignedQuorum M w a F) : ∃ e, e ≪ w ∧ F e := by
  obtain ⟨Q,hQ,h⟩ := hq
  obtain ⟨p,hp,_⟩ := (M.learner a).pairwiseInter hQ hQ
  obtain ⟨e,he,_,hf⟩ := h p hp
  exact ⟨e,he,hf⟩

/-- Interpret the two recovery event labels, together with their local justification.
Tuple equality includes the event label. Echo values are also preserved on
a signer's own causal chain. -/
structure RecoveryRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (rank : S.Value → Nat) where
  echo : Set S.Value → S.Value → World P S.EventType → Prop
  ready : Set S.Value → S.Value → World P S.EventType → Prop
  echoSame : ∀ {C v u e}, echo C v e → echo C u e → v = u
  echoNE : ∀ {C v u e f}, e ≪ f → e.place = f.place → echo C v e → echo C u f → v = u
  echoReport : ∀ {C v e}, e ∈ M.history.val → echo C v e →
    ∃ R, Handoff M σ Root rank e C R ∧ Nominates M σ Root rank C R v
  readyPast : ∀ {C v e}, e ∈ M.history.val → ready C v e →
    (∃ k ∈ C, SignedQuorum M e k (echo C v)) ∨ ∃ f, f ≪ e ∧ ready C v f

/-- A ready message, including a relayed one, is rooted in a quorum of recovery echoes. -/
theorem ready_origin (rules : RecoveryRules M σ Root rank)
    (hw : w.time ⪯ M.history.val) (hready : ∃ e, e ≪ w ∧ rules.ready C v e) :
    ∃ k ∈ C, SignedQuorum M w k (rules.echo C v) := by
  obtain ⟨e,⟨he,hr⟩,hmin⟩ := exists_causally_minimal
    (fun e => e ≪ w ∧ rules.ready C v e) hready
  have hem := PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh) hw e he
  rcases rules.readyPast hem hr with ⟨k,hk,hq⟩ | ⟨f,hfe,hfr⟩
  · exact ⟨k,hk,signed_lift hw he hq⟩
  · exact (hmin f hfe ⟨accessible_trans hw hfe he,hfr⟩).elim

/-- Every pair of recovery-ready messages with the same frozen tag agrees. -/
theorem ready_agrees (env : HBB4.Env σ M) (rules : RecoveryRules M σ Root rank)
    (hw : w.time ⪯ M.history.val) (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j)
    (hv : ∃ e, e ≪ w ∧ rules.ready C v e) (hu : ∃ f, f ≪ w ∧ rules.ready C u f) :
    v = u := by
  obtain ⟨a,ha,Q,hQ,hq⟩ := ready_origin rules hw hv
  obtain ⟨b,hb,T,hT,ht⟩ := ready_origin rules hw hu
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
    (φ := Formula.seq)).mp (env.1.correlationSeq hw (hc a ha b hb)) Q hQ T hT
  obtain ⟨e,he,hep,hev⟩ := hq p hp.1
  obtain ⟨f,hf,hfp,hfu⟩ := ht p hp.2
  rcases hs e f he hf hep hfp with hef | hfe | rfl
  · exact rules.echoNE hef (hep.trans hfp.symm) hev hfu
  · exact (rules.echoNE hfe (hfp.trans hep.symm) hfu hev).symm
  · exact rules.echoSame hev hfu

private theorem Handoff.lift (hw : w.time ⪯ M.history.val) {e : World P S.EventType}
    (he : e ≪ w) (hh : Handoff M σ Root rank e C R) : Handoff M σ Root rank w C R :=
  { hh with observed := fun t ht => accessible_trans hw (hh.observed t ht) he }

/-- A recovery-ready message also agrees with a possibly hidden normal decision. -/
theorem ready_agrees_with_normal (h : VoteRules M σ Root) (env : HBB4.Env σ M) (rules : RecoveryRules M σ Root rank)
    (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ rank k+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (ha : a ∈ C)
    (hv : DecisionCert M σ Root rank d w a v) (hu : ∃ f, f ≪ w ∧ rules.ready C u f) :
    u = v := by
  obtain ⟨_,_,hq⟩ := ready_origin rules hw hu
  obtain ⟨e,he,hecho⟩ := signed_witness hq
  obtain ⟨R,hh,hn⟩ := rules.echoReport
    (PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh) hw e he) hecho
  exact (handoff_iff_decided h env hw hdepth hc (hh.lift hw he) ha hv).mp hn

private theorem normal_cert (h : VoteRules M σ Root) (hw : w.time ⪯ M.history.val)
    {rank : S.Value → Nat} {m : Nat} (hm : m ≤ rank a)
    (hv : DecisionCert M σ Root rank d w a v) : ⟪w⟫ ⊨[M] σ.voteCertificate a v m := by
  obtain ⟨Q,hQ,hq⟩ := hv
  have one := (M.learner a).pairwiseInter hQ hQ
  cases d with
  | direct =>
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · obtain ⟨p,hp,_⟩ := one
      obtain ⟨e,he,_,hev⟩ := hq p hp
      exact cert_below_vote h hw he hlt hev.1
    · apply quorum_exists_iff.mpr
      refine ⟨Q,hQ,fun p hp => ?_⟩
      obtain ⟨e,he,hep,hev⟩ := hq p hp
      exact ⟨e,he,hep,hev.1⟩
  | high =>
    obtain ⟨p,hp,_⟩ := one
    obtain ⟨e,he,_,hev⟩ := hq p hp
    exact cert_below_vote h hw he (Nat.lt_succ_of_le hm) hev

/-- The three modes of externally observable decision evidence at a later observer:
two normal supports, or a ready quorum belonging to an anchored trigger class. -/
def Outcome (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) (rank : S.Value → Nat)
    (rules : RecoveryRules M σ Root rank) (w : World P S.EventType) (a v : S.Value) : Prop :=
  (∃ d, DecisionCert M σ Root rank d w a v) ∨
    ∃ C, a ∈ C ∧ (∃ t, t ≪ w ∧ ∃ b, Trigger M σ rank t b C) ∧
      ∃ k ∈ C, SignedQuorum M w k (rules.ready C v)

/-- Cross-mode agreement. The two recovery tags are allowed to be different:
the proof derives their equality when their target learners are correlated. -/
theorem outcomes_agree (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    (rules : RecoveryRules M σ Root rank) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k, maxDepth M (Correlated M σ.correlationSymb) k ≤ rank k+1) {b : S.Value}
    (hab : Row M σ w a b) (hv : Outcome M σ Root rank rules w a v) (hu : Outcome M σ Root rank rules w b u) :
    v = u := by
  have lock : ∀ {C}, (∃ t, t ≪ w ∧ ∃ b, Trigger M σ rank t b C) →
      ∀ k ∈ C, Row M σ w k = C := by
    rintro C ⟨t,ht,b,htr⟩ k hk
    exact LearnerEchoRankSafety.frozen_class h env hdepth (predecessor_possible hw ht) hw ht htr hk
  have pair : ∀ {C : Set S.Value}, (∀ k ∈ C, Row M σ w k = C) →
      ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j := by
    intro C hC i hi j hj
    rw [hC i hi]
    exact hj
  rcases hv with ⟨d,hd⟩ | ⟨A,ha,htrA,k,_,hv⟩ <;>
    rcases hu with ⟨e,he⟩ | ⟨D,hb,htrD,l,_,hu⟩
  · by_cases hr : rank a ≤ rank b
    · exact LearnerEchoCertificateSafety.certificates_agree_at h env hw hab (hdepth a)
        (normal_cert h hw (Nat.le_refl _) hd) (normal_cert h hw hr he)
    · exact (LearnerEchoCertificateSafety.certificates_agree_at h env hw (env.1.correlationSymm hw hab) (hdepth b)
        (normal_cert h hw (Nat.le_refl _) he) (normal_cert h hw (Nat.le_of_not_ge hr) hd)).symm
  · have hD := lock htrD
    have had : a ∈ D := by
      change D a
      rw [← hD b hb]
      exact env.1.correlationSymm hw hab
    exact (ready_agrees_with_normal h env rules hw (fun i _ => hdepth i) (pair hD) had hd
      (signed_witness hu)).symm
  · have hA := lock htrA
    have hba : b ∈ A := by
      change A b
      rw [← hA a ha]
      exact hab
    exact ready_agrees_with_normal h env rules hw (fun i _ => hdepth i) (pair hA) hba he
      (signed_witness hv)
  · have hA := lock htrA
    have hD := lock htrD
    have hba : b ∈ A := by
      change A b
      rw [← hA a ha]
      exact hab
    have hAD := (hA b hba).symm.trans (hD b hb)
    subst D
    exact ready_agrees env rules hw (pair hA) (signed_witness hv) (signed_witness hu)

/-- info: 'ModalDistribution.LowerBound.LearnerEchoRecoverySafety.handoff_iff_decided'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handoff_iff_decided

/-- info: 'ModalDistribution.LowerBound.LearnerEchoRecoverySafety.outcomes_agree'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outcomes_agree

end ModalDistribution.LowerBound.LearnerEchoRecoverySafety
