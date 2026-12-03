import ModalDistribution.LowerBound.OwnCompatibility

/-!
# Sealing a class after the budget is exhausted

A normal decision uses a quorum of direct rank-`r` votes or of rank-`r+1`
votes. A direct vote has an echo certificate of its own learner in its past.
Once two rank-at-least-`r` votes disagree in a row of budget `r+1`, the row
of every member is immutable. A seal reports the signer's old support for that
class and excludes later support. Every quorum of such seals must nominate
the value of any normal decision in the class, even if the decision is hidden.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

abbrev Row (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (w : World P S.EventType) (a : S.Value) :=
  Correlated M σ.correlationSymb w a

/-- An actual conflicting pair seen at the trigger and its exact class tag. -/
def Trigger (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat)
    (w : World P S.EventType) (a : S.Value) (C : Set S.Value) : Prop :=
  C = Row M σ w a ∧ ∃ i j v u n k, i ∈ C ∧ j ∈ C ∧ v ≠ u ∧
    r ≤ n ∧ r ≤ k ∧ ObservedAt M w (σ.vote i v n) ∧ ObservedAt M w (σ.vote j u k)

/-- All members of the tag have exactly this row at every subsequent observer. -/
theorem frozen_class (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    {r : Nat} (hdepth : ∀ k, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1)
    {w t : World P S.EventType} (hw : w.time ⪯ M.history.val) (ht : t.time ⪯ M.history.val)
    (hwt : w ≪ t) {a : S.Value} {C : Set S.Value} (htr : Trigger M σ r w a C)
    {b : S.Value} (hb : b ∈ C) : Row M σ t b = C := by
  obtain ⟨rfl,i,j,v,u,n,k,hi,hj,hne,hn,hk,hv,hu⟩ := htr
  have hba := h.correlationSymm hw hb
  have hrow := OwnCompatibility.row_eq_after_conflict h hCM hw ht hwt
    (h.correlationTrans hw hba hi) (h.correlationTrans hw hba hj) hne hn hk hv hu (hdepth b)
  funext x
  apply propext
  have hsame := congrFun hrow x
  change (Correlated M σ.correlationSymb w b x) = (Correlated M σ.correlationSymb t b x) at hsame
  change Correlated M σ.correlationSymb t b x ↔ Correlated M σ.correlationSymb w a x
  rw [← hsame]
  exact ⟨h.correlationTrans hw hb, h.correlationTrans hw hba⟩

inductive Band where
  | direct
  | high

/-- A direct decision support has its own learner's echo quorum in its strict past. -/
def Supports (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat)
    (s : Band) (e : World P S.EventType) (a v : S.Value) : Prop :=
  match s with
  | .direct => (⟪e⟫ ⊨[M] σ.vote a v r) ∧ (⟪e⟫ ⊨[M] σ.echoCertificate a v)
  | .high => ⟪e⟫ ⊨[M] σ.vote a v (r+1)

/-- All signatures supporting one normal decision are in the observer's past. -/
def DecisionCert (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat)
    (s : Band) (w : World P S.EventType) (a v : S.Value) : Prop :=
  ∃ Q ∈ (M.learner a).quorums, ∀ p ∈ Q, ∃ e, e ≪ w ∧ e.place = p ∧ Supports M σ r s e a v

/-- The report tuples (possibly with redundant seals) cover the handoff quorum.
A seal is disjoint from both kinds of normal support and forbids the signer's
subsequent normal support for any member of the tagged class. -/
structure Handoff (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat)
    (w : World P S.EventType) (C : Set S.Value) (reports : Set (World P S.EventType)) : Prop where
  quorum : ∃ a ∈ C, ∃ Q ∈ (M.learner a).quorums, ∀ p ∈ Q, ∃ t ∈ reports, t.place = p
  observed : ∀ t ∈ reports, t ≪ w
  distinct : ∀ t ∈ reports, ∀ a ∈ C, ∀ v s, ¬ Supports M σ r s t a v
  sealed : ∀ t ∈ reports, ∀ e, t ≪ e → t.place = e.place → ∀ a ∈ C, ∀ v s,
    ¬ Supports M σ r s e a v

/-- Reported support is an actual, earlier vote of the same signer. -/
def Reported (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat)
    (C : Set S.Value) (reports : Set (World P S.EventType)) (s : Band) (v : S.Value) : Prop :=
  ∃ t ∈ reports, ∃ e, e ≪ t ∧ e.place = t.place ∧ ∃ a ∈ C, Supports M σ r s e a v

/-- A high report takes precedence over every direct report. -/
def Nominates (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat)
    (C : Set S.Value) (reports : Set (World P S.EventType)) (v : S.Value) : Prop :=
  Reported M σ r C reports .high v ∨
    ((∀ u, ¬ Reported M σ r C reports .high u) ∧ Reported M σ r C reports .direct v)

variable {r : Nat} {w : World P S.EventType} {C : Set S.Value}
variable {R : Set (World P S.EventType)} {d : Band} {a v u : S.Value}

private theorem decided_reported (h : ProtocolVM M σ) (hw : w.time ⪯ M.history.val)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j)
    (hh : Handoff M σ r w C R) (ha : a ∈ C) (hd : DecisionCert M σ r d w a v) :
    Reported M σ r C R d v := by
  obtain ⟨b,hb,T,hT,ht⟩ := hh.quorum
  obtain ⟨Q,hQ,hq⟩ := hd
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
    (φ := Formula.seq)).mp (h.correlationSeq hw (hc a ha b hb)) Q hQ T hT
  obtain ⟨e,he,hep,hv⟩ := hq p hp.1
  obtain ⟨t,ht,htp⟩ := ht p hp.2
  have hp' := hep.trans htp.symm
  rcases hs e t he (hh.observed t ht) hep htp with het | hte | rfl
  · exact ⟨t, ht, e, het, hp', a, ha, hv⟩
  · exact (hh.sealed t ht e hte hp'.symm a ha v d hv).elim
  · exact (hh.distinct e ht a ha v d hv).elim

private theorem support_agrees (h : ProtocolVM M σ) (hw : w.time ⪯ M.history.val)
    {e f : World P S.EventType} (he : e ≪ w) (hf : f ≪ w) {b : S.Value}
    (hc : Row M σ w a b) (hd : maxDepth M (Correlated M σ.correlationSymb) a ≤ r+1)
    (hv : Supports M σ r d e a v) (hu : Supports M σ r d f b u) : v = u := by
  cases d with
  | high =>
    apply Classical.byContradiction
    intro hn
    have hchain := ThyHBB4C.VM.conflict_yields_strict_depth_chain h hw
      (h.correlationTrans hw hc (h.correlationSymm hw hc)) hc hn (Nat.le_refl (r+1))
      (Nat.le_refl (r+1)) ⟨e,he,hv⟩ ⟨f,hf,hu⟩
    have hbound := strictEndingDepthChain_le hchain
    omega
  | direct =>
    obtain ⟨x,y,hx,hy,hxy,hvx,huy,hord⟩ := quorum_pair h.toBaseProtocol hw hc
      (quorum_lift hw he hv.2) (quorum_lift hw hf hu.2)
    rcases hord with hlt | hgt | rfl
    · exact (h.echoNE (predecessor_possible hw hy) huy
        ((Sat.past _ _ _).mpr ⟨x,hlt,hxy,hvx⟩)).symm
    · exact h.echoNE (predecessor_possible hw hx) hvx
        ((Sat.past _ _ _).mpr ⟨y,hgt,hxy.symm,huy⟩)
    · exact echo_value_eq hvx huy

private theorem reports_agree (h : ProtocolVM M σ) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (hh : Handoff M σ r w C R)
    (hv : Reported M σ r C R d v) (hu : Reported M σ r C R d u) : v = u := by
  obtain ⟨t,ht,e,het,_,a,ha,hev⟩ := hv
  obtain ⟨s,hs,f,hfs,_,b,hb,hfu⟩ := hu
  exact support_agrees h hw (accessible_trans hw het (hh.observed t ht))
    (accessible_trans hw hfs (hh.observed s hs)) (hc a ha b hb) (hdepth a ha) hev hfu

private theorem direct_decision_high_report (h : ProtocolVM M σ) (hw : w.time ⪯ M.history.val)
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) a ≤ r+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (hh : Handoff M σ r w C R)
    (ha : a ∈ C) (hv : DecisionCert M σ r .direct w a v)
    (hu : Reported M σ r C R .high u) : v = u := by
  obtain ⟨Q,hQ,hq⟩ := hv
  have hcert : ⟪w⟫ ⊨[M] σ.voteCertificate a v r := by
    apply quorum_exists_iff.mpr
    refine ⟨Q,hQ,?_⟩
    intro p hp
    obtain ⟨e,he,hep,hev⟩ := hq p hp
    exact ⟨e,he,hep,hev.1⟩
  obtain ⟨t,ht,f,hft,_,b,hb,hvote⟩ := hu
  have hf := accessible_trans hw hft (hh.observed t ht)
  have hcert' := h.voteN? (predecessor_possible hw hf) hvote
  exact CertificateSafety.certificates_agree_at h hw (hc a ha b hb) hdepth hcert
    (quorum_lift hw hf hcert')

/-- A whole quorum of seals nominates precisely the value of any normal
decision in the class. The reports need not see the decision or its quorum. -/
theorem handoff_iff_decided (h : ProtocolVM M σ) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (hh : Handoff M σ r w C R)
    (ha : a ∈ C) (hv : DecisionCert M σ r d w a v) :
    Nominates M σ r C R u ↔ u = v := by
  classical
  have hr := decided_reported h hw hc hh ha hv
  cases d with
  | high =>
    constructor
    · rintro (hu | ⟨hn,_⟩)
      · exact reports_agree h hw hdepth hc hh hu hr
      · exact (hn v hr).elim
    · rintro rfl
      exact Or.inl hr
  | direct =>
    constructor
    · rintro (hu | ⟨_,hu⟩)
      · exact (direct_decision_high_report h hw (hdepth a ha) hc hh ha hv hu).symm
      · exact reports_agree h hw hdepth hc hh hu hr
    · rintro rfl
      by_cases hhi : ∃ x, Reported M σ r C R .high x
      · obtain ⟨x,hx⟩ := hhi
        have hval := direct_decision_high_report h hw (hdepth a ha) hc hh ha hv hx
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
structure RecoveryRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat) where
  echo : Set S.Value → S.Value → World P S.EventType → Prop
  ready : Set S.Value → S.Value → World P S.EventType → Prop
  echoSame : ∀ {C v u e}, echo C v e → echo C u e → v = u
  echoNE : ∀ {C v u e f}, e ≪ f → e.place = f.place → echo C v e → echo C u f → v = u
  echoReport : ∀ {C v e}, e ∈ M.history.val → echo C v e →
    ∃ R, Handoff M σ r e C R ∧ Nominates M σ r C R v
  readyPast : ∀ {C v e}, e ∈ M.history.val → ready C v e →
    (∃ k ∈ C, SignedQuorum M e k (echo C v)) ∨ ∃ f, f ≪ e ∧ ready C v f

/-- A ready message, including a relayed one, is rooted in a quorum of recovery echoes. -/
theorem ready_origin (rules : RecoveryRules M σ r)
    (hw : w.time ⪯ M.history.val) (hready : ∃ e, e ≪ w ∧ rules.ready C v e) :
    ∃ k ∈ C, SignedQuorum M w k (rules.echo C v) := by
  obtain ⟨e,⟨he,hr⟩,hmin⟩ := exists_causally_minimal
    (fun e => e ≪ w ∧ rules.ready C v e) hready
  have hem := PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh) hw e he
  rcases rules.readyPast hem hr with ⟨k,hk,hq⟩ | ⟨f,hfe,hfr⟩
  · exact ⟨k,hk,signed_lift hw he hq⟩
  · exact (hmin f hfe ⟨accessible_trans hw hfe he,hfr⟩).elim

/-- Every pair of recovery-ready messages with the same frozen tag agrees. -/
theorem ready_agrees (h : ProtocolVM M σ) (rules : RecoveryRules M σ r)
    (hw : w.time ⪯ M.history.val) (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j)
    (hv : ∃ e, e ≪ w ∧ rules.ready C v e) (hu : ∃ f, f ≪ w ∧ rules.ready C u f) :
    v = u := by
  obtain ⟨a,ha,Q,hQ,hq⟩ := ready_origin rules hw hv
  obtain ⟨b,hb,T,hT,ht⟩ := ready_origin rules hw hu
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
    (φ := Formula.seq)).mp (h.correlationSeq hw (hc a ha b hb)) Q hQ T hT
  obtain ⟨e,he,hep,hev⟩ := hq p hp.1
  obtain ⟨f,hf,hfp,hfu⟩ := ht p hp.2
  rcases hs e f he hf hep hfp with hef | hfe | rfl
  · exact rules.echoNE hef (hep.trans hfp.symm) hev hfu
  · exact (rules.echoNE hfe (hfp.trans hep.symm) hfu hev).symm
  · exact rules.echoSame hev hfu

private theorem Handoff.lift (hw : w.time ⪯ M.history.val) {e : World P S.EventType}
    (he : e ≪ w) (hh : Handoff M σ r e C R) : Handoff M σ r w C R :=
  { hh with observed := fun t ht => accessible_trans hw (hh.observed t ht) he }

/-- A recovery-ready message also agrees with a possibly hidden normal decision. -/
theorem ready_agrees_with_normal (h : ProtocolVM M σ) (rules : RecoveryRules M σ r)
    (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (ha : a ∈ C)
    (hv : DecisionCert M σ r d w a v) (hu : ∃ f, f ≪ w ∧ rules.ready C u f) :
    u = v := by
  obtain ⟨_,_,hq⟩ := ready_origin rules hw hu
  obtain ⟨e,he,hecho⟩ := signed_witness hq
  obtain ⟨R,hh,hn⟩ := rules.echoReport (PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh) hw e he) hecho
  exact (handoff_iff_decided h hw hdepth hc (hh.lift hw he) ha hv).mp hn

private theorem normal_cert (h : ProtocolVM M σ) (hw : w.time ⪯ M.history.val)
    (hv : DecisionCert M σ r d w a v) : ⟪w⟫ ⊨[M] σ.voteCertificate a v r := by
  obtain ⟨Q,hQ,hq⟩ := hv
  cases d with
  | direct =>
    apply quorum_exists_iff.mpr
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨e,he,hep,hev⟩ := hq p hp
    exact ⟨e,he,hep,hev.1⟩
  | high =>
    obtain ⟨p,hp,_⟩ := (M.learner a).pairwiseInter hQ hQ
    obtain ⟨e,he,_,hev⟩ := hq p hp
    exact quorum_lift hw he (h.voteN? (predecessor_possible hw he) hev)

/-- The three modes of externally observable decision evidence at a later observer:
two normal supports, or a ready quorum belonging to an anchored trigger class. -/
def Outcome (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat)
    (rules : RecoveryRules M σ r) (w : World P S.EventType) (a v : S.Value) : Prop :=
  (∃ d, DecisionCert M σ r d w a v) ∨
    ∃ C, a ∈ C ∧ (∃ t, t ≪ w ∧ ∃ b, Trigger M σ r t b C) ∧
      ∃ k ∈ C, SignedQuorum M w k (rules.ready C v)

/-- Cross-mode agreement. The two recovery tags are allowed to be different:
the proof derives their equality when their target learners are correlated. -/
theorem outcomes_agree (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    (rules : RecoveryRules M σ r) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1) {b : S.Value}
    (hab : Row M σ w a b) (hv : Outcome M σ r rules w a v) (hu : Outcome M σ r rules w b u) :
    v = u := by
  have lock : ∀ {C}, (∃ t, t ≪ w ∧ ∃ b, Trigger M σ r t b C) →
      ∀ k ∈ C, Row M σ w k = C := by
    rintro C ⟨t,ht,b,htr⟩ k hk
    exact frozen_class h hCM hdepth (predecessor_possible hw ht) hw ht htr hk
  have pair : ∀ {C : Set S.Value}, (∀ k ∈ C, Row M σ w k = C) →
      ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j := by
    intro C hC i hi j hj
    rw [hC i hi]
    exact hj
  rcases hv with ⟨d,hd⟩ | ⟨A,ha,htrA,k,_,hv⟩ <;>
    rcases hu with ⟨e,he⟩ | ⟨D,hb,htrD,l,_,hu⟩
  · exact CertificateSafety.certificates_agree_at h hw hab (hdepth a)
      (normal_cert h hw hd) (normal_cert h hw he)
  · have hD := lock htrD
    have had : a ∈ D := by
      change D a
      rw [← hD b hb]
      exact h.correlationSymm hw hab
    exact (ready_agrees_with_normal h rules hw (fun i _ => hdepth i) (pair hD) had hd
      (signed_witness hu)).symm
  · have hA := lock htrA
    have hba : b ∈ A := by
      change A b
      rw [← hA a ha]
      exact hab
    exact ready_agrees_with_normal h rules hw (fun i _ => hdepth i) (pair hA) hba he
      (signed_witness hv)
  · have hA := lock htrA
    have hD := lock htrD
    have hba : b ∈ A := by
      change A b
      rw [← hA a ha]
      exact hab
    have hAD := (hA b hba).symm.trans (hD b hb)
    subst D
    exact ready_agrees h rules hw (pair hA) (signed_witness hv) (signed_witness hu)

end ModalDistribution.LowerBound.HBB4.FrozenRecovery
