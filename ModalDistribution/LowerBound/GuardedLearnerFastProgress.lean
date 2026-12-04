import ModalDistribution.LowerBound.GuardedLearnerFastSaturation
import ModalDistribution.LowerBound.GuardedLearnerFastHandoff

/-! # Progress at a saturated guarded-recovery history

All live participants read the same normalized visible history. Quorum
certificates therefore follow directly from the saturated action facts.
No extra dissemination or stronger fairness assumption is used here.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Progress

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (view Seen Own Cert Matches signs seen_iff own_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open Completion (Present Saturated)
open ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable {cfg : Config P V} {H : History P (signature V).EventType} {live : List P}

/-- Every conflicting own rank can be outranked, and no own frozen-class
seal forbids a new normal supporting vote. -/
def Unblocked (cfg : Config P V) (H : History P (signature V).EventType)
    (p : P) (b v : V) : Prop :=
  (∀ n a u, Own (view cfg.correlation p H.val) p ⟨.vote n,[a,u]⟩ →
    cfg.correlation p H.val b a → u ≠ v →
    ∃ c m, n < m ∧ cfg.correlation p H.val b c ∧
      Seen (view cfg.correlation p H.val) ⟨.vote m,[c,v]⟩) ∧
  (∀ C, b ∈ C → ¬ Own (view cfg.correlation p H.val) p
    ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag))

def VisibleTag (cfg : Config P V) (H : History P (signature V).EventType) (C : Set V) : Prop :=
  ∃ t ∈ H.val, ∃ a,
    t.event = .some ((Action.trigger C a : Action V cfg.ceiling).atom cfg.classCode cfg.tag)

theorem present_seen {p : P} {act : Action V cfg.ceiling}
    (present : Present cfg H p act) (observer : P) :
    Seen (view cfg.correlation observer H.val) (act.atom cfg.classCode cfg.tag) := by
  obtain ⟨w,member,_,label⟩ := present
  exact seen_iff.mpr ⟨w,member,label⟩

theorem visible_tag {C : Set V} (tag : VisibleTag cfg H C) (p : P) :
    ∃ a, Seen (view cfg.correlation p H.val)
      ((Action.trigger C a : Action V cfg.ceiling).atom cfg.classCode cfg.tag) := by
  obtain ⟨w,member,a,label⟩ := tag
  exact ⟨a,seen_iff.mpr ⟨w,member,label⟩⟩

theorem quorum_cert {b : V} {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums)
    {E : (signature V).EventType}
    (present : ∀ q ∈ Q, ∃ w ∈ H.val, w.place = q ∧ w.event = .some E)
    (p : P) : Cert cfg.topology (view cfg.correlation p H.val) b E := by
  refine ⟨Q,quorum,?_⟩
  intro q member
  obtain ⟨w,inside,author,label⟩ := present q member
  exact ⟨w,author,⟨inside,by rw [label]; exact fun impossible => nomatch impossible⟩,label⟩

/-- Private learner echoes and original public echoes can jointly form
one root certificate. -/
theorem echo_quorum {b v : V} {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums)
    (present : ∀ q ∈ Q, ∃ w ∈ H.val, w.place = q ∧ EchoLabel b v w)
    (p : P) : EchoCert cfg (view cfg.correlation p H.val) b v := by
  refine ⟨Q,quorum,?_⟩
  intro q member
  obtain ⟨w,inside,author,label⟩ := present q member
  refine ⟨w,author,⟨inside,?_⟩,label⟩
  rcases label with privateEcho | publicEcho
  · rw [privateEcho]
    exact fun impossible => nomatch impossible
  · rw [publicEcho]
    exact fun impossible => nomatch impossible

/-- A guarded unblocked quorum supplies every rank through the high
support rank, then all live participants deliver. -/
theorem ascend (sat : Saturated cfg live H) {b v : V}
    (bound : cfg.rank b ≤ cfg.ceiling) (member : b ∈ cfg.learners)
    (guarded : cfg.guarded H b v)
    (safe : Safe cfg.seed H cfg.topology cfg.correlation cfg.budget b v)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums)
    (qlive : ∀ q ∈ Q, q ∈ live)
    (free : ∀ q ∈ Q, Unblocked cfg H q b v)
    (base : ∀ q ∈ Q, EchoCert cfg (view cfg.correlation q H.val) b v ∨
      ∃ a m, cfg.correlation q H.val b a ∧
        Seen (view cfg.correlation q H.val) ⟨.vote m,[a,v]⟩) :
    ∀ p ∈ live, Present cfg H p (.deliver b v) := by
  have votes (n : Nat) (rankBound : n ≤ cfg.rank b+1) :
      ∀ q ∈ Q, ∃ w ∈ H.val, w.place = q ∧ w.event = .some ⟨.vote n,[b,v]⟩ := by
    induction n with
    | zero =>
      intro q inside
      have clear := free q inside
      exact sat q (qlive q inside) (.vote b v ⟨0,by omega⟩)
        ⟨member,guarded,base q inside,clear.1 0,
          fun C linked sealedOwn => (clear.2 C linked sealedOwn).elim⟩
    | succ n ih =>
      have previous := ih (by omega)
      intro q inside
      have clear := free q inside
      exact sat q (qlive q inside) (.vote b v ⟨n+1,by omega⟩)
        ⟨member,guarded,quorum_cert quorum previous q,clear.1 (n+1),
          fun C linked sealedOwn => (clear.2 C linked sealedOwn).elim⟩
  intro p liveP
  exact sat p liveP (.deliver b v)
    ⟨member,safe,Or.inl ⟨.high,quorum_cert quorum (votes (cfg.rank b+1) (Nat.le_refl _)) p⟩⟩

theorem recovery_finish (sat : Saturated cfg live H) {b v : V} {C : Set V}
    (member : b ∈ cfg.learners)
    (safe : Safe cfg.seed H cfg.topology cfg.correlation cfg.budget b v)
    (tag : VisibleTag cfg H C) (linked : b ∈ C)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums)
    (ready : ∀ q ∈ Q, Present cfg H q (.readyR C v)) :
    ∀ p ∈ live, Present cfg H p (.deliver b v) := by
  intro p liveP
  exact sat p liveP (.deliver b v)
    ⟨member,safe,Or.inr ⟨C,linked,visible_tag tag p,b,linked,quorum_cert quorum ready p⟩⟩

/-- A frozen class with one handoff nomination obtains a full live
recovery echo quorum, a ready quorum, and delivery. -/
theorem sealed_recovery (sat : Saturated cfg live H) {b v : V} {C : Set V}
    (member : b ∈ cfg.learners)
    (safe : Safe cfg.seed H cfg.topology cfg.correlation cfg.budget b v)
    (tag : VisibleTag cfg H C) (linked : b ∈ C)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums) (qlive : ∀ q ∈ Q, q ∈ live)
    (nominates : ∀ q ∈ live, Cert cfg.topology (view cfg.correlation q H.val) b
      ((Action.seal C : Action V cfg.ceiling).atom cfg.classCode cfg.tag) →
      Handoff cfg (view cfg.correlation q H.val) C v)
    (uniqueEcho : ∀ e ∈ H.val, ∀ u : V,
      e.event = .some ((Action.echoR C u : Action V cfg.ceiling).atom cfg.classCode cfg.tag) → u = v) :
    ∀ p ∈ live, Present cfg H p (.deliver b v) := by
  have seals (q : P) (inside : q ∈ Q) : Present cfg H q (.seal C) :=
    sat q (qlive q inside) (.seal C) (visible_tag tag q)
  have echoes (q : P) (inside : q ∈ Q) : Present cfg H q (.echoR C v) := by
    apply sat q (qlive q inside) (.echoR C v)
    refine ⟨nominates q (qlive q inside) (quorum_cert quorum seals q),?_⟩
    intro u own
    obtain ⟨e,seen,_,label⟩ := own_iff.mp own
    exact (uniqueEcho e seen u label).symm
  have readies (q : P) (inside : q ∈ Q) : Present cfg H q (.readyR C v) :=
    sat q (qlive q inside) (.readyR C v) (Or.inl ⟨b,linked,quorum_cert quorum echoes q⟩)
  exact recovery_finish sat member safe tag linked quorum readies

/-- A visible high-enough source vote either unblocks normal ascent or
forces a visible trigger for the target's frozen class. -/
theorem normal_no_tag (sat : Saturated cfg live H)
    (fresh : Fresh cfg) (rules : Rules cfg H)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ H))
    {a b v : V} {n : Nat} (rank : cfg.rank a ≤ n)
    (bound : cfg.rank b ≤ cfg.ceiling) (member : b ∈ cfg.learners)
    (guarded : cfg.guarded H b v)
    (safe : Safe cfg.seed H cfg.topology cfg.correlation cfg.budget b v)
    (edge : ∀ p, cfg.correlation p H.val a b)
    {Q : Set P} (quorum : Q ∈ (cfg.topology b).quorums) (qlive : ∀ q ∈ Q, q ∈ live)
    (source : ∃ e ∈ H.val, e.event = .some ⟨.vote n,[a,v]⟩)
    (none : ∀ C, b ∈ C → ¬ VisibleTag cfg H C) :
    ∀ p ∈ live, Present cfg H p (.deliver b v) := by
  let M := PaddedEcho.run cfg.topology cfg.correlation ∅ H
  have env : HBB4.Env cfg.symbols M := valid.1
  have corr := PaddedEcho.run_corr cfg.topology cfg.correlation (∅ : Set P) H
  have symmetry (p : P) {i j : V} (related : cfg.correlation p H.val i j) :
      cfg.correlation p H.val j i :=
    (correlated_iff corr (finalWorld M p) j i).mp
      (env.1.correlationSymm (PreHistory.happensBeforeEq_refl _)
        ((correlated_iff corr (finalWorld M p) i j).mpr related))
  have transitive (p : P) {i j k : V}
      (first : cfg.correlation p H.val i j) (second : cfg.correlation p H.val j k) :
      cfg.correlation p H.val i k :=
    (correlated_iff corr (finalWorld M p) i k).mp
      (env.1.correlationTrans (PreHistory.happensBeforeEq_refl _)
        ((correlated_iff corr (finalWorld M p) i j).mpr first)
        ((correlated_iff corr (finalWorld M p) j k).mpr second))
  have seen (p : P) : Seen (view cfg.correlation p H.val) ⟨.vote n,[a,v]⟩ := seen_iff.mpr source
  apply ascend sat bound member guarded safe quorum qlive
  · intro q inside
    refine ⟨?_,?_⟩
    · intro m c u own related different
      by_cases lower : m < n
      · exact ⟨a,n,lower,symmetry q (edge q),seen q⟩
      · let C : Set V := cfg.correlation q H.val a
        have action : Permitted cfg q H (.trigger C a) := by
          refine ⟨rfl,a,c,v,u,n,m,transitive q (edge q) (symmetry q (edge q)),
            transitive q (edge q) related,Ne.symm different,rank,by omega,seen q,?_⟩
          obtain ⟨e,seenE,_,label⟩ := own_iff.mp own
          exact seen_iff.mpr ⟨e,seenE,label⟩
        obtain ⟨t,insideT,_,label⟩ := sat q (qlive q inside) (.trigger C a) action
        exact (none C (edge q) ⟨t,insideT,a,label⟩).elim
    · intro C linked own
      obtain ⟨e,insideE,_,label⟩ := own_iff.mp own
      obtain ⟨c,trigger⟩ := auxiliary_rule cfg fresh rules insideE (act := .seal C) trivial label
      obtain ⟨t,before,tagLabel⟩ := seen_iff.mp trigger
      exact none C linked ⟨t,H.time_subset insideE t before,c,tagLabel⟩
  · intro q _
    exact Or.inr ⟨a,n,symmetry q (edge q),seen q⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.Progress.normal_no_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_no_tag

end ModalDistribution.LowerBound.GuardedLearnerFast.Progress
