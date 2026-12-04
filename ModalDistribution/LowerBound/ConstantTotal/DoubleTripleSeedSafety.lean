import ModalDistribution.LowerBound.ConstantTotal.DepthTwoClassification
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastTargets

/-! # A depth-three seed extension under double triple intersections

The seed shape has an initial value-labelled commitment at every quorum
participant except its designated deliverer. Every quorum participant then
attests to the entire initial layer. The deliverer observes all attestations.
Two distinct common participants in every three quorums suffice for all
finite continuation tests, even when an admissible graft exposes an author
that was sequential in the original visible history.
-/

namespace ModalDistribution.LowerBound.DoubleTripleSeedSafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedFiniteTest
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType
abbrev T (L : Semifilter P) : Topology (signature V) P := fun _ => L

/-- Three quorums have a common participant distinct from any nominated one.
For a nonempty intersection this is equivalent to having at least two. -/
def DoubleTriple (L : Semifilter P) : Prop :=
  ∀ U ∈ L.quorums, ∀ Q ∈ L.quorums, ∀ R ∈ L.quorums,
    ∀ q : P, ∃ p, p ∈ U ∧ p ∈ Q ∧ p ∈ R ∧ p ≠ q

/-- Auxiliary initial commitments and the actual proposal use distinct
symbols, but their one argument always denotes the committed payload. -/
def Initial (v : V) (w : W P V) : Prop :=
  w.time = emptyHist.val ∧
    (w.event = .some ⟨.propose,[v]⟩ ∨ w.event = .some ⟨.vote 0,[v]⟩)

def Attest (v : V) (w : W P V) : Prop :=
  w.event = .some ⟨.vote 1,[v]⟩ ∧ ∀ s ∈ w.time, Initial v s

/-- The exact finite seed evidence needed for Agreement and completion. -/
structure Certificate (L : Semifilter P) (d : W P V) (v : V) where
  quorum : Set P
  quorum_ok : quorum ∈ L.quorums
  ack : P → W P V
  ack_mem : ∀ p ∈ quorum, ack p ∈ d.time
  ack_place : ∀ p ∈ quorum, (ack p).place = p
  ack_ok : ∀ p ∈ quorum, Attest v (ack p)
  proposed : ∀ p ∈ quorum, PaddedEcho.Proposed (ack p).time v
  initial : ∀ p ∈ quorum, p ≠ d.place →
    ∃ s, Initial v s ∧ s.place = p ∧ ∀ r ∈ quorum, s ∈ (ack r).time

def Shaped (L : Semifilter P) (F : H P V) : Prop :=
  ∀ d ∈ F.val, ∀ a v : V, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    Nonempty (Certificate L d v)

omit [Nonempty P] in
theorem initial_value {s : W P V} {v u : V}
    (left : Initial v s) (right : Initial u s) : v = u := by
  rcases left.2 with left | left <;> rcases right.2 with right | right
  · have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (left.symm.trans right))
    simp at hs
    exact hs
  · cases left.symm.trans right
  · cases left.symm.trans right
  · have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (left.symm.trans right))
    simp at hs
    exact hs

omit [Nonempty P] in
theorem attest_not_initial {s : W P V} {v u : V}
    (ack : Attest v s) (init : Initial u s) : False := by
  rcases init.2 with prop | vote
  · cases ack.1.symm.trans prop
  · cases ack.1.symm.trans vote

omit [Nonempty P] in
theorem sequential_initial_attest {K : H P V} {p : P} {s t : W P V} {u v : V}
    (seq : isSequential p K.val) (smem : s ∈ K.val) (tmem : t ∈ K.val)
    (sp : s.place = p) (tp : t.place = p)
    (initial : Initial u s) (attest : Attest v t) : u = v := by
  rcases seq s t smem tmem sp tp with before | after | same
  · exact initial_value initial (attest.2 s before)
  · change t ∈ s.time at after
    rw [initial.1] at after
    exact (mem_emptyHist t after).elim
  · exact (attest_not_initial attest (same ▸ initial)).elim

omit [Nonempty P] in
theorem sequential_attests {K : H P V} {p : P} {s t : W P V} {u v : V}
    (seq : isSequential p K.val) (smem : s ∈ K.val) (tmem : t ∈ K.val)
    (sp : s.place = p) (tp : t.place = p)
    (left : Attest u s) (right : Attest v t) : u = v := by
  rcases seq s t smem tmem sp tp with before | after | same
  · exact (attest_not_initial left (right.2 s before)).elim
  · exact (attest_not_initial right (left.2 t after)).elim
  · subst t
    have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (left.1.symm.trans right.1))
    simp at hs
    exact hs

/-- The original constant-total environment supplies a sequential author in
any two quorum sets. No live-mark or fairness premise is used. -/
theorem sequential_hit (L : Semifilter P) (B : V → Nat) {K : H P V} (a : V)
    (valid : Environment B (T L) κTop 0 (PaddedEcho.run (T L) κTop ∅ K))
    {U Q : Set P} (uQ : U ∈ L.quorums) (qQ : Q ∈ L.quorums) :
    ∃ p, p ∈ U ∧ p ∈ Q ∧ isSequential p K.val := by
  let M := PaddedEcho.run (T L) κTop ∅ K
  let observer : P := Classical.ofNonempty
  obtain ⟨p,member,seq⟩ :=
    (sat_diamond_pair_iff M (finalWorld M observer) a a Formula.seq).mp
      (valid.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _)
        (correlated_of_top (PaddedEcho.run_corr ..) _ _ _)) U uQ Q qQ
  exact ⟨p,member.1,member.2,seq⟩

/-- A shaped seed family satisfies the original early/early agreement test. -/
theorem seed_agreement (L : Semifilter P) (B : V → Nat) (F : H P V)
    (shape : Shaped L F) : SeedReady.SeedAgreement F (T L) κTop B := by
  intro d hd e he a b v u dl el valid
  obtain ⟨left⟩ := shape d hd a v dl
  obtain ⟨right⟩ := shape e he b u el
  obtain ⟨p,pl,pr,seq⟩ := sequential_hit L B a valid left.quorum_ok right.quorum_ok
  exact sequential_attests seq
    (mem_unionHist.mpr (Or.inl (mem_coneHist.mpr (Or.inr (left.ack_mem p pl)))))
    (mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inr (right.ack_mem p pr)))))
    (left.ack_place p pl) (right.ack_place p pr) (left.ack_ok p pl) (right.ack_ok p pr)

omit [Nonempty P] in
/-- Each candidate seed delivery has an observed proposal with its payload. -/
theorem seed_input (L : Semifilter P) (F : H P V) (shape : Shaped L F) :
    SeedReady.SeedInput F := by
  intro d hd a v label
  obtain ⟨cert⟩ := shape d hd a v label
  obtain ⟨p,hp⟩ := Semifilter.quorum_nonempty cert.quorum_ok
  obtain ⟨s,hs,sl⟩ := cert.proposed p hp
  let D : H P V := ⟨d.time,F.time_hered hd⟩
  exact ⟨s,D.time_subset (cert.ack_mem p hp) s hs,sl⟩

/-- In an admitted candidate graft, a sequential author from a live quorum
reveals its exact seed attestation before its deep seal. -/
theorem visible_attestation
    (L : Semifilter P) (B : V → Nat) (F J : H P V) (Live : Set P)
    (seals : DeepSeals F.val.toList J Live)
    {d : W P V} (hd : d ∈ F.val) {a v : V} (cert : Certificate L d v)
    (valid : Environment B (T L) κTop 0
      (PaddedEcho.run (T L) κTop ∅ (unionHist J (coneHist F d hd))))
    {R : Set P} (rQ : R ∈ L.quorums) (rLive : R ⊆ Live) :
    ∃ p ∈ cert.quorum, cert.ack p ∈ J.val := by
  obtain ⟨p,pr,pq,seq⟩ := sequential_hit L B a valid rQ cert.quorum_ok
  refine ⟨p,pq,seed_visible_of_sealed seals ?_ (rLive pr) seq ?_ (cert.ack_place p pq)⟩
  · intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact hd
    · exact F.time_subset hd w before
  · exact mem_coneHist.mpr (Or.inr (cert.ack_mem p pq))

/-- Double triple intersections make every required hidden seed cascade safe.
The competing graft may expose formerly live authors; the proof does not
assume that their sequentiality survives that graft. -/
theorem cascade_safe
    (L : Semifilter P) (triple : DoubleTriple L) (B : V → Nat)
    (F J : H P V) (shape : Shaped L F) (Live : Set P)
    (seals : DeepSeals F.val.toList J Live)
    {d : W P V} (hd : d ∈ F.val) {a b v : V}
    (label : d.event = .some ⟨.deliverSlow,[a,v]⟩)
    (sequential : ∀ p ∈ Live, isSequential p (unionHist J (coneHist F d hd)).val)
    {R : Set P} (rQ : R ∈ L.quorums) (rLive : R ⊆ Live) :
    Safe F J (T L) κTop B b v := by
  intro e he c u el
  dsimp only
  intro admitted _
  obtain ⟨left⟩ := shape d hd a v label
  obtain ⟨right⟩ := shape e he c u el
  obtain ⟨r,rr,ackVisible⟩ := visible_attestation L B F J Live seals he
    (a := b) right admitted rQ rLive
  obtain ⟨p,pl,pr,live,different⟩ :=
    triple left.quorum left.quorum_ok right.quorum right.quorum_ok R rQ e.place
  obtain ⟨initial,init,author,seen⟩ := right.initial p pr different
  have initialJ : initial ∈ J.val := J.time_subset ackVisible initial (seen r rr)
  exact (sequential_initial_attest (sequential p (rLive live))
    (mem_unionHist.mpr (Or.inl initialJ))
    (mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inr (left.ack_mem p pl)))))
    author (left.ack_place p pl) init (left.ack_ok p pl)).symm

/-- A uniquely proposed payload is safe once a live quorum is sealed. -/
theorem happy_safe
    (L : Semifilter P) (B : V → Nat) (F J : H P V) (shape : Shaped L F)
    (Live : Set P) (seals : DeepSeals F.val.toList J Live)
    {b v : V} {R : Set P} (rQ : R ∈ L.quorums) (rLive : R ⊆ Live)
    (unique : ∀ s ∈ J.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v) :
    Safe F J (T L) κTop B b v := by
  intro e he c u el
  dsimp only
  intro admitted _
  obtain ⟨cert⟩ := shape e he c u el
  obtain ⟨r,rr,ackVisible⟩ := visible_attestation L B F J Live seals he
    (a := b) cert admitted rQ rLive
  obtain ⟨s,hs,label⟩ := cert.proposed r rr
  exact (unique s (J.time_subset ackVisible s hs) u label).symm

variable [DecidableEq P] [DecidableEq (W P V)]

/-- The explicit seed geometry discharges the existing compiler's finite
Happy and Cascade checks without enumerating their cut tables. -/
theorem checks
    (L : Semifilter P) (triple : DoubleTriple L) (B : V → Nat)
    (F : H P V) (shape : Shaped L F)
    (participants : List P) (values learners : List V) :
    Checks F participants values learners (T L) κTop B := by
  constructor
  · intro E _ rs _ r _ d hd a v label b _ J C _ sequential _ _ quorum
    obtain ⟨R,rQ,rLive⟩ := quorum
    exact cascade_safe L triple B F J shape (fun p => p ∈ rs)
      (sealed_has_deep_seals F.val.toList E r rs) hd label sequential rQ rLive
  · intro E _ rs _ r _ b _ v _ J _ _ quorum unique _
    obtain ⟨R,rQ,rLive⟩ := quorum
    exact happy_safe L B F J shape (fun p => p ∈ rs)
      (sealed_has_deep_seals F.val.toList E r rs) rQ rLive unique

/-- info: 'ModalDistribution.LowerBound.DoubleTripleSeedSafety.checks' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks
/-- info: 'ModalDistribution.LowerBound.DoubleTripleSeedSafety.seed_agreement' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seed_agreement

end ModalDistribution.LowerBound.DoubleTripleSeedSafety
