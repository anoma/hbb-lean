import ModalDistribution.LowerBound.SeedReadyFastPoolTerminal
import ModalDistribution.LowerBound.GuardedLearnerFastValuePool

/-! # Finite argument support for completed seed-ready executions

A null seal deeper than the finite seed family excludes every new seed tuple
at a live sequential author. All other non-null actions use either a listed
learner or a payload traced to a proper proposal. Completion therefore keeps
an unused guard representative unused when scheduling omits that value.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open ExposureSeedExtension ExposureSeedSafety
open SeedReady.Fast SeedReady.Fast.Completion
open GuardedLearnerFast.ValuePool (ArgumentsIn arguments arguments_cover)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

omit [Nonempty P] in
/-- Every finite-family seed tuple in a completed run was present before the
live authors' deep seals. No decidability or finiteness of V is used. -/
theorem seed_old_or_start
    (F Old Start N : History P (signature V).EventType) (Live : Set P)
    (seals : DeepSeals F.val.toList Start Live)
    (startSub : Start.val ⊆ N.val)
    (newOnly : ∀ w ∈ N.val, w ∉ Old.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p N.val)
    {w : World P (signature V).EventType} (member : w ∈ N.val) (seed : w ∈ F.val) :
    w ∈ Old.val ∨ w ∈ Start.val := by
  classical
  by_cases old : w ∈ Old.val
  · exact Or.inl old
  apply Or.inr
  have live := newOnly w member old
  obtain ⟨s,ss,sp,deep⟩ := seals w.place live
  rcases sequential w.place live w s member (startSub s ss) rfl sp with before | after | same
  · exact Start.time_subset ss w before
  · have lower := worldDepth_lt_of_accessible after
    have upper := deep w (mem_toList.mpr seed)
    omega
  · exact same ▸ ss

/-- All actual event arguments stay in a finite pool. The seed family may
mention additional values; deep sealing keeps those extra seed tuples out
of the completion. -/
theorem arguments_of_completed
    (F Old Start : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (learners values : List V) (anchor : V) (tag : Nat)
    (fresh : Fresh F tag) (_clean : Clean F)
    (total : ∀ p h a b, κ p h a b)
    (names : ∀ a ∈ learners, a ∈ values)
    (oldArgs : ArgumentsIn Old values) (startArgs : ArgumentsIn Start values)
    (Live : Set P) (seals : DeepSeals F.val.toList Start Live)
    {N : Model (signature V) P}
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor tag N.history)
    (valid : Environment B T κ 0 N)
    (startSub : Start.val ⊆ N.history.val)
    (newOnly : ∀ w ∈ N.history.val, w ∉ Old.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p N.history.val)
    (proposals : ∀ w ∈ N.history.val, ∀ v : V,
      w.event = .some ⟨.propose,[v]⟩ → w ∈ Old.val ∨ w ∈ Start.val) :
    ArgumentsIn N.history values := by
  have propMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (label : w.event = .some ⟨.propose,[v]⟩) :
      v ∈ values := by
    rcases proposals w member v label with old | start
    · exact oldArgs w old _ label v (by simp)
    · exact startArgs w start _ label v (by simp)
  have echoMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (label : w.event = .some (echoAtom tag v)) : v ∈ values := by
    obtain ⟨s,hs,sl⟩ := (echo_rule fresh rules member label).1
    exact propMember (N.history.time_subset member s hs) sl
  have readyMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (label : w.event = .some (readyAtom tag v)) : v ∈ values := by
    obtain ⟨a,_,Q,hQ,cert⟩ := ready_rule fresh rules member label
    obtain ⟨q,hq⟩ := Semifilter.quorum_nonempty hQ
    obtain ⟨e,he,_,el⟩ := cert q hq
    exact echoMember (N.history.time_subset member e he) el
  have fastMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (guard : CanFast w.time v) : v ∈ values := by
    obtain ⟨Q,hQ⟩ := (T anchor).nonempty
    let observer : P := Classical.ofNonempty
    have edge : Correlated N (symbols 0).correlationSymb (finalWorld N observer) anchor anchor := by
      change corrOf (symbols 0).toBase N observer N.history.val anchor anchor
      rw [valid.2.2]
      exact total ..
    have qN : Q ∈ (N.learner anchor).quorums := by rw [valid.2.1]; exact hQ
    obtain ⟨q,_,seq⟩ := (sat_diamond_pair_iff N (finalWorld N observer) anchor anchor Formula.seq).mp
      (valid.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) edge) Q qN Q qN
    have seqPast : isSequential q w.time := isSequential_of_events_in
      (fun t ht _ => N.history.time_subset member t ht) seq
    obtain ⟨e,he,_,el⟩ := guard q seqPast
    exact echoMember (N.history.time_subset member e he) el
  intro w hw E label z hz
  cases rules w hw E label with
  | seed seed =>
    rcases seed_old_or_start F Old Start N.history Live seals startSub newOnly sequential hw seed with old | start
    · exact oldArgs w old E label z hz
    · exact startArgs w start E label z hz
  | proposal v prop =>
    have same := MaybeEvent.some.inj (prop.symm.trans label)
    have member : z = v := by simpa [← same] using hz
    exact member ▸ propMember hw prop
  | echo v lab proposed _ _ _ =>
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = v := by simpa [← same,echoAtom] using hz
    exact member ▸ echoMember hw lab
  | ready v lab _ _ =>
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = v := by simpa [← same,readyAtom] using hz
    exact member ▸ readyMember hw lab
  | slow a v lab _ good cert =>
    obtain ⟨Q,hQ,acks⟩ := cert
    obtain ⟨q,hq⟩ := Semifilter.quorum_nonempty hQ
    obtain ⟨e,he,_,el⟩ := acks q hq
    have value := readyMember (N.history.time_subset hw e he) el
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = a ∨ z = v := by simpa [← same] using hz
    exact member.elim (fun eq => eq ▸ names a good) (fun eq => eq ▸ value)
  | fast a v lab good guard =>
    have value := fastMember hw guard
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = a ∨ z = v := by simpa [← same] using hz
    exact member.elim (fun eq => eq ▸ names a good) (fun eq => eq ▸ value)
  | startup lab _ =>
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    simp [← same,startupAtom] at hz

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.Completion.arguments_of_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arguments_of_completed

end ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.Completion
