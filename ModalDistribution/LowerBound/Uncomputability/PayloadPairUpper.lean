import ModalDistribution.LowerBound.Uncomputability.PayloadValueLower
import ModalDistribution.LowerBound.Uncomputability.EchoRepeatProtocol
import ModalDistribution.LowerBound.Uncomputability.EchoInputTargets
import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryUpper

/-! # Every two-payload restriction admits depth three

The comparison changes only the allowed proposal payloads and the target
payloads. All six learner names, every quorum, the correlation program and the
budget remain fixed. The original protocol interface is retained, including
unrestricted `propose_free`; an out-of-domain proposal makes the binary
environment predicate false. Both constructed completions add no proposals.
-/

namespace ModalDistribution.LowerBound.PayloadHistoryClock.Values

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open InvariantHistoryOptimality (participants values allP allV principal allowed_preserve)
open TopologyDepth.Synthesis
open scoped Formula PreHistory

def pairEnvironment (a b : V) (M : Mdl) : Prop :=
  standard Three M ∧ Inputs (Pair a b) M.history.val

abbrev PairTarget (a b : V) := { target : Target T // target.value ∈ Pair a b }

def PairWithin (a b : V) (n : Nat) (target : PairTarget a b) (M : Mdl) : Prop :=
  Within n target.val M

theorem pair_complete (a b : V) (M : Mdl)
    (hr : PaddedEcho.Rules M.learner 0 M.history) (he : pairEnvironment a b M)
    (Live : Set P) (Vis : Set W)
    (seq : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (visible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M', PaddedEcho.Rules M'.learner 0 M'.history ∧ PaddedEcho.FairRepeat (2 : P) M' ∧
      pairEnvironment a b M' ∧ M'.learner = M.learner ∧ corrOf σ M' = corrOf σ M ∧
      (∀ p h, IsLive σ M' p h ↔ p ∈ Live) ∧ M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  obtain ⟨M',rules,fair,top,corr,marks,sub,same,new⟩ :=
    PaddedEcho.Completion.complete_repeat T (κ Three) 0 2 participants allP values allV
      M hr he.1.2.1 he.1.2.2 Live Vis seq down visible
  have env : standard Three M' := environment_of_allowed Three
    (top.trans he.1.2.1) (corr.trans he.1.2.2)
    (allowed_preserve (allowed_of_env he.1.2.1 he.1.2.2 he.1.1.1.correlationSeq)
      (fun p hp => (same p).mpr hp))
  have inputs : Inputs (Pair a b) M'.history.val :=
    inputs_of_no_new he.2 (fun w hw hn => (new w hw hn).2.1)
  exact ⟨M',rules,fair,⟨env,inputs⟩,top,corr,marks,sub,new⟩

def pairProtocol (a b : V) : Protocol Sig P σ where
  executions := fun M => PaddedEcho.Rules M.learner 0 M.history
  env := pairEnvironment a b
  fair := PaddedEcho.FairRepeat (2 : P)
  fair_sequential := fun _ hf p hp => PaddedEcho.fair_sequential hf.1 p hp
  fair_observes := fun _ hf p hp w hw E hE hl => PaddedEcho.fair_observes hf.1 p hp w hw E hE hl
  local_closure := by
    intro M all w hw E hE
    obtain ⟨N,hr,ht,_,hw'⟩ := all w hw E hE
    exact ht ▸ hr w hw' E hE
  propose_free := by
    intro M N hr ht _ w v label added u hu E hE
    rcases (added u).mp hu with hu | rfl
    · exact ht.symm ▸ hr u hu E hE
    · exact Or.inl ⟨v,label⟩
  fair_completion := by
    intro M hr env Live seq
    obtain ⟨N,rules,fair,env',top,corr,marks,sub,new⟩ := pair_complete a b M hr env
      Live Set.univ seq (by intros; trivial) (by intros; trivial)
    exact ⟨N,rules,fair,env',top,corr,marks,sub,
      fun w hw hn => ⟨(new w hw hn).1,(new w hw hn).2.1⟩⟩

theorem pair_hiding (a b : V) : (pairProtocol a b).HidingCompletion := by
  intro M hr env Live Vis seq down visible
  obtain ⟨N,rules,fair,env',top,corr,marks,sub,new⟩ :=
    pair_complete a b M hr env Live Vis seq down visible
  exact ⟨N,rules,fair,env',top,corr,marks,sub,
    fun w hw hn => ⟨(new w hw hn).1,(new w hw hn).2.2⟩⟩

theorem pair_correct (left right : V) : (pairProtocol left right).Correct := by
  apply PaddedEcho.correct_of_no_cross_delivery (pairProtocol left right) 0 T
    (fun a p => p ∈ base a) principal (fun _ hr => hr)
    (fun _ he => ⟨he.1.2.1,he.1.1.1.correlationSeq⟩) (fun _ hf => hf.1)
  intro M hr env fair a b v ne corrAll liveQ del
  have hab := (corr env.1.2.2 (finalWorld M (0 : P)) a b).mp (corrAll 0)
  rcases hab with same | ⟨ha,hb,hk⟩
  · exact ne same
  have noTrigger := k_no_trigger (no_three_on_pair env.2) hk
  rcases InvariantHistoryOptimality.two_in_one_base ha hb ne with source | target
  · obtain ⟨d,hd,hD⟩ := del
    obtain ⟨Q,hQ,cert⟩ := (PaddedEcho.delivery_rule hr hd (ofEvent_iff.mp hD).1).1
    have topQ : Q ∈ (T a).quorums := by rw [← env.1.2.1]; exact hQ
    have mem : (2 : P) ∈ Q := (principal a Q).mp topQ 2 source
    obtain ⟨e,he,hep,hE⟩ := cert 2 mem
    apply noTrigger
    refine ⟨d,hd,?_,e,he,hep,?_⟩
    · rw [(ofEvent_iff.mp hD).1]
      intro impossible
      cases impossible
    · rw [hE]
      intro impossible
      cases impossible
  · have liveTwo : IsLive σ M (2 : P) M.history.val := by
      obtain ⟨Q,hQ,live⟩ := liveQ
      have topQ : Q ∈ (T b).quorums := by rw [← env.1.2.1]; exact hQ
      exact live 2 ((principal b Q).mp topQ 2 target)
    have observed := PaddedEcho.live_observation_of_certificate hr env.1.1.1.correlationSeq fair.1
      corrAll liveQ del
    obtain ⟨u,echo⟩ := PaddedEcho.live_echoes_some fair.1 observed 2 liveTwo
    obtain ⟨d,hd,_,hD,e,he,hep,hE⟩ := fair.2 liveTwo u echo
    apply noTrigger
    refine ⟨d,hd,?_,e,he,hep,?_⟩
    · rw [hD]
      intro impossible
      cases impossible
    · rw [hE]
      intro impossible
      cases impossible

theorem pair_upper_three (a b : V) :
    Realizable (pairEnvironment a b) (PairWithin a b 3) := by
  refine ⟨pairProtocol a b,pair_correct a b,pair_hiding a b,rfl,fun _ hf => hf.1.1,?_⟩
  intro target
  apply TopologyDepth.EchoThree.attains_with_input T (κ Three) (pairProtocol a b) target.val
    _ _ participants allP
  · intro M ht _ hr
    change PaddedEcho.Rules M.learner 0 M.history
    rw [ht]
    exact hr
  · intro M ht hk seq only
    refine ⟨environment_of_allowed Three ht hk ⟨seq 0,seq 1,seq 2⟩,?_⟩
    intro w hw v hE
    exact (only w hw v hE) ▸ target.property

theorem no_full_three : ¬ Realizable (standard Three) (Within (T := T) 3) := by
  intro real
  have lower := full_lower_four 3 real
  omega

/-- The same six learners and correlation program admit every binary input
restriction at depth three, while the unrestricted input instance has optimum
four. This is a delivery-invariant program example, not an exposure table. -/
theorem binary_restrictions_do_not_determine_optimum :
    (∀ a b : V, Realizable (pairEnvironment a b) (PairWithin a b 3)) ∧
      ¬ Realizable (standard Three) (Within (T := T) 3) ∧
      first (standard Three) T 4 = some 4 :=
  ⟨pair_upper_three,no_full_three,full_optimum_four⟩

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.binary_restrictions_do_not_determine_optimum'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_restrictions_do_not_determine_optimum

end ModalDistribution.LowerBound.PayloadHistoryClock.Values
