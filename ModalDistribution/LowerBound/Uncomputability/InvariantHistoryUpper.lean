import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryOptimality
import ModalDistribution.LowerBound.Uncomputability.EchoRepeatProtocol
import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityThree

/-! # Depth three without evidence, depth four uniformly

The depth-three protocol uses principal-quorum echo certificates and one
repeated echo at participant two. When the computation has no successful
bounded test, a final cross-correlation excludes every such repeated echo.
Consequently a source delivery and a live target quorum cannot require a
cross-learner cascade in that case.
-/

namespace ModalDistribution.LowerBound.InvariantHistoryOptimality

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open TopologyDepth.Synthesis
open scoped Formula PreHistory

theorem echoStable (R : Nat → Prop) : PaddedEcho.EnvironmentStable T (κ R) 0 := by
  intro M ht hk he H _ same Live
  exact env_of_allowed rfl (PaddedEcho.run_corr ..)
    (allowed_preserve (allowed_of_env ht hk he) (fun p hp => (same p).mpr hp))

def echoProtocol (R : Nat → Prop) : Protocol Sig P σ :=
  PaddedEcho.protocol_repeat T (κ R) 0 2 (echoStable R) participants allP values allV

theorem echo_environment_eq (R : Nat → Prop) : (echoProtocol R).env = standard R := by
  funext M
  apply propext
  constructor
  · rintro ⟨ht,hk,he⟩
    exact environment_of_allowed R ht hk (allowed_of_env ht hk he)
  · exact fun he => ⟨he.2.1,he.2.2,he.1.1.correlationSeq⟩

theorem echo_hiding (R : Nat → Prop) : (echoProtocol R).HidingCompletion :=
  PaddedEcho.protocol_repeat_hiding T (κ R) 0 2 (echoStable R) participants allP values allV

theorem two_in_one_base {a b : V} (ha : Core a) (hb : Core b) (ne : a ≠ b) :
    (2 : P) ∈ base a ∨ (2 : P) ∈ base b := by
  have table : ∀ a b : V, Core a → Core b → a ≠ b →
      (2 : P) ∈ base a ∨ (2 : P) ∈ base b := by
    unfold Core
    decide
  exact table a b ha hb ne

theorem echo_correct (R : Nat → Prop) (none : ∀ n, ¬ R n) : (echoProtocol R).Correct := by
  apply PaddedEcho.correct_of_no_cross_delivery (echoProtocol R) 0 T
    (fun a p => p ∈ base a) principal
    (fun _ hr => hr) (fun _ he => ⟨he.1,he.2.2⟩) (fun _ hf => hf.1)
  intro M hr env fair a b v ne corrAll liveQ del
  have hab := (corr env.2.1 (finalWorld M (0 : P)) a b).mp (corrAll 0)
  rcases hab with same | ⟨ha,hb,hk⟩
  · exact ne same
  have noTrigger := k_no_trigger_of_none none hk
  rcases two_in_one_base ha hb ne with source | target
  · obtain ⟨d,hd,hD⟩ := del
    obtain ⟨Q,hQ,cert⟩ := (PaddedEcho.delivery_rule hr hd (ofEvent_iff.mp hD).1).1
    have mem : (2 : P) ∈ Q := (principal a Q).mp (env.1 ▸ hQ) 2 source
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
      exact live 2 ((principal b Q).mp (env.1 ▸ hQ) 2 target)
    have observed := PaddedEcho.live_observation_of_certificate hr env.2.2 fair.1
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

theorem upper_three (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    Realizable (standard R) (Within (T := T) 3) := by
  refine ⟨echoProtocol R,echo_correct R none,echo_hiding R,echo_environment_eq R,
    fun _ hf => hf.1.1,?_⟩
  apply TopologyDepth.EchoThree.attains T (κ R) (echoProtocol R) _ _ participants allP
  · intro M ht _ hr
    change PaddedEcho.Rules M.learner 0 M.history
    rw [ht]
    exact hr
  · intro M ht hk seq
    exact ⟨ht,hk,env_of_allowed ht hk ⟨seq 0,seq 1,seq 2⟩⟩

theorem upper_four (R : Nat → Prop) : Realizable (standard R) (Within (T := T) 4) := by
  obtain ⟨proto,correct,hide,env,network,good⟩ :=
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.goodCaseProtocol T (κ R) 0
      (invariant R) (stable R) (tickInvariant R) participants allP values allV (seed R)
  refine ⟨proto,correct,hide,funext (fun M => propext (env M)),network,?_⟩
  intro target
  obtain ⟨p,hp,ne⟩ := target.other
  obtain ⟨M,exec,env,fair,_,_,marks,happy,unique,d,mem,delivery,place,only,honest,after,depth⟩ :=
    good target.learner target.value target.quorum target.quorum_ok p target.deliverer
      hp target.member ne
  exact ⟨M,exec,env,fair,marks,happy,unique,d,mem,delivery,place,only,honest,after,
    Nat.le_of_eq depth⟩

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.upper_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_three

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.upper_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_four

end ModalDistribution.LowerBound.InvariantHistoryOptimality
