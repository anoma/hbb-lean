import ModalDistribution.LowerBound.Uncomputability.PayloadHistoryLower
import ModalDistribution.LowerBound.Uncomputability.PayloadValueEvidence

/-! # Three proposal payloads force depth four in the invariant class

The fixed learner set and quorum system are unchanged. Three free proposals
at participant three supply evidence outside the two measured delivery cones.
-/

namespace ModalDistribution.LowerBound.PayloadHistoryClock.Values

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open TopologyDepth.Synthesis
open InvariantHistoryOptimality (participants values allP allV)
open scoped Formula PreHistory

theorem full_lower_four (n : Nat)
    (real : Realizable (standard Three) (Within (T := T) n)) : 4 ≤ n :=
  Lower.lower_four Three (fun sub => three_mono sub) triplePad triplePad_place
    (fun Proto H L exec => triplePad_extend Proto Three H L exec) triplePad_evidence n real

theorem full_upper_four : Realizable (standard Three) (Within (T := T) 4) := by
  obtain ⟨Proto,correct,hide,env,network,good⟩ :=
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.goodCaseProtocol T (κ Three) 0
      deliveryInvariant (stable Three) tickInvariant participants allP values allV (seed Three)
  refine ⟨Proto,correct,hide,funext (fun M => propext (env M)),network,?_⟩
  intro target
  obtain ⟨p,hp,ne⟩ := target.other
  obtain ⟨M,exec,env,fair,_,_,marks,happy,unique,d,mem,delivery,place,only,honest,after,depth⟩ :=
    good target.learner target.value target.quorum target.quorum_ok p target.deliverer
      hp target.member ne
  exact ⟨M,exec,env,fair,marks,happy,unique,d,mem,delivery,place,only,honest,after,
    Nat.le_of_eq depth⟩

theorem full_optimum_four : first (standard Three) T 4 = some 4 := by
  obtain ⟨n,eq,bound,real,_⟩ := first_spec T (κ Three) (standard Three)
    (fun _ he => he.2) 4 full_upper_four
  have same : n = 4 := Nat.le_antisymm bound (full_lower_four n real)
  rwa [same] at eq

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.full_lower_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_lower_four

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.full_optimum_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_optimum_four

end ModalDistribution.LowerBound.PayloadHistoryClock.Values
