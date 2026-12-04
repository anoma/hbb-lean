import ModalDistribution.LowerBound.GuardedLearnerFastState
import ModalDistribution.LowerBound.SeedClassFastTerminal

/-! # Empty-live fairness for guarded recovery

When no participant is live, the original live theory and both protected
liveness obligations hold without extending the history.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem fair_empty (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (learners : List V) (H : History P (signature V).EventType) :
    SeedClass.Fast.Completion.Fair learners (PaddedEcho.run T κ ∅ H) := by
  let M := PaddedEcho.run T κ (∅ : Set P) H
  have absent (w : World P (signature V).EventType) : ¬ ⟪w⟫ ⊨[M] (symbols 0).toBase.live := by
    intro live
    exact (PaddedEcho.run_live T κ ∅ H w).mp live
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro ax member w _
    rcases member with rfl | rfl | ⟨ls,φ,_,rfl⟩ | ⟨ls,φ,_,rfl⟩
    · exact Sat.and_intro M w (fun live => (absent w live).elim)
        (fun live => (absent (finalWorld M w.place) live).elim)
    · exact fun live => (absent w live).elim
    · exact fun _ live => (absent w live).elim
    · exact fun _ live => (absent w live).elim
  · intro _ _ _ _ p live
    exact (absent (finalWorld M p) live).elim
  · intro _ _ _ _ _ _ _ p live
    exact (absent (finalWorld M p) live).elim
  · intro _ _ _ _ _ _ p live
    exact (absent (finalWorld M p) live).elim
  · intro p live
    exact (absent (finalWorld M p) live).elim
  · intro allLive
    obtain ⟨p⟩ : Nonempty P := inferInstance
    exact (absent (finalWorld M p) (allLive p)).elim

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.Completion.fair_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_empty

end ModalDistribution.LowerBound.GuardedLearnerFast.Completion
