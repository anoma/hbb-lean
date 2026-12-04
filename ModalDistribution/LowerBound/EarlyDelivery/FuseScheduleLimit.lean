import ModalDistribution.LowerBound.EarlyDelivery.EarlyDeliveryProtocol

/-!
# The parallel-round cone is not covered at the fuse schedule's last stage

Each positive layer contains a world at every fuse. Any ordering of the fuses
therefore supplies the successive witnesses excluded by the recursive schedule.
-/

namespace ModalDistribution.LowerBound.FuseScheduleLimit

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type}

def roundCone (π : Params (signature V) P) (B : Nat) (p : P) (hp : p ∈ π.Q) :
    History P (signature V).EventType :=
  coneHist ⟨time π B (B+4),hered π B (B+4)⟩ (event π B (B+2) p)
    (event_mem π B (by omega) ((mem_actors_pos π (by omega)).mpr hp))

/-- The measured early-delivery event remains outside `Y (D + 1)` for every
ordering of the `D` fuses starting at its deliverer. -/
theorem schedule_noncoverage (π : Params (signature V) P) (B : Nat)
    (hD : π.D = B+1) (q : Nat → P)
    (hq : ∀ n, 1 ≤ n → n ≤ π.D → q n ∈ π.Q) :
    event π B (B+2) (q 1) ∉
      Y q (roundCone π B (q 1) (hq 1 (by omega) π.D_pos)) (π.D+1) := by
  let X := roundCone π B (q 1) (hq 1 (by omega) π.D_pos)
  have chain : ∀ n, 1 ≤ n → n ≤ π.D →
      event π B n (q n) ∉ Y q X n := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro hn hnd hy
      cases n with
      | zero => exact hy
      | succ n =>
        apply hy.2
        exact ⟨event π B (n+1) (q (n+1)),Or.inl
          (event_mem π B (by omega) ((mem_actors_pos π (by omega)).mpr
            (hq (n+1) (by omega) (by omega)))),rfl,ih (by omega) (by omega)⟩
  intro hy
  have hidx : π.D+1 = (π.D-1)+2 := by have := π.D_pos; omega
  rw [hidx] at hy
  apply hy.2
  refine ⟨event π B π.D (q π.D),Or.inl
    (event_mem π B (by omega) ((mem_actors_pos π π.D_pos).mpr
      (hq π.D π.D_pos (Nat.le_refl _)))),?_,?_⟩
  · change q π.D = q (π.D-1+1)
    congr 1
    have := π.D_pos
    omega
  · have hp : π.D-1+1 = π.D := by have := π.D_pos; omega
    simpa only [hp] using chain π.D π.D_pos (Nat.le_refl _)

/-- The noncoverage concerns an honest main-quorum cone, after a proposal, at
exactly the claimed `B + 3` depth. It is an actual early-protocol delivery. -/
theorem early_delivery_stops_schedule [Nonempty P]
    (π : Params (signature V) P) (B : Nat) (hD : π.D = B+1)
    (q : Nat → P) (hq : ∀ n, 1 ≤ n → n ≤ π.D → q n ∈ π.Q)
    (hne : q 1 ≠ π.f 1) :
    let d := event π B (B+2) (q 1)
    (⟪d⟫ ⊨[model π B] (HBB4.Early.deliverySymbols B).deliver (π.g 0) (π.g 0)) ∧
      UsesOnly π.Q d ∧ HonestCone d ∧ AfterProposal (HBB4.Early.deliverySymbols B) d ∧
      worldDepth d = B+3 ∧
      d ∉ Y q (roundCone π B (q 1) (hq 1 (by omega) π.D_pos)) (π.D+1) := by
  have hp := hq 1 (by omega) π.D_pos
  obtain ⟨hu,hh,ha⟩ := HBB4.Early.vote_cone_properties π B hp hne
  exact ⟨HBB4.Early.vote_actual π B hp,hu,hh,ha,
    height_time π B (B+2),schedule_noncoverage π B hD q hq⟩

/-- info: 'ModalDistribution.LowerBound.FuseScheduleLimit.schedule_noncoverage' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schedule_noncoverage

end ModalDistribution.LowerBound.FuseScheduleLimit
