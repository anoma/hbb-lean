import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityComputable
import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityReduction
import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityThree

/-! # The reduction on explicit finite binary Turing programs

An input is a finite transition list and a finite input word. Missing
transitions, or a transition with no next state, halt. Tape cells outside the
stored finite left/right lists read as zero. The reduction evaluates only a
bounded number of transitions per finite-history query.

The equivalences below are kernel checked. The conclusion that no algorithm
decides the right-hand side for all finite programs uses the classical halting
undecidability theorem, cited separately in the accompanying document.
-/

namespace ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines

open Finite Computable TopologyDepth.Synthesis

inductive Direction where
  | left | right | stay
  deriving DecidableEq, Repr

structure Instruction where
  state : Nat
  read : Bool
  write : Bool
  direction : Direction
  next : Option Nat
  deriving DecidableEq, Repr

abbrev Program := List Instruction

structure Tape where
  left : List Bool
  head : Bool
  right : List Bool
  deriving DecidableEq, Repr

structure Configuration where
  state : Nat
  tape : Tape
  deriving DecidableEq, Repr

def Tape.move (t : Tape) : Direction → Tape
  | .stay => t
  | .left => match t.left with
    | [] => ⟨[],false,t.head :: t.right⟩
    | a :: rest => ⟨rest,a,t.head :: t.right⟩
  | .right => match t.right with
    | [] => ⟨t.head :: t.left,false,[]⟩
    | a :: rest => ⟨t.head :: t.left,a,rest⟩

def initial (input : List Bool) : Configuration :=
  ⟨0,match input with | [] => ⟨[],false,[]⟩ | a :: rest => ⟨[],a,rest⟩⟩

def step (program : Program) (c : Configuration) : Option Configuration :=
  match program.find? (fun i => i.state == c.state && i.read == c.tape.head) with
  | none => none
  | some instruction =>
    instruction.next.map fun state =>
      ⟨state,({c.tape with head := instruction.write}).move instruction.direction⟩

def test (program : Program) (input : List Bool) : Nat → Bool :=
  haltedBy (step program) (initial input)

def Halts (program : Program) (input : List Bool) : Prop :=
  ∃ n, test program input n = true

/-- This is the concrete program computing the history-dependent correlation.
No unbounded execution or halting oracle occurs in this definition. -/
def rule (program : Program) (input : List Bool)
    (p : P) (h : PreHistory P Sig.EventType) (a b : Fin 2) : Bool :=
  correlationb (test program input) p h a b

theorem rule_correct (program : Program) (input : List Bool)
    (p : P) (h : PreHistory P Sig.EventType) (a b : Fin 2) :
    rule program input p h a b = true ↔
      κ (fun n => test program input n = true) p h a b :=
  correlationb_eq_true (test program input) p h a b

theorem optimum_five_iff_halts (program : Program) (input : List Bool) :
    first (standard (fun n => test program input n = true)) T 5 = some 5 ↔
      Halts program input :=
  optimum_five_iff _

theorem speedup_iff_not_halts (program : Program) (input : List Bool) :
    (∃ n, first (standard (fun k => test program input k = true)) T 5 = some n ∧ n < 5) ↔
      ¬ Halts program input := by
  rw [optimum_below_five_iff]
  constructor
  · intro none hit
    obtain ⟨n,hn⟩ := hit
    exact none n hn
  · intro no n hit
    exact no ⟨n,hit⟩

theorem optimum_three_iff_not_halts (program : Program) (input : List Bool) :
    first (standard (fun n => test program input n = true)) T 5 = some 3 ↔
      ¬ Halts program input := by
  rw [Three.optimum_three_iff]
  constructor
  · intro none hit
    obtain ⟨n,hn⟩ := hit
    exact none n hn
  · intro no n hit
    exact no ⟨n,hit⟩

/-- A total computable bound at any chosen finite simulation budget. A detected
halt certifies the exact optimum. Otherwise the sharp family-wide interval is
retained; failure to halt within the chosen budget is not treated as nonhalting. -/
def bounds (program : Program) (input : List Bool) (fuel : Nat) : Nat × Nat :=
  if test program input fuel then (5,5) else (3,5)

theorem bounds_correct (program : Program) (input : List Bool) (fuel n : Nat)
    (exactDepth : first (standard (fun k => test program input k = true)) T 5 = some n) :
    (bounds program input fuel).1 ≤ n ∧ n ≤ (bounds program input fuel).2 := by
  obtain ⟨m,hm,upper,real,_⟩ := Finite.optimum (fun k => test program input k = true)
  have same : m = n := Option.some.inj (hm.symm.trans exactDepth)
  subst m
  have lower := Three.lower_three (fun k => test program input k = true) n real
  by_cases hit : test program input fuel = true
  · have five := (optimum_five_iff_halts program input).mpr ⟨fuel,hit⟩
    have eq : n = 5 := Option.some.inj (exactDepth.symm.trans five)
    simp [bounds,hit,eq]
  · simpa [bounds,hit] using And.intro lower upper

def halt : Program := []
def loop : Program :=
  [⟨0,false,false,.stay,some 0⟩,⟨0,true,true,.stay,some 0⟩]

theorem halt_halts : Halts halt [] := ⟨1,rfl⟩

theorem loop_steps (n : Nat) :
    runSteps (step loop) n (some (initial [])) = some (initial []) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem loop_not_halts : ¬ Halts loop [] := by
  rintro ⟨n,hn⟩
  have hf : test loop [] n = false := by
    unfold test haltedBy
    rw [loop_steps]
    rfl
  rw [hf] at hn
  cases hn

theorem halt_optimum :
    first (standard (fun n => test halt [] n = true)) T 5 = some 5 :=
  (optimum_five_iff_halts halt []).mpr halt_halts

theorem loop_optimum :
    first (standard (fun n => test loop [] n = true)) T 5 = some 3 :=
  (optimum_three_iff_not_halts loop []).mpr loop_not_halts

/-- info: true -/
#guard_msgs in
#eval test halt [] 1

/-- info: false -/
#guard_msgs in
#eval test loop [] 1000

/-- info: true -/
#guard_msgs in
#eval rule halt [] 0 (sample 4).val 1 1

/-- info: false -/
#guard_msgs in
#eval rule loop [] 0 (sample 4).val 1 1

/-- info: (5, 5) -/
#guard_msgs in
#eval bounds halt [] 10

/-- info: (3, 5) -/
#guard_msgs in
#eval bounds loop [] 10

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines.optimum_five_iff_halts' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_five_iff_halts

end ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines
