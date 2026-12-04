import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalRuleCompiler
import ModalDistribution.LowerBound.ConstantTotal.HubFastDepthThree

/-! Run with `lake env lean --run scripts/constant-total-compiler-demo.lean 12345`.

Every case invokes the same finite-input compiler. Its returned history test
checks an optimum-depth slow prefix, a depth-three fast prefix and a free
proposal with the supplied unbounded natural-number payload.
-/

open ModalDistribution
open ModalDistribution.LowerBound
open BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append)

theorem listedFin (n : Nat) (p : Fin n) : p ∈ List.finRange n := List.mem_ofFn.mpr ⟨p,rfl⟩

def depthTwoPrefix {P : Type} (proposer receiver : P) (payload : Nat) :
    History P (signature Nat).EventType :=
  append (singleHist proposer (.some ⟨.propose,[payload]⟩)) receiver (.some ⟨.deliverSlow,[(0 : Nat),payload]⟩)

def checkCase {P : Type} [Nonempty P] [DecidableEq P] [Repr P]
    (name : String) (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (proposer : P) (payload : Nat)
    (slow fast : History P (signature Nat).EventType) (expected : Nat) : IO Bool := do
  let compiled := ConstantTotalRuleCompiler.compile participants allP [0] 0 bases
    RichSeedFamilyFast.Executable.natFresh
  let proposed := compiled.checkHistory (singleHist proposer (.some ⟨.propose,[payload]⟩))
  let slowAccepted := compiled.checkHistory slow
  let fastAccepted := compiled.checkHistory fast
  let passed := compiled.depth == expected && proposed && slowAccepted && fastAccepted
  IO.println s!"{name}: depth={compiled.depth}, branch={repr compiled.branch}, proposal={proposed}, slow={slowAccepted}, fast={fastAccepted}"
  return passed

def main (args : List String) : IO UInt32 := do
  let payload ← match args with
    | [] => pure 12345
    | [text] => match text.toNat? with
      | some value => pure value
      | none => throw (IO.userError "payload must be a natural number")
    | _ => throw (IO.userError "usage: lake env lean --run scripts/constant-total-compiler-demo.lean [payload]")
  IO.println s!"payload: {payload}"
  let p2 := List.finRange 2
  let p3 := List.finRange 3
  let p5 := List.finRange 5
  let star ← checkCase "star" p3 (listedFin 3) [[0,1],[0,2]] 0 payload
    (depthTwoPrefix 0 1 payload) (HubFast.fastPrefix p3 0 2 0 payload) 2
  let pair ← checkCase "two participants" p2 (listedFin 2) [[0,1]] 0 payload
    (depthTwoPrefix 0 1 payload) (HubFast.fastPrefix p2 0 1 0 payload) 2
  let principal ← checkCase "principal {0,1} with third participant" p3 (listedFin 3) [[0,1]] 0 payload
    (DoubleTripleSeedConstruction.history [0,1] 0 1 0 payload)
    (SeedReady.Fast.Witness.runHistory p3 0 2 0 payload 2) 3
  let fourOfFive := p5.map fun excluded => p5.filter (· != excluded)
  let rich ← checkCase "four of five" p5 (listedFin 5) fourOfFive 0 payload
    (DoubleTripleSeedConstruction.history [0,1,2,3] 0 3 0 payload)
    (SeedReady.Fast.Witness.runHistory p5 0 4 0 payload 2) 3
  let triangle ← checkCase "two of three" p3 (listedFin 3) [[0,1],[0,2],[1,2]] 0 payload
    (EmptySeedFast.slowPrefix [0,1] 0 1 0 payload) (HubFast.fastPrefix p3 0 2 0 payload) 4
  return if star && pair && principal && rich && triangle then 0 else 1
