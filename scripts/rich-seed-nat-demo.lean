import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyCompiler
import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyExecutable
import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalEnvironmentCertificate

/-! Run with `lake env lean --run scripts/rich-seed-nat-demo.lean 12345`.

The participant type has five members; any four form a quorum. Payloads are
unbounded natural numbers. The finite template and environment tables are
computed before the requested payload is used. Both checked histories use
the same generated rules, including the infinite-family safety guard.
-/

open ModalDistribution
open ModalDistribution.LowerBound
open BudgetDepth.Rounds (signature)
open RichSeedFamilyFast.Executable

def demoParticipants : List (Fin 5) := List.finRange 5

def demoBases : List (List (Fin 5)) :=
  demoParticipants.map fun excluded => demoParticipants.filter (· != excluded)

def demoLearners : List Nat := [0]

def demoTemplates :=
  RichSeedTemplateEnumeration.enumerate demoParticipants demoLearners 0 (fun _ => demoBases)

def demoEnvironment := ConstantTotalEnvironmentCertificate.data demoParticipants demoBases

def slowHistory (payload : Nat) : History (Fin 5) (signature Nat).EventType :=
  DoubleTripleSeedConstruction.history [0,1,2,3] 0 3 0 payload

def fastHistory (payload : Nat) : History (Fin 5) (signature Nat).EventType :=
  SeedReady.Fast.Witness.runHistory demoParticipants 0 4 0 payload 2

def checkHistory (H : History (Fin 5) (signature Nat).EventType) : Bool :=
  rulesCheck demoTemplates demoEnvironment demoParticipants demoLearners (fun _ => demoBases) natFresh H

def main (args : List String) : IO UInt32 := do
  let payload ← match args with
    | [] => pure 12345
    | [text] => match text.toNat? with
      | some value => pure value
      | none => throw (IO.userError "payload must be a natural number")
    | _ => throw (IO.userError "usage: lake env lean --run scripts/rich-seed-nat-demo.lean [payload]")
  let slowAccepted := checkHistory (slowHistory payload)
  let fastAccepted := checkHistory (fastHistory payload)
  let proposalAccepted := (perform demoTemplates demoEnvironment demoParticipants demoLearners
    (fun _ => demoBases) natFresh emptyHist 0 ⟨.propose,[payload]⟩).isSome
  IO.println s!"payload: {payload}"
  IO.println s!"optimum: {DepthThreeQuorumCheck.depthCheck demoParticipants demoBases}"
  IO.println s!"payload-independent templates: {demoTemplates.length}"
  IO.println s!"admitted sequentiality profiles: {demoEnvironment.admitted.length}"
  IO.println s!"free proposal accepted: {proposalAccepted}"
  IO.println s!"slow depth-3 prefix accepted: {slowAccepted}"
  IO.println s!"fast depth-3 prefix accepted: {fastAccepted}"
  return if proposalAccepted && slowAccepted && fastAccepted then 0 else 1
