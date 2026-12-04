import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyCompiler
import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyExecutable
import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalEnvironmentCertificate

/-! # Direct finite-input evaluation of the compiled infinite rich protocol

This interface computes both the seed templates and the full environment
certificate from the participant, quorum and protected-learner lists. Its
Boolean history evaluator is exactly the named compiled protocol's execution
predicate; no caller-supplied semantic safety oracle is required.
-/

namespace ModalDistribution.LowerBound.RichSeedCompiledExecutable

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open DepthTwoClassification.Executable (Basis)
open RichSeedFamilyFast (T Hist)
open RichSeedFamilyFast.Executable (FreshSupply)
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

def rulesCheck (participants : List P) (bases : List (List P))
    (learners : List V) (anchor : V) (supply : FreshSupply V) (H : Hist P V) : Bool :=
  RichSeedFamilyFast.Executable.rulesCheck
    (RichSeedTemplateEnumeration.enumerate participants learners anchor (fun _ => bases))
    (ConstantTotalEnvironmentCertificate.data participants bases) participants learners
    (fun _ => bases) supply H

def perform (participants : List P) (bases : List (List P))
    (learners : List V) (anchor : V) (supply : FreshSupply V)
    (H : Hist P V) (p : P) (A : (signature V).EventType) : Option (Hist P V) :=
  RichSeedFamilyFast.Executable.perform
    (RichSeedTemplateEnumeration.enumerate participants learners anchor (fun _ => bases))
    (ConstantTotalEnvironmentCertificate.data participants bases) participants learners
    (fun _ => bases) supply H p A

theorem rulesCheck_spec (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases)
    (learners : List V) (anchor : V) (supply : FreshSupply V)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B) (H : Hist P V) :
    rulesCheck participants bases learners anchor supply H = true ↔
      RichSeedFamilyFast.Rules
        (RichSeedTemplateEnumeration.enumerate participants learners anchor (fun _ => bases))
        (T L) B (fun a => a ∈ learners) anchor H := by
  have uniform : ExposureProfileEnvironment.QuorumBasis (T (V := V) L) (fun _ => bases) :=
    ⟨fun _ Q hq => basis.sound Q hq,fun _ Q hq => basis.covers Q hq⟩
  have eligible := RichSeedTemplateEnumeration.eligible L participants learners anchor (fun _ => bases) uniform
  exact RichSeedFamilyFast.Executable.rulesCheck_spec _
    (fun t listed => (eligible t listed).2.2.1) _ participants allP learners (fun _ => bases)
    (T L) uniform B stable
    (ConstantTotalEnvironmentCertificate.data_spec L participants allP bases basis B anchor)
    supply anchor H

/-- The finite-input Boolean test accepts exactly the returned protocol's
finite execution histories, on the original ambient payload type. -/
theorem protocol_check_spec (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (supply : FreshSupply V) (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (M : Model (signature V) P) :
    let uniform : ExposureProfileEnvironment.QuorumBasis (T (V := V) L) (fun _ => bases) :=
      ⟨fun _ Q hq => basis.sound Q hq,fun _ Q hq => basis.covers Q hq⟩
    let Proto := RichSeedFamilyFast.compiledProtocol L triple B participants allP learners anchor
      anchorListed (fun _ => bases) uniform stable supply.choose supply.absent
    rulesCheck participants bases learners anchor supply M.history = true ↔ M ∈ Proto.executions :=
  rulesCheck_spec L participants allP bases basis learners anchor supply B stable M.history

theorem perform_spec (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases)
    (learners : List V) (anchor : V) (supply : FreshSupply V)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (H : Hist P V) (p : P) (A : (signature V).EventType) :
    perform participants bases learners anchor supply H p A =
      some (HBB4.Stable.Construction.append H p (.some A)) ↔
      RichSeedFamilyFast.Step
        (RichSeedTemplateEnumeration.enumerate participants learners anchor (fun _ => bases))
        (T L) B (fun a => a ∈ learners) anchor (p,.some A,H.val) := by
  have uniform : ExposureProfileEnvironment.QuorumBasis (T (V := V) L) (fun _ => bases) :=
    ⟨fun _ Q hq => basis.sound Q hq,fun _ Q hq => basis.covers Q hq⟩
  have eligible := RichSeedTemplateEnumeration.eligible L participants learners anchor (fun _ => bases) uniform
  exact RichSeedFamilyFast.Executable.perform_spec _
    (fun t listed => (eligible t listed).2.2.1) _ participants allP learners (fun _ => bases)
    (T L) uniform B stable
    (ConstantTotalEnvironmentCertificate.data_spec L participants allP bases basis B anchor)
    supply anchor H p A

/-- info: 'ModalDistribution.LowerBound.RichSeedCompiledExecutable.protocol_check_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_check_spec

end ModalDistribution.LowerBound.RichSeedCompiledExecutable
