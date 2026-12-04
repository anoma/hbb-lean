import ModalDistribution.LowerBound.FiniteFastRuleDriver
import ModalDistribution.LowerBound.FiniteRecoveryGuards
import ModalDistribution.LowerBound.FiniteContinuationGuard
import ModalDistribution.LowerBound.GuardedLearnerFastCompiler

/-! # Runnable local permissions for the dynamic fast compiler

Every branch is a terminating finite-history computation. Root certificates
combine public and learner-specific echoes. The continuation guard is the
finite greatest-fixed-point kernel, and every new slow delivery checks the
original exposure environment against all exact seed cones.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.FrozenRecovery.Concrete (view)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable rankCeiling)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ExposureSeedFiniteTest.Executable (safeCheck safeCheck_spec)
open FiniteRecoveryExecutable
open FiniteRecoveryActionEncoding (FastAction MaskAction)
open GuardedLearner (EchoCert EchoRoot VotePermission Support Handoff Reported)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def permittedCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (tag ceiling : Nat)
    (guardCheck : H P V → V → V → Bool) (p : P) (history : H P V)
    (action : FastAction V ceiling) : Bool :=
  match action with
  | .ordinary (.echo a v) => decide (a ∈ learners ∧ inputCheck values history.val v = true ∧
      guardCheck history a v = true ∧ privateNECheck values table p history.val a v = true ∧
      publicNECheck values p history.val v = true)
  | .ordinary (.vote a v n) => decide (a ∈ learners ∧ guardCheck history a v = true ∧
      voteCheck values bases table B tag (mixedCertificateCheck bases history.val) history.val p a v n.val = true)
  | .ordinary (.deliver a v) => decide (a ∈ learners ∧
      safeCheck F history participants values bases table B a v = true ∧
      deliveryCheck values bases B tag (rootCheck bases) history.val a v = true)
  | .ordinary (.trigger mask a) => triggerCheck values table B history.val p mask a
  | .ordinary (.seal mask) => sealCheck values tag history.val mask
  | .ordinary (.echoR mask v) =>
      handoffCheck values bases B tag (rootCheck bases) history.val mask v &&
        recoveryNECheck values tag history.val p mask v
  | .ordinary (.readyR mask v) => readyRCheck values bases tag history.val mask v
  | .publicEcho v => decide (inputCheck values history.val v = true ∧
      (∀ a ∈ learners, guardCheck history a v = true) ∧
      allPrivateNECheck values p history.val v = true ∧ publicNECheck values p history.val v = true)
  | .fast a v => decide (a ∈ learners ∧ SeedReady.Fast.Executable.fastCheck participants history.val v = true)

theorem permittedCheck_spec (cfg : Config P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (learnerEq : ∀ a, a ∈ cfg.learners ↔ a ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis cfg.topology bases)
    (table : Table P V) (correlation : cfg.correlation = fromTable table)
    (stable : LocalEnvStable cfg.topology (fromTable table) cfg.budget)
    (matching : CodeMatch values cfg.classCode)
    (guardCheck : H P V → V → V → Bool)
    (guardSpec : ∀ history a v, guardCheck history a v = true ↔ cfg.guarded history a v)
    (p : P) (history : H P V) (action : FastAction V cfg.ceiling) :
    permittedCheck cfg.seed participants values learners bases table cfg.budget cfg.tag cfg.ceiling
      guardCheck p history action = true ↔ Permitted cfg p history action.semantic := by
  have roots := rootCheck_spec cfg bases basis
  have echoes := mixedCertificateCheck_echoCert cfg bases basis p history.val
  cases action with
  | publicEcho v =>
    simp only [permittedCheck,FastAction.semantic,Permitted,GuardedLearner.Permitted,Action.core,
      true_and,decide_eq_true_eq,inputCheck_spec values allV,GuardedLearnerRecovery.Input,
      GuardedLearner.Input,guardSpec,allPrivateNECheck_spec values allV cfg.correlation p,
      publicNECheck_spec values allV cfg.correlation p,learnerEq]
  | fast a v =>
    simp only [permittedCheck,FastAction.semantic,Permitted,GuardedLearner.Permitted,Action.core,
      true_and,decide_eq_true_eq,learnerEq,SeedReady.Fast.Executable.fastCheck_spec participants allP]
  | ordinary action =>
    cases action with
    | echo a v =>
      simp only [permittedCheck,FastAction.semantic,MaskAction.fast,Permitted,
        GuardedLearner.Permitted,Action.core,true_implies,decide_eq_true_eq,
        inputCheck_spec values allV,GuardedLearnerRecovery.Input,GuardedLearner.Input,guardSpec,
        privateNECheck_spec values allV,publicNECheck_spec values allV (fromTable table) p,
        correlation,learnerEq]
      rfl
    | vote a v n =>
      simp only [permittedCheck,FastAction.semantic,MaskAction.fast,Permitted,
        GuardedLearner.Permitted,Action.core,decide_eq_true_eq,learnerEq,guardSpec,
        voteCheck_spec cfg.topology values allV bases basis table cfg.budget cfg.classCode matching
          cfg.tag (EchoCert (cfg.core true) (view cfg.correlation p history.val))
          (mixedCertificateCheck bases history.val) echoes history.val p a v n.val]
      simp only [VoteSem,VotePermission,GuardedLearner.Config.rank,sealLabel,
        GuardedLearner.Action.atom,correlation]
      rfl
    | deliver a v =>
      simp only [permittedCheck,FastAction.semantic,MaskAction.fast,Permitted,
        GuardedLearner.Permitted,Action.core,decide_eq_true_eq,learnerEq,
        safeCheck_spec cfg.topology participants allP values allV bases basis table cfg.budget stable,
        deliveryCheck_spec cfg.topology values allV bases basis cfg.budget (EchoRoot (cfg.core true))
          (rootCheck bases) roots cfg.classCode matching cfg.tag cfg.correlation p history.val a v]
      simp only [DeliverySem,SupportSem,Support,SeedFamilySafety.ofHistory_iff,
        GuardedLearner.Config.rank,triggerLabel,readyRLabel,GuardedLearner.Action.atom,correlation]
      rfl
    | trigger mask a =>
      simpa only [permittedCheck,FastAction.semantic,MaskAction.fast,Permitted,
        GuardedLearner.Permitted,Action.core,TriggerSem,GuardedLearner.Config.rank,correlation]
        using triggerCheck_spec values allV table cfg.budget history.val p mask a
    | «seal» mask =>
      simpa only [permittedCheck,FastAction.semantic,MaskAction.fast,Permitted,
        GuardedLearner.Permitted,Action.core,triggerLabel,GuardedLearner.Action.atom]
        using sealCheck_spec values allV cfg.classCode matching cfg.tag cfg.correlation p
          history.val mask
    | echoR mask v =>
      simp only [permittedCheck,FastAction.semantic,MaskAction.fast,Permitted,
        GuardedLearner.Permitted,Action.core,Bool.and_eq_true,
        handoffCheck_spec cfg.topology values allV bases basis cfg.budget (EchoRoot (cfg.core true))
          (rootCheck bases) roots cfg.classCode matching cfg.tag cfg.correlation p history.val mask v,
        recoveryNECheck_spec values allV cfg.classCode matching cfg.tag cfg.correlation p p
          history.val mask v]
      simp only [HandoffSem,Handoff,ReportedSem,Reported,SupportSem,Support,
        GuardedLearner.Config.rank,sealLabel,echoRLabel,GuardedLearner.Action.atom]
    | readyR mask v =>
      simpa only [permittedCheck,FastAction.semantic,MaskAction.fast,Permitted,
        GuardedLearner.Permitted,Action.core,echoRLabel,readyRLabel,GuardedLearner.Action.atom]
        using readyRCheck_spec cfg.topology values allV bases basis cfg.classCode matching cfg.tag
          cfg.correlation p history.val mask v

def continuationGuardCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F history : H P V) (a v : V) : Bool :=
  FiniteContinuationKernel.kernelCheck participants values learners bases table B A F
    (FiniteContinuationKernel.atHistory participants A history a v)

omit [Nonempty P] in
theorem continuationGuardCheck_spec (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F history : H P V) (a v : V) :
    continuationGuardCheck participants values learners bases table B A F history a v = true ↔
      FiniteContinuationGuard.Guard participants values learners bases table B A F history a v := Iff.rfl

/-- Check the entire finite execution of the actual finite-kernel compiler. -/
def continuationRulesCheck (F A : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (tag ceiling : Nat)
    (history : H P V) : Bool :=
  rulesCheck F values tag ceiling
    (permittedCheck F participants values learners bases table B tag ceiling
      (continuationGuardCheck participants values learners bases table B A F)) history

/-- Perform one permitted action, using the actual finite continuation kernel. -/
def continuationPerform (F A : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (tag ceiling : Nat)
    (history : H P V) (p : P) (event : (signature V).EventType) : Option (H P V) :=
  perform F values tag ceiling
    (permittedCheck F participants values learners bases table B tag ceiling
      (continuationGuardCheck participants values learners bases table B A F)) history p event

def kernelGuardCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (history : H P V) (a v : V) : Bool :=
  continuationGuardCheck participants values learners bases table B
    (InitialContinuationAnchors.anchors participants values F) F history a v

def compilerPermission (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (p : P) (history : H P V) (action : FastAction V (rankCeiling B learners)) : Bool :=
  permittedCheck F participants values learners bases table B (SeedReady.freshTag F)
    (rankCeiling B learners) (kernelGuardCheck F participants values learners bases table B) p history action

theorem compilerPermission_spec (F : H P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (p : P) (history : H P V) (action : FastAction V (rankCeiling B learners)) :
    compilerPermission F participants values learners bases table B p history action = true ↔
      Permitted (Compiler.config F T participants values allV learners bases table B)
        p history action.semantic :=
  permittedCheck_spec (Compiler.config F T participants values allV learners bases table B)
    participants allP values allV learners (fun _ => Iff.rfl) bases basis table rfl stable
    (fun _ => rfl) (kernelGuardCheck F participants values learners bases table B)
    (fun _ _ _ => Iff.rfl) p history action

def compilerRulesCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (history : H P V) : Bool :=
  rulesCheck F values (SeedReady.freshTag F) (rankCeiling B learners)
    (compilerPermission F participants values learners bases table B) history

theorem compilerRulesCheck_spec (F : H P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (history : H P V) :
    compilerRulesCheck F participants values learners bases table B history = true ↔
      Rules (Compiler.config F T participants values allV learners bases table B) history :=
  rulesCheck_spec (Compiler.config F T participants values allV learners bases table B)
    values allV (fun _ => rfl) _
    (compilerPermission_spec F T participants allP values allV learners bases basis table B stable) history

def compilerPerform (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (history : H P V) (p : P) (event : (signature V).EventType) : Option (H P V) :=
  perform F values (SeedReady.freshTag F) (rankCeiling B learners)
    (compilerPermission F participants values learners bases table B) history p event

theorem compilerPerform_spec (F : H P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (history : H P V) (p : P) (event : (signature V).EventType) :
    compilerPerform F participants values learners bases table B history p event =
      some (HBB4.Stable.Construction.append history p (.some event)) ↔
      Step (Compiler.config F T participants values allV learners bases table B)
        (p,.some event,history.val) :=
  perform_spec (Compiler.config F T participants values allV learners bases table B)
    values allV (fun _ => rfl) _
    (compilerPermission_spec F T participants allP values allV learners bases basis table B stable)
    history p event

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.Executable.compilerPerform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compilerPerform_spec

end ModalDistribution.LowerBound.GuardedLearnerFast.Executable
