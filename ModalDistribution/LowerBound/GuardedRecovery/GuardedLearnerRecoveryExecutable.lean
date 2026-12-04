import ModalDistribution.LowerBound.GuardedRecovery.FiniteRecoveryRuleDriver
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerRecoveryCompiler

/-! # Runnable permissions for synthesized changing-exposure protocols

The evaluator uses finite participant, value, quorum, and class-mask lists.
Its history guard is the executable continuation kernel. Every permission,
history check, and proper-action append is proved equivalent to the actual
finite-input compiler configuration.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerRecovery.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable rankCeiling)
open HBB4.FrozenRecovery.Concrete (view Own Cert)
open ExposureProfileEnvironment (Table QuorumBasis fromTable rowCheck)
open ExposureSeedFiniteTest.Executable (safeCheck safeCheck_spec)
open FiniteRecoveryExecutable
open FiniteRecoveryActionEncoding (MaskAction)
open GuardedLearner (echoCert_slow echoRoot_slow)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

def rootCheck (bases : V → List (List P)) (a v : V) (w : W P V) : Bool :=
  certCheck bases w.time a (GuardedLearner.echoAtom a v)

omit [Nonempty P] in
theorem rootCheck_spec (T : Topology (signature V) P) (bases : V → List (List P))
    (basis : QuorumBasis T bases) (a v : V) (w : W P V) :
    rootCheck bases a v w = true ↔ HBB4.HasCert T a w (GuardedLearner.echoAtom a v) :=
  certCheck_hasCert T bases basis w a (GuardedLearner.echoAtom a v)

def privateNECheck (values : List V) (table : Table P V)
    (h : PreHistory P (signature V).EventType) (p : P) (a v : V) : Bool :=
  decide (∀ b ∈ values, ∀ u ∈ values, ownCheck h p (GuardedLearner.echoAtom b u) = true →
    rowCheck table p h a b = true → v = u)

omit [Nonempty P] in
theorem privateNECheck_spec (values : List V) (allV : ∀ v, v ∈ values) (table : Table P V)
    (h : PreHistory P (signature V).EventType) (p : P) (a v : V) :
    privateNECheck values table h p a v = true ↔
      ∀ b u, Own (view (fromTable table) p h) p (GuardedLearner.echoAtom b u) → fromTable table p h a b → v = u := by
  simp only [privateNECheck,decide_eq_true_eq,ownCheck_spec (fromTable table) p p]
  exact ⟨fun check b u => check b (allV b) u (allV u),fun check b _ u _ => check b u⟩

def permittedCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (tag : Nat)
    (guardCheck : H P V → V → V → Bool) {ceiling : Nat}
    (p : P) (history : H P V) : MaskAction V ceiling → Bool
  | .echo a v => decide (a ∈ learners) &&
      (inputCheck values history.val v &&
        (guardCheck history a v && privateNECheck values table history.val p a v))
  | .vote a v n => decide (a ∈ learners) &&
      (guardCheck history a v && voteCheck values bases table B tag
        (fun b u => certCheck bases history.val b (GuardedLearner.echoAtom b u)) history.val p a v n.val)
  | .trigger mask a => triggerCheck values table B history.val p mask a
  | .seal mask => sealCheck values tag history.val mask
  | .echoR mask v => handoffCheck values bases B tag (rootCheck bases) history.val mask v &&
      recoveryNECheck values tag history.val p mask v
  | .readyR mask v => readyRCheck values bases tag history.val mask v
  | .deliver a v => decide (a ∈ learners) &&
      (safeCheck F history participants values bases table B a v &&
        deliveryCheck values bases B tag (rootCheck bases) history.val a v)

theorem permittedCheck_spec (cfg : Config P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (learnerSpec : ∀ a, a ∈ cfg.learners ↔ a ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis cfg.topology bases)
    (table : Table P V) (correlation : cfg.correlation = fromTable table)
    (stable : LocalEnvStable cfg.topology (fromTable table) cfg.budget)
    (matching : CodeMatch values cfg.classCode)
    (guardCheck : H P V → V → V → Bool)
    (guardSpec : ∀ H a v, guardCheck H a v = true ↔ cfg.guarded H a v)
    (p : P) (history : H P V) (action : MaskAction V cfg.ceiling) :
    permittedCheck cfg.seed participants values learners bases table cfg.budget cfg.tag
      guardCheck p history action = true ↔ Permitted cfg p history action.slow := by
  have roots (a v : V) (w : W P V) :
      rootCheck bases a v w = true ↔ GuardedLearner.EchoRoot cfg.core a v w :=
    (rootCheck_spec cfg.topology bases basis a v w).trans (echoRoot_slow (cfg := cfg.core) rfl).symm
  have echoes (a v : V) : certCheck bases history.val a (GuardedLearner.echoAtom a v) = true ↔
      Cert cfg.topology (view (fromTable table) p history.val) a (GuardedLearner.echoAtom a v) :=
    certCheck_spec cfg.topology bases basis (fromTable table) p history.val a (GuardedLearner.echoAtom a v)
  cases action with
  | echo a v =>
    simp only [permittedCheck,MaskAction.slow,Permitted,GuardedLearner.Permitted,Action.core,
      Bool.and_eq_true,decide_eq_true_eq,
      inputCheck_spec values allV,guardSpec,privateNECheck_spec values allV,learnerSpec,correlation,
      GuardedLearner.Input,Bool.false_eq_true,false_implies,and_true]
    rfl
  | vote a v n =>
    have vote := voteCheck_spec cfg.topology values allV bases basis table cfg.budget
      cfg.classCode matching cfg.tag _ _ echoes history.val p a v n.val
    simp only [permittedCheck,MaskAction.slow,Permitted,GuardedLearner.Permitted,Action.core,
      Bool.and_eq_true,decide_eq_true_eq,
      guardSpec,learnerSpec,correlation,GuardedLearner.VotePermission,GuardedLearner.Config.rank,
      GuardedLearner.Action.atom,echoCert_slow (cfg := cfg.core) rfl]
    exact and_congr_right (fun _ => and_congr_right (fun _ => vote))
  | trigger mask a =>
    simpa only [permittedCheck,MaskAction.slow,Permitted,GuardedLearner.Permitted,Action.core,
      correlation,TriggerSem,GuardedLearner.Config.rank]
      using triggerCheck_spec values allV table cfg.budget history.val p mask a
  | «seal» mask =>
    simpa only [permittedCheck,MaskAction.slow,Permitted,GuardedLearner.Permitted,Action.core,
      correlation,GuardedLearner.Action.atom,triggerLabel]
      using sealCheck_spec values allV cfg.classCode matching cfg.tag
        (fromTable table) p history.val mask
  | echoR mask v =>
    have handoff := handoffCheck_spec cfg.topology values allV bases basis cfg.budget
      (GuardedLearner.EchoRoot cfg.core) (rootCheck bases) roots cfg.classCode matching cfg.tag
      (fromTable table) p history.val mask v
    have ne := recoveryNECheck_spec values allV cfg.classCode matching cfg.tag
      (fromTable table) p p history.val mask v
    simpa only [permittedCheck,MaskAction.slow,Permitted,GuardedLearner.Permitted,Action.core,
      Bool.and_eq_true,correlation,
      GuardedLearner.Handoff,HandoffSem,GuardedLearner.Reported,ReportedSem,GuardedLearner.Support,
      SupportSem,GuardedLearner.Config.rank,GuardedLearner.Action.atom,
      sealLabel,echoRLabel] using and_congr handoff ne
  | readyR mask v =>
    simpa only [permittedCheck,MaskAction.slow,Permitted,GuardedLearner.Permitted,Action.core,correlation,
      GuardedLearner.Action.atom,echoRLabel,readyRLabel] using readyRCheck_spec cfg.topology values allV bases basis
        cfg.classCode matching cfg.tag (fromTable table) p history.val mask v
  | deliver a v =>
    have safe := safeCheck_spec cfg.topology participants allP values allV bases basis table
      cfg.budget stable cfg.seed history a v
    rw [← SeedFamilySafety.ofHistory_iff] at safe
    have delivery := deliveryCheck_spec cfg.topology values allV bases basis cfg.budget
      (GuardedLearner.EchoRoot cfg.core) (rootCheck bases) roots cfg.classCode matching cfg.tag
      (fromTable table) p history.val a v
    simp only [permittedCheck,MaskAction.slow,Permitted,GuardedLearner.Permitted,Action.core,
      Bool.and_eq_true,decide_eq_true_eq,
      learnerSpec,correlation,GuardedLearner.Support,GuardedLearner.Config.rank,GuardedLearner.Action.atom]
    exact and_congr_right (fun _ => and_congr safe delivery)

def kernelGuardCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (history : H P V) (a v : V) : Bool :=
  let A := InitialContinuationAnchors.anchors participants values F
  FiniteContinuationKernel.kernelCheck participants values learners bases table B A F
    (FiniteContinuationKernel.atHistory participants A history a v)

def compilerPermission (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (p : P) (history : H P V) (action : MaskAction V (rankCeiling B learners)) : Bool :=
  permittedCheck F participants values learners bases table B (SeedReady.freshTag F)
    (kernelGuardCheck F participants values learners bases table B) p history action

theorem compilerPermission_spec (F : H P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (p : P) (history : H P V) (action : MaskAction V (rankCeiling B learners)) :
    compilerPermission F participants values learners bases table B p history action = true ↔
      Permitted (Compiler.config F T participants values allV learners bases table B)
        p history action.slow :=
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

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerRecovery.Executable.compilerPerform_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compilerPerform_spec

end ModalDistribution.LowerBound.GuardedLearnerRecovery.Executable
