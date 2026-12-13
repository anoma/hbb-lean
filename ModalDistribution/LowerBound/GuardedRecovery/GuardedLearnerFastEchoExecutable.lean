import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerSafety
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastRules
import ModalDistribution.LowerBound.GuardedRecovery.FiniteRecoveryGuards
import ModalDistribution.LowerBound.GuardedRecovery.FiniteRecoveryExecutable
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastExecutable

/-! # Finite public/private echo checks

The root certificate accepts both learner-specific private echoes and the
original public echo label. Each non-equivocation condition is checked over
the actual finite strict past and the finite payload list.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.FrozenRecovery.Concrete (view Own signs)
open ExposureProfileEnvironment (Table QuorumBasis fromTable rowCheck)
open SeedReady.Executable (labelCheck labelCheck_spec proposedCheck proposedCheck_spec)
open FiniteRecoveryExecutable (W seenCheck ownCheck ownCheck_spec signsCheck signsCheck_spec)
open GuardedLearner (EchoLabel EchoCert EchoRoot echo_cert_iff)
open scoped Formula PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]

def echoLabelCheck (a v : V) (w : W P V) : Bool :=
  labelCheck w (GuardedLearner.echoAtom a v) || labelCheck w ⟨.echo,[v]⟩

variable [Nonempty P]

theorem echoLabelCheck_spec (cfg : Config P V) (a v : V) (w : W P V) :
    echoLabelCheck a v w = true ↔ EchoLabel (cfg.core true) a v w := by
  simp only [echoLabelCheck,Bool.or_eq_true,labelCheck_spec,EchoLabel,
    HBB4.FrozenRecovery.Concrete.Matches,true_and]

def mixedCertificateCheck (bases : V → List (List P))
    (h : PreHistory P (signature V).EventType) (a v : V) : Bool :=
  signsCheck bases h.toList a (echoLabelCheck a v)

theorem mixedCertificateCheck_spec (cfg : Config P V)
    (bases : V → List (List P)) (basis : QuorumBasis cfg.topology bases)
    (h : PreHistory P (signature V).EventType) (a v : V) :
    mixedCertificateCheck bases h a v = true ↔
      signs cfg.topology a (fun w => w ∈ h ∧ EchoLabel (cfg.core true) a v w) := by
  simp only [mixedCertificateCheck,signsCheck_spec cfg.topology bases basis,mem_toList,
    echoLabelCheck_spec cfg]

theorem mixedCertificateCheck_echoCert (cfg : Config P V)
    (bases : V → List (List P)) (basis : QuorumBasis cfg.topology bases)
    (p : P) (h : PreHistory P (signature V).EventType) (a v : V) :
    mixedCertificateCheck bases h a v = true ↔
      EchoCert (cfg.core true) (view cfg.correlation p h) a v :=
  (mixedCertificateCheck_spec cfg bases basis h a v).trans (echo_cert_iff (cfg := cfg.core true)).symm

def rootCheck (bases : V → List (List P)) (a v : V) (w : W P V) : Bool :=
  mixedCertificateCheck bases w.time a v

theorem rootCheck_spec (cfg : Config P V)
    (bases : V → List (List P)) (basis : QuorumBasis cfg.topology bases)
    (a v : V) (w : W P V) :
    rootCheck bases a v w = true ↔ EchoRoot (cfg.core true) a v w :=
  mixedCertificateCheck_spec cfg bases basis w.time a v

def privateNECheck (values : List V) (table : Table P V) (p : P)
    (h : PreHistory P (signature V).EventType) (a v : V) : Bool :=
  decide (∀ b ∈ values, ∀ u ∈ values,
    ownCheck h p (GuardedLearner.echoAtom b u) = true → rowCheck table p h a b = true → v = u)

omit [Nonempty P] in
theorem privateNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (table : Table P V) (p : P) (h : PreHistory P (signature V).EventType) (a v : V) :
    privateNECheck values table p h a v = true ↔
      ∀ b u, Own (view (fromTable table) p h) p (GuardedLearner.echoAtom b u) → fromTable table p h a b → v = u := by
  simp only [privateNECheck,decide_eq_true_eq,ownCheck_spec (fromTable table) p p,fromTable]
  exact ⟨fun test b u => test b (allV b) u (allV u),fun test b _ u _ => test b u⟩

def publicNECheck (values : List V) (p : P)
    (h : PreHistory P (signature V).EventType) (v : V) : Bool :=
  decide (∀ u ∈ values, ownCheck h p ⟨.echo,[u]⟩ = true → v = u)

omit [Nonempty P] in
theorem publicNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType) (v : V) :
    publicNECheck values p h v = true ↔
      ∀ u, Own (view κ p h) p ⟨.echo,[u]⟩ → v = u := by
  simp only [publicNECheck,decide_eq_true_eq,ownCheck_spec κ p p]
  exact ⟨fun test u => test u (allV u),fun test u _ => test u⟩

def allPrivateNECheck (values : List V) (p : P)
    (h : PreHistory P (signature V).EventType) (v : V) : Bool :=
  decide (∀ b ∈ values, ∀ u ∈ values, ownCheck h p (GuardedLearner.echoAtom b u) = true → v = u)

omit [Nonempty P] in
theorem allPrivateNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType) (v : V) :
    allPrivateNECheck values p h v = true ↔
      ∀ b u, Own (view κ p h) p (GuardedLearner.echoAtom b u) → v = u := by
  simp only [allPrivateNECheck,decide_eq_true_eq,ownCheck_spec κ p p]
  exact ⟨fun test b u => test b (allV b) u (allV u),fun test b _ u _ => test b u⟩

end ModalDistribution.LowerBound.GuardedLearnerFast.Executable
