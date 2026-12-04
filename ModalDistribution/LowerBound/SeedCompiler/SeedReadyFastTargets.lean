import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastProtocol
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyTargets
import ModalDistribution.LowerBound.SeedSearch.SeedHistoryFinite
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # Exact target latency is preserved by the seed extension

A target certificate is one honest finite cone with its designated delivery,
one proposal, and the original after-proposal condition. The extension protocol
keeps that exact cone; ordinary completion supplies fairness without changing
the designated world's depth or adding proposals.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem seed_target_attained
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F)
    (nonempty : ∃ M, Environment B T κ 0 M)
    {cap : Nat} {target : Target T} (witness : SeedTarget F cap target) :
    let Proto := protocol F T κ B participants allP values allV learners anchor
      exposure stable total checks clean seedInput
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap target M := by
  intro Proto
  exact target_attained Proto (protocol_preserves_seed F T κ B participants allP values allV
    learners anchor exposure stable total checks clean seedInput) rfl exposure stable nonempty witness

theorem compile
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F) (seedInput : SeedInput F) (early : SeedAgreement F T κ B)
    (nonempty : ∃ M, Environment B T κ 0 M)
    (cap : Nat) (coverage : ∀ target : Target T, target.learner ∈ learners → SeedTarget F cap target) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ target : Target T, target.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap target M := by
  let Proto := protocol F T κ B participants allP values allV learners anchor
    exposure stable total checks clean seedInput
  refine ⟨Proto,protocol_correct F T κ B participants allP values allV learners anchor
      exposure stable total checks clean seedInput early,
    protocol_hiding F T κ B participants allP values allV learners anchor
      exposure stable total checks clean seedInput,
    protocol_fastGuarantees F T κ B participants allP values allV learners anchor
      exposure stable total checks clean seedInput,rfl,fun _ fair => fair.1,?_⟩
  intro target member
  exact seed_target_attained F T κ B participants allP values allV learners anchor
    exposure stable total checks clean seedInput nonempty (coverage target member)

omit [Nonempty P] [DecidableEq P] [DecidableEq (World P (signature V).EventType)] in
theorem clean_of_candidates
    {F : History P (signature V).EventType} {seeds : List (World P (signature V).EventType)}
    {participants : List P} {values : List V} {bound listBound cap : Nat}
    (cover : SeedHistoryFinite.Covers seeds F)
    (listed : ∀ d ∈ seeds, d ∈ FiniteSeedSyntax.candidates participants
      (FiniteSeedLabels.alphabet values bound) listBound cap) : Clean F := by
  apply clean_of_alphabet
  intro w hw
  obtain ⟨d,hd,before⟩ := (cover w).mp hw
  exact FiniteSeedSyntax.candidates_cone_labels participants
    (FiniteSeedLabels.alphabet values bound) listBound cap (listed d hd) w before

omit [Nonempty P] [DecidableEq (World P (signature V).EventType)] in
theorem clean_of_assignment [DecidableEq V]
    {F : History P (signature V).EventType} {seeds : List (World P (signature V).EventType)}
    {participants : List P} {values : List V} {count cap : Nat}
    (member : seeds ∈ SeedHistoryFinite.boundedAssignments participants values count cap)
    (built : SeedHistoryFinite.build seeds = some F) : Clean F := by
  exact clean_of_candidates (SeedHistoryFinite.build_sound built).1
    ((SeedHistoryFinite.boundedAssignments_spec participants values count cap seeds).mp member).2

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.compile' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compile

end ModalDistribution.LowerBound.SeedReady.Fast
