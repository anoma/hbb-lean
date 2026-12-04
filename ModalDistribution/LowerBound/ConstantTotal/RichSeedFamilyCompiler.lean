import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyProtocol
import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyFastWitness
import ModalDistribution.LowerBound.ConstantTotal.RichSeedTemplateEnumeration
import ModalDistribution.LowerBound.SeedCompiler.SeedTargetAttainment

/-! # A payload-independent depth-three compiler

The finite input comprises participants, protected learners and a quorum
basis. The generated template list has no payload alphabet. Every payload of
the ambient infinite type receives its canonical depth-three good case in
the same protocol.
-/

namespace ModalDistribution.LowerBound.RichSeedFamilyFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (QuorumBasis)
open TopologyDepth.Synthesis (Target Within)
open RichSeedTemplateEnumeration (enumerate)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

def compiledProtocol (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values) :
    Protocol (signature V) P (symbols 0).toBase :=
  protocol L triple (enumerate participants learners anchor bases)
    (RichSeedTemplateEnumeration.eligible L participants learners anchor bases basis)
    (RichSeedTemplateEnumeration.nonempty_of_protected L triple participants allP learners anchor
      anchorListed bases basis) B stable participants allP learners anchor fresh fresh_spec

theorem compiledProtocol_guarantees
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    let Proto := compiledProtocol L triple B participants allP learners anchor anchorListed
      bases basis stable fresh fresh_spec
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B (T L) κTop 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target (T L), x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 3 x M := by
  let templates := enumerate participants learners anchor bases
  have eligible := RichSeedTemplateEnumeration.eligible L participants learners anchor bases basis
  have hasTemplate := RichSeedTemplateEnumeration.nonempty_of_protected L triple participants allP
    learners anchor anchorListed bases basis
  let Proto := compiledProtocol L triple B participants allP learners anchor anchorListed
    bases basis stable fresh fresh_spec
  refine ⟨protocol_correct L triple templates eligible hasTemplate B stable participants allP
      learners anchor fresh fresh_spec,
    protocol_hiding L triple templates eligible hasTemplate B stable participants allP
      learners anchor fresh fresh_spec,
    protocol_fastGuarantees L triple templates eligible hasTemplate B stable participants allP
      learners anchor fresh fresh_spec,rfl,fun _ fair => fair.1,?_⟩
  intro x learner
  obtain ⟨t,listed,witness⟩ := RichSeedTemplateEnumeration.coverage L participants allP learners
    anchor bases basis x learner
  exact SeedTargetAttainment.attained Proto (t.history x.value) (T L) κTop B
    (by intro _ _ _ _; rfl) stable rfl
    (protocol_preserves_seed L triple templates eligible hasTemplate B stable participants allP
      learners anchor fresh fresh_spec listed x.value) nonempty witness

theorem realizable
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    SeedProtectedOptimum.RealizableOn (T L) (Environment B (T L) κTop 0) learners 3 := by
  obtain ⟨correct,hide,_,env,network,targets⟩ := compiledProtocol_guarantees L triple B participants
    allP learners anchor anchorListed bases basis stable fresh fresh_spec nonempty
  exact ⟨_,correct,hide,env,network,targets⟩

/-- The explicitly compiled protocol has a depth-three all-live fast good
case for every proposed value and every protected learner. -/
theorem compiledProtocol_fast_three
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := compiledProtocol L triple B participants allP learners anchor anchorListed
      bases basis stable fresh fresh_spec
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 :=
  Witness.fast_three L triple (enumerate participants learners anchor bases)
    (RichSeedTemplateEnumeration.eligible L participants learners anchor bases basis)
    (RichSeedTemplateEnumeration.nonempty_of_protected L triple participants allP learners anchor
      anchorListed bases basis) B stable participants allP learners anchor fresh fresh_spec
    nonempty proposer receiver a v member

/-- One protocol serves every ambient payload with every original guarantee.
Its template list is computed directly from the finite topology input. -/
theorem compile_fast
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B (T L) κTop 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ x : Target (T L), x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 3 x M) ∧
      (∀ proposer receiver : P, ∀ a v : V, a ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
          (∀ p h, IsLive (symbols 0).toBase M p h) ∧
          (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
          (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
            ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
          ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
            d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3) := by
  let Proto := compiledProtocol L triple B participants allP learners anchor anchorListed
    bases basis stable fresh fresh_spec
  obtain ⟨correct,hide,fast,env,network,targets⟩ := compiledProtocol_guarantees L triple B participants
    allP learners anchor anchorListed bases basis stable fresh fresh_spec nonempty
  refine ⟨Proto,correct,hide,fast,env,network,targets,?_⟩
  exact compiledProtocol_fast_three L triple B participants allP learners anchor anchorListed
    bases basis stable fresh fresh_spec nonempty

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.compiledProtocol_guarantees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledProtocol_guarantees
/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable
/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.compile_fast' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compile_fast

end ModalDistribution.LowerBound.RichSeedFamilyFast
