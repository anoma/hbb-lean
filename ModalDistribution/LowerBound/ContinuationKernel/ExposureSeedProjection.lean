import ModalDistribution.LowerBound.ContinuationKernel.FiniteSeedSummary
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedExtension

/-! # Reference histories generated from seed tuples and free proposals

The first lemma isolates the part of a reference-history construction that
uses the abstract protocol interface: a history assembled from already
permitted seed tuples, null tuples, and proper proposals is admitted by every
such protocol. The proposal tuples may have arbitrary well-formed finite
pasts. No environment or fairness predicate is used for this admission.
-/

namespace ModalDistribution.LowerBound.ExposureSeedProjection

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def SeedPermissions (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (F : H P V) : Prop :=
  ∀ w ∈ F.val, ∀ A, w.event = .some A →
    ∃ M ∈ Proto.executions, M.learner = T ∧ corrOf (symbols 0).toBase M = κ ∧ w ∈ M.history.val

def Generated (F J : H P V) : Prop :=
  ∀ w ∈ J.val, ∀ A, w.event = .some A →
    w ∈ F.val ∨ ∃ v : V, w.event = .some ⟨.propose,[v]⟩

/-- Free proposals can be inserted above arbitrary previously permitted pasts;
local closure then assembles all those proposals and the exact seed tuples.
The proof is by the height of each proposal's finite causal past. -/
theorem generated_execution
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (F : H P V)
    (seed : SeedPermissions Proto T κ F) (J : H P V) (generated : Generated F J)
    (Live : Set P) : PaddedEcho.run T κ Live J ∈ Proto.executions := by
  have claim : ∀ n, ∀ K : H P V, PreHistory.height K.val = n → Generated F K →
      ∀ L : Set P, PaddedEcho.run T κ L K ∈ Proto.executions := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K height permitted L
      apply Proto.local_closure
      intro w hw A label
      rcases permitted w hw A label with old | ⟨v,proposal⟩
      · obtain ⟨M,exec,topology,correlation,mem⟩ := seed w old A label
        exact ⟨M,exec,topology,correlation.trans (PaddedEcho.run_corr ..).symm,mem⟩
      · let C : H P V := ⟨w.time,K.time_hered hw⟩
        have smaller : PreHistory.height C.val < n := by
          rw [← height]
          exact PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hw)
        have prior : Generated F C :=
          fun u hu A label => permitted u (K.time_subset hw u hu) A label
        have executable := ih _ smaller C rfl prior L
        let N := PaddedEcho.run T κ L (append C w.place (.some ⟨.propose,[v]⟩))
        have added : ∀ t, t ∈ N.history.val ↔ t ∈ C.val ∨ t = w := by
          intro t
          change t ∈ (append C w.place (.some ⟨.propose,[v]⟩)).val ↔ _
          rw [mem_append]
          have tuple : (w.place,.some ⟨.propose,[v]⟩,C.val) = w := by
            rcases w with ⟨p,e,h⟩
            change e = .some ⟨.propose,[v]⟩ at proposal
            simp only [World.place, C, World.time, proposal]
          rw [tuple]
          exact or_comm
        have execN : N ∈ Proto.executions :=
          Proto.propose_free (PaddedEcho.run T κ L C) N executable rfl rfl
            w v proposal added
        exact ⟨N,execN,rfl,(PaddedEcho.run_corr ..).trans (PaddedEcho.run_corr ..).symm,
          (added w).mpr (Or.inr rfl)⟩
  exact claim _ J rfl generated Live

end ModalDistribution.LowerBound.ExposureSeedProjection
