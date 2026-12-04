import ModalDistribution.LowerBound.SeedCompiler.SeedReadyParameters
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedFiniteTest

/-! # Fresh initial announcements admit shallow seed-safe echoes

An initial proposal at one participant and fresh initial announcements at
every other participant can precede an echo at depth two. A conflicting
single-value seed cone cannot contain any of these initial tuples. Every
author of that cone is therefore nonsequential in its graft with the echo
past. A deeply null-sealed single proposal preserves every remaining
sequential participant, so the finite Happy tests prove seed safety.

The argument uses the original exposure environment and budget function.
It does not assume constant or total correlation.
-/

namespace ModalDistribution.LowerBound.SeedReady.Startup

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedFiniteTest
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Event (V : Type) := (signature V).EventType
abbrev W (P V : Type) := World P (Event V)
abbrev H (P V : Type) := History P (Event V)

/-- Every proper proposal in a seed delivery's causal cone has the delivered
payload. The learner identifier need not equal that payload. -/
def Unary (F : H P V) : Prop :=
  ∀ d ∈ F.val, ∀ a u : V, d.event = .some ⟨.deliverSlow,[a,u]⟩ →
    ∀ s ∈ cone d, ∀ v : V, s.event = .some ⟨.propose,[v]⟩ → v = u

def atom (tag : Nat) : Event V := ⟨.vote (tag+2),[]⟩

def Fresh (F : H P V) (tag : Nat) : Prop :=
  ∀ w ∈ F.val, w.event ≠ .some (atom tag)

omit [Nonempty P] in
theorem freshTag_spec (F : H P V) : Fresh F (SeedReady.freshTag F) := by
  intro w hw label
  have bound := SeedReady.voteIndex_le (mem_toList.mpr hw)
  have index : SeedReady.voteIndex w = SeedReady.freshTag F + 2 := by
    unfold SeedReady.voteIndex
    rw [label]
    rfl
  rw [index] at bound
  simp only [SeedReady.freshTag] at bound
  omega

/-- The proposal author uses its initial proposal in place of an announcement,
so the initial layer has exactly one tuple at every participant. -/
def Present (K : H P V) (proposer : P) (v : V) (tag : Nat) : Prop :=
  (proposer,.some ⟨.propose,[v]⟩,.mk []) ∈ K.val ∧
    ∀ p, p ≠ proposer → (p,.some (atom tag),.mk []) ∈ K.val

omit [Nonempty P] in
private theorem no_author_of_initial_avoider
    {K D : H P V} {p : P} {z : W P V}
    (initial : z.time = .mk []) (author : z.place = p)
    (member : z ∈ K.val) (absent : z ∉ D.val)
    (seq : isSequential p (unionHist K D).val) :
    ∀ w ∈ D.val, w.place = p → False := by
  intro w hw same
  rcases seq w z (mem_unionHist.mpr (Or.inr hw))
      (mem_unionHist.mpr (Or.inl member)) same author with before | after | equal
  · change w ∈ z.time at before
    rw [initial] at before
    cases before
  · exact absent (D.time_subset hw z after)
  · exact absent (equal ▸ hw)

/-- A finite family of initial tuples excluding every conflicting seed cone
is enough for the seed-safety test. -/
theorem safe_of_initial_avoiders
    [DecidableEq P] [DecidableEq (W P V)]
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (checks : Checks F participants values learners T κ B)
    (K : H P V) {b v : V} (learner : b ∈ learners)
    (avoid : ∀ d (hd : d ∈ F.val) a u,
      d.event = .some ⟨.deliverSlow,[a,u]⟩ → v ≠ u → ∀ p,
        ∃ z ∈ K.val, z.place = p ∧ z.time = .mk [] ∧
          z ∉ (coneHist F d hd).val) : Safe F K T κ B b v := by
  intro d hd a u label
  dsimp only
  intro valid edge
  by_cases equal : v = u
  · exact equal
  let D := coneHist F d hd
  let r : P := Classical.ofNonempty
  let S : H P V := singleHist r (.some ⟨.propose,[v]⟩)
  let J : H P V := sealed F.val.toList S r participants
  have seqS (p : P) : isSequential p S.val := by
    intro x y hx hy _ _
    exact Or.inr (Or.inr ((mem_singleHist.mp hx).trans (mem_singleHist.mp hy).symm))
  have seqJ (p : P) : isSequential p J.val :=
    (sealed_sequential F.val.toList S r participants p).mpr (seqS p)
  have keep (p : P) : isSequential p (unionHist K D).val →
      isSequential p (unionHist J D).val := by
    intro seq
    obtain ⟨z,hz,author,initial,absent⟩ := avoid d hd a u label equal p
    have none := no_author_of_initial_avoider initial author hz absent seq
    apply isSequential_of_events_in (H' := J.val) _ (seqJ p)
    intro w hw same
    rcases mem_unionHist.mp hw with old | seed
    · exact old
    · exact (none w seed same).elim
  have envJ : Environment B T κ 0 (PaddedEcho.run T κ ∅ J) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun p _ => seqJ p)
  have seals : DeepSeals F.val.toList J Set.univ := by
    intro p _
    exact sealed_has_deep_seals F.val.toList S r participants p (allP p)
  have unique : ∀ s ∈ J.val, ∀ z : V,
      s.event = .some ⟨.propose,[z]⟩ → z = v := by
    intro s hs z proposal
    by_cases old : s ∈ S.val
    · obtain rfl := mem_singleHist.mp old
      have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj proposal)).symm
      simp at hs
      exact hs
    · have null := (sealed_new F.val.toList S r participants (allP r) hs old).2
      cases null.symm.trans proposal
  have proposed : ∃ s ∈ J.val, s.event = .some ⟨.propose,[v]⟩ :=
    ⟨_,sealed_subset F.val.toList S r participants _ (mem_singleHist.mpr rfl),rfl⟩
  obtain ⟨Q,hQ⟩ := (T b).nonempty
  have safeJ := happy_of_checks T κ B exposure stable F participants allP values allV
    learners checks J Set.univ seals learner envJ (fun p _ => seqJ p)
    ⟨Q,hQ,fun _ _ => trivial⟩ unique proposed
  have graftEnv : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist J D)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) keep
  apply safeJ d hd a u label graftEnv
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist J D)) p
    (unionHist J D).val b a
  rw [PaddedEcho.run_corr]
  apply ExposureProfileOrder.correlation_of_sequential_mono exposure stable
    participants allP valid keep p p
  have old := edge p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist K D)) p
    (unionHist K D).val b a at old
  simp only [PaddedEcho.run_corr] at old; exact old

/-- The depth-one startup layer makes every following echo seed-safe. This
also applies to changing exposure rows and heterogeneous learner budgets. -/
theorem safe_of_startup
    [DecidableEq P] [DecidableEq (W P V)]
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F : H P V) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (checks : Checks F participants values learners T κ B)
    (unary : Unary F) {tag : Nat} (fresh : Fresh F tag)
    (K : H P V) {b v : V} (learner : b ∈ learners) (proposer : P)
    (present : Present K proposer v tag) : Safe F K T κ B b v := by
  apply safe_of_initial_avoiders T κ B exposure stable F participants allP values allV
    learners checks K learner
  intro d hd a u label different p
  by_cases same : p = proposer
  · subst p
    refine ⟨(proposer,.some ⟨.propose,[v]⟩,.mk []),present.1,rfl,rfl,?_⟩
    intro member
    exact different (unary d hd a u label _ member v rfl)
  · refine ⟨(p,.some (atom tag),.mk []),present.2 p same,rfl,rfl,?_⟩
    intro member
    have seed : (p,.some (atom tag),.mk []) ∈ F.val := by
      rcases mem_coneHist.mp member with eq | before
      · exact eq ▸ hd
      · exact F.time_subset hd _ before
    exact fresh _ seed rfl

/-- info: 'ModalDistribution.LowerBound.SeedReady.Startup.safe_of_startup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safe_of_startup

end ModalDistribution.LowerBound.SeedReady.Startup
