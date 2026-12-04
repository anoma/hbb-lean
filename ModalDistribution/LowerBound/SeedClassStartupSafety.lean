import ModalDistribution.LowerBound.SeedClassRules
import ModalDistribution.LowerBound.SeedStartupSafety

/-! # Startup safety for seed decisions in protected fixed classes

Unrelated seed deliveries require no proposal provenance. In a conflicting
safety graft, the actual correlation edge identifies a protected class, so
class-local unary provenance is sufficient for the fresh initial-announcement
argument. Empty rows satisfy the safety test vacuously.
-/

namespace ModalDistribution.LowerBound.SeedClass.Startup

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedFiniteTest
open SeedReady.Startup (atom Present)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def Unary (F : H P V) (learners : Set V) (code : Code V) : Prop :=
  ∀ d ∈ F.val, ∀ a u : V, d.event = .some ⟨.deliverSlow,[a,u]⟩ →
    (∃ b ∈ learners, code.Related a b) →
    ∀ s ∈ cone d, ∀ v : V, s.event = .some ⟨.propose,[v]⟩ → v = u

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
    (code : Code V) (rows : FixedRows T κ B code)
    (K : H P V) {b v : V} (learner : b ∈ learners)
    (avoid : ∀ d (hd : d ∈ F.val) a u,
      d.event = .some ⟨.deliverSlow,[a,u]⟩ → v ≠ u → code.Related b a → ∀ p,
        ∃ z ∈ K.val, z.place = p ∧ z.time = .mk [] ∧
          z ∉ (coneHist F d hd).val) : Safe F K T κ B b v := by
  intro d hd a u label
  dsimp only
  intro valid edge
  by_cases equal : v = u
  · exact equal
  have related : code.Related b a := by
    let observer : P := Classical.ofNonempty
    apply (rows _ valid observer b a).mp
    have old := edge observer
    change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist K (coneHist F d hd)))
      observer (unionHist K (coneHist F d hd)).val b a at old
    simp only [PaddedEcho.run_corr] at old; exact old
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
    obtain ⟨z,hz,author,initial,absent⟩ := avoid d hd a u label equal related p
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
    (code : Code V) (rows : FixedRows T κ B code)
    (unary : Unary F (fun a => a ∈ learners) code) {tag : Nat} (fresh : SeedReady.Startup.Fresh F tag)
    (K : H P V) {b v : V} (learner : b ∈ learners) (proposer : P)
    (present : Present K proposer v tag) : Safe F K T κ B b v := by
  apply safe_of_initial_avoiders T κ B exposure stable F participants allP values allV
    learners checks code rows K learner
  intro d hd a u label different related p
  by_cases same : p = proposer
  · subst p
    refine ⟨(proposer,.some ⟨.propose,[v]⟩,.mk []),present.1,rfl,rfl,?_⟩
    intro member
    exact different (unary d hd a u label ⟨b,learner,code.related_symm related⟩ _ member v rfl)
  · refine ⟨(p,.some (atom tag),.mk []),present.2 p same,rfl,rfl,?_⟩
    intro member
    have seed : (p,.some (atom tag),.mk []) ∈ F.val := by
      rcases mem_coneHist.mp member with eq | before
      · exact eq ▸ hd
      · exact F.time_subset hd _ before
    exact fresh _ seed rfl


/-- info: 'ModalDistribution.LowerBound.SeedClass.Startup.safe_of_startup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safe_of_startup

end ModalDistribution.LowerBound.SeedClass.Startup
