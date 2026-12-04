import ModalDistribution.LowerBound.SeedClassProvenance

/-! # Original target witnesses yield finite class-compiler parameters -/

namespace ModalDistribution.LowerBound.SeedClassWitnessExtraction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis (Target Within)
open SeedTargetEnumeration (Key Eligible Witness target)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection (SeedPermissions)
open SeedWitnessExtraction (W H select_sources source_wellformed source_witness permissions_of_sources)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- Extract the complete finite seed package used by the optimizer search.
Every condition is derived from the original protocol and target witnesses. -/
theorem select_and_build
    (Proto : Protocol (signature V) P (symbols 0).toBase) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0)
    (code : SeedClass.Code V) (rows : SeedClass.FixedRows T κ B code)
    (v u : V) (different : v ≠ u) (cap : Nat) (keys : List (Key P V))
    (eligible : ∀ k ∈ keys, Eligible T k)
    (targets : ∀ k (member : k ∈ keys), ∃ M ∈ Proto.executions,
      Proto.env M ∧ Proto.fair M ∧ Within cap (target T k (eligible k member)) M) :
    ∃ seeds : List (W P V), seeds.length = keys.length ∧
      (∀ d ∈ seeds, isHereditarilyTransitive d.time) ∧
      (∀ d ∈ seeds, HonestCone d) ∧ (∀ d ∈ seeds, worldDepth d ≤ cap) ∧
      ∃ F : H P V, SeedHistoryFinite.build seeds = some F ∧
        SeedPermissions Proto T κ F ∧ SeedClass.SeedInput F learners code ∧
        ∀ k (member : k ∈ keys), SeedReady.SeedTarget F cap (target T k (eligible k member)) := by
  obtain ⟨seeds,count,sources,serves⟩ := select_sources Proto T cap keys eligible targets
  have formed : ∀ d ∈ seeds, isHereditarilyTransitive d.time := by
    intro d hd
    obtain ⟨_,_,source⟩ := sources d hd
    exact source_wellformed source
  obtain ⟨F,built⟩ := SeedHistoryFinite.build_complete seeds formed
  have cover := (SeedHistoryFinite.build_sound built).1
  refine ⟨seeds,count,formed,?_,?_,F,built,
    permissions_of_sources Proto environment sources cover,
    SeedClassProvenance.input_of_sources Proto correct rows exposure stable environment v u different
      sources cover,?_⟩
  · intro d hd
    obtain ⟨_,_,source⟩ := sources d hd
    exact (source_witness source).2.2.2.1
  · intro d hd
    obtain ⟨_,_,source⟩ := sources d hd
    exact (source_witness source).2.2.2.2.2.1
  · intro k hk
    obtain ⟨d,hd,source⟩ := serves k hk
    exact ⟨d,SeedHistoryFinite.seed_mem cover hd,source_witness source⟩

/-- The canonical finite key family extracts witnesses for every original
protected target, including every quorum superset and designated deliverer. -/
theorem select_all_targets
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ z, z ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : ExposureProfileEnvironment.QuorumBasis T bases)
    (correct : HBB4.Local.CorrectOn Proto (fun a => a ∈ learners))
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0)
    (code : SeedClass.Code V) (rows : SeedClass.FixedRows T κ B code)
    (v u : V) (different : v ≠ u) (cap : Nat)
    (targets : ∀ x : Target T, x.learner ∈ learners → ∃ M ∈ Proto.executions,
      Proto.env M ∧ Proto.fair M ∧ Within cap x M) :
    ∃ seeds : List (W P V),
      seeds.length = (SeedTargetEnumeration.enumerate participants values learners bases).length ∧
      (∀ d ∈ seeds, isHereditarilyTransitive d.time) ∧
      (∀ d ∈ seeds, HonestCone d) ∧ (∀ d ∈ seeds, worldDepth d ≤ cap) ∧
      ∃ F : H P V, SeedHistoryFinite.build seeds = some F ∧
        SeedPermissions Proto T κ F ∧ SeedClass.SeedInput F (fun a => a ∈ learners) code ∧
        ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x := by
  let keys := SeedTargetEnumeration.enumerate participants values learners bases
  have eligible : ∀ k ∈ keys, Eligible T k :=
    fun _ member => SeedTargetEnumeration.enumerate_eligible T bases basis
      participants values learners member
  have inLearners : ∀ k ∈ keys, k.learner ∈ learners :=
    fun _ member => SeedTargetEnumeration.enumerate_learner participants values learners bases member
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    select_and_build Proto correct T κ B exposure stable environment code rows v u different
      cap keys eligible
      (fun k hk => targets (target T k (eligible k hk)) (inLearners k hk))
  refine ⟨seeds,count,formed,honest,depth,F,built,permissions,input,?_⟩
  intro x hx
  obtain ⟨k,hk,matching⟩ := SeedTargetEnumeration.enumerate_complete T bases basis
    participants allP values allV learners x hx
  exact SeedTargetEnumeration.target_eq matching (eligible k hk) ▸ serves k hk

/-- info: 'ModalDistribution.LowerBound.SeedClassWitnessExtraction.select_and_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_and_build

/-- info: 'ModalDistribution.LowerBound.SeedClassWitnessExtraction.select_all_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_all_targets

end ModalDistribution.LowerBound.SeedClassWitnessExtraction
