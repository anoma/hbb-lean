import ModalDistribution.LowerBound.SeedSearch.SeedProvenance
import ModalDistribution.LowerBound.SeedSearch.SeedTargetEnumeration
import ModalDistribution.LowerBound.SeedSearch.SeedHistoryFinite

/-! # Extract finite seeds from arbitrary original protocols

One original honest target delivery is selected per finite target key. Their
cone union preserves the original protocol's local permissions. Correctness
forces the seed-input condition, so extraction adds no backward-rule premise.
-/

namespace ModalDistribution.LowerBound.SeedWitnessExtraction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis (Target Within)
open SeedTargetEnumeration (Key Eligible Witness target)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection (SeedPermissions)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def Source (Proto : Protocol (signature V) P (symbols 0).toBase)
    (cap : Nat) (key : Key P V) (d : W P V) : Prop :=
  ∃ M ∈ Proto.executions, Proto.env M ∧ d ∈ M.history.val ∧ Witness cap key d ∧
    ∀ w ∈ M.history.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → v = key.value

theorem source_of_within
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    {T : Topology (signature V) P} {cap : Nat} {key : Key P V}
    (eligible : Eligible T key) {M : Model (signature V) P}
    (execution : M ∈ Proto.executions) (valid : Proto.env M)
    (within : Within cap (target T key eligible) M) : ∃ d, Source Proto cap key d := by
  obtain ⟨_,_,unique,d,member,delivered,author,only,honest,after,depth⟩ := within
  obtain ⟨s,_,proposal,one⟩ := unique
  obtain ⟨t,before,v,label⟩ := after d (mem_cone.mpr (Or.inl rfl)) rfl
  have same : t = s := one t (M.history.time_subset member t before) v label
  subst t
  have inCone : ∀ w ∈ cone d, w ∈ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ member) (M.history.time_subset member w)
  refine ⟨d,M,execution,valid,member,?_,?_⟩
  · exact ⟨(ofEvent_iff.mp delivered).1,author,only,honest,after,depth,
      s,before,proposal,fun w hw u label => one w (inCone w hw) u label⟩
  · intro w hw u label
    have equal := one w hw u label
    subst w
    have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans proposal))
    simp at hs
    exact hs

theorem source_wellformed
    {Proto : Protocol (signature V) P (symbols 0).toBase} {cap : Nat} {key : Key P V} {d : W P V}
    (source : Source Proto cap key d) : isHereditarilyTransitive d.time := by
  obtain ⟨M,_,_,member,_⟩ := source
  exact M.history.time_hered member

theorem source_witness
    {Proto : Protocol (signature V) P (symbols 0).toBase} {cap : Nat} {key : Key P V} {d : W P V}
    (source : Source Proto cap key d) : Witness cap key d := by
  obtain ⟨_,_,_,_,witness,_⟩ := source
  exact witness

/-- Select exactly one source delivery per key. The source model may differ
between targets, as allowed by the original existential good-case objective. -/
theorem select_sources
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (cap : Nat) (keys : List (Key P V))
    (eligible : ∀ k ∈ keys, Eligible T k)
    (targets : ∀ k (member : k ∈ keys), ∃ M ∈ Proto.executions,
      Proto.env M ∧ Proto.fair M ∧ Within cap (target T k (eligible k member)) M) :
    ∃ seeds : List (W P V), seeds.length = keys.length ∧
      (∀ d ∈ seeds, ∃ k ∈ keys, Source Proto cap k d) ∧
      ∀ k ∈ keys, ∃ d ∈ seeds, Source Proto cap k d := by
  classical
  have available (entry : {k : Key P V // k ∈ keys}) : ∃ d, Source Proto cap entry.val d := by
    obtain ⟨M,execution,valid,_,within⟩ := targets entry.val entry.property
    exact source_of_within Proto (eligible entry.val entry.property) execution valid within
  let chosen := fun entry : {k : Key P V // k ∈ keys} => Classical.choose (available entry)
  let seeds := keys.attach.map chosen
  refine ⟨seeds,by simp [seeds],?_,?_⟩
  · intro d hd
    obtain ⟨entry,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨entry.val,entry.property,Classical.choose_spec (available entry)⟩
  · intro k hk
    let entry : {k : Key P V // k ∈ keys} := ⟨k,hk⟩
    exact ⟨chosen entry,List.mem_map.mpr ⟨entry,List.mem_attach ..,rfl⟩,
      Classical.choose_spec (available entry)⟩

theorem permissions_of_sources
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (environment : Proto.env = Environment B T κ 0)
    {cap : Nat} {keys : List (Key P V)} {seeds : List (W P V)} {F : H P V}
    (sources : ∀ d ∈ seeds, ∃ k ∈ keys, Source Proto cap k d)
    (cover : SeedHistoryFinite.Covers seeds F) : SeedPermissions Proto T κ F := by
  intro w hw A label
  obtain ⟨d,hd,member⟩ := (cover w).mp hw
  obtain ⟨_,_,M,execution,valid,dM,_,_⟩ := sources d hd
  have env : Environment B T κ 0 M := environment ▸ valid
  refine ⟨M,execution,env.2.1,env.2.2,?_⟩
  exact (mem_cone.mp member).elim (fun eq => eq ▸ dM) (M.history.time_subset dM w)

theorem input_of_sources
    (Proto : Protocol (signature V) P (symbols 0).toBase) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0) (total : ∀ p h a b, κ p h a b)
    (v u : V) (different : v ≠ u)
    {cap : Nat} {keys : List (Key P V)} (inLearners : ∀ k ∈ keys, k.learner ∈ learners)
    {seeds : List (W P V)} {F : H P V}
    (sources : ∀ d ∈ seeds, ∃ k ∈ keys, Source Proto cap k d)
    (cover : SeedHistoryFinite.Covers seeds F) : SeedReady.SeedInput F := by
  classical
  apply SeedProvenance.seedInput_of_cover
  intro t ht
  obtain ⟨d,hd,member⟩ := (cover t).mp ht
  obtain ⟨k,hk,M,execution,valid,dM,witness,unique⟩ := sources d hd
  have opposite : ∃ z, k.value ≠ z := by
    by_cases eq : k.value = v
    · exact ⟨u,eq ▸ different⟩
    · exact ⟨v,eq⟩
  obtain ⟨z,ne⟩ := opposite
  refine ⟨d,member,?_⟩
  exact SeedProvenance.target_cone_input Proto correct exposure stable environment total
    execution valid (inLearners k hk) ne unique dM witness.1 witness.2.2.2.1

variable [DecidableEq P] [DecidableEq V]

/-- Extract the complete finite seed package used by the optimizer search.
Every condition is derived from the original protocol and target witnesses. -/
theorem select_and_build
    (Proto : Protocol (signature V) P (symbols 0).toBase) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0) (total : ∀ p h a b, κ p h a b)
    (v u : V) (different : v ≠ u) (cap : Nat) (keys : List (Key P V))
    (eligible : ∀ k ∈ keys, Eligible T k) (inLearners : ∀ k ∈ keys, k.learner ∈ learners)
    (targets : ∀ k (member : k ∈ keys), ∃ M ∈ Proto.executions,
      Proto.env M ∧ Proto.fair M ∧ Within cap (target T k (eligible k member)) M) :
    ∃ seeds : List (W P V), seeds.length = keys.length ∧
      (∀ d ∈ seeds, isHereditarilyTransitive d.time) ∧
      (∀ d ∈ seeds, HonestCone d) ∧ (∀ d ∈ seeds, worldDepth d ≤ cap) ∧
      ∃ F : H P V, SeedHistoryFinite.build seeds = some F ∧
        SeedPermissions Proto T κ F ∧ SeedReady.SeedInput F ∧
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
    input_of_sources Proto correct exposure stable environment total v u different
      inLearners sources cover,?_⟩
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
    (environment : Proto.env = Environment B T κ 0) (total : ∀ p h a b, κ p h a b)
    (v u : V) (different : v ≠ u) (cap : Nat)
    (targets : ∀ x : Target T, x.learner ∈ learners → ∃ M ∈ Proto.executions,
      Proto.env M ∧ Proto.fair M ∧ Within cap x M) :
    ∃ seeds : List (W P V),
      seeds.length = (SeedTargetEnumeration.enumerate participants values learners bases).length ∧
      (∀ d ∈ seeds, isHereditarilyTransitive d.time) ∧
      (∀ d ∈ seeds, HonestCone d) ∧ (∀ d ∈ seeds, worldDepth d ≤ cap) ∧
      ∃ F : H P V, SeedHistoryFinite.build seeds = some F ∧
        SeedPermissions Proto T κ F ∧ SeedReady.SeedInput F ∧
        ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x := by
  let keys := SeedTargetEnumeration.enumerate participants values learners bases
  have eligible : ∀ k ∈ keys, Eligible T k :=
    fun _ member => SeedTargetEnumeration.enumerate_eligible T bases basis
      participants values learners member
  have inLearners : ∀ k ∈ keys, k.learner ∈ learners :=
    fun _ member => SeedTargetEnumeration.enumerate_learner participants values learners bases member
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    select_and_build Proto correct T κ B exposure stable environment total v u different
      cap keys eligible inLearners
      (fun k hk => targets (target T k (eligible k hk)) (inLearners k hk))
  refine ⟨seeds,count,formed,honest,depth,F,built,permissions,input,?_⟩
  intro x hx
  obtain ⟨k,hk,matching⟩ := SeedTargetEnumeration.enumerate_complete T bases basis
    participants allP values allV learners x hx
  exact SeedTargetEnumeration.target_eq matching (eligible k hk) ▸ serves k hk

/-- info: 'ModalDistribution.LowerBound.SeedWitnessExtraction.select_and_build' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_and_build

/-- info: 'ModalDistribution.LowerBound.SeedWitnessExtraction.select_all_targets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_all_targets

end ModalDistribution.LowerBound.SeedWitnessExtraction
