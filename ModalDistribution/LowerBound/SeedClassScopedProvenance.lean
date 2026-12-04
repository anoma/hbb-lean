import ModalDistribution.LowerBound.SeedClassScopedRows
import ModalDistribution.LowerBound.SeedClassProvenance

/-! # Proposal provenance needs only sound coded edges

The original protocol need not have fixed rows at uncoded learners. A coded
edge to a protected learner suffices for the all-live completion argument.
-/

namespace ModalDistribution.LowerBound.SeedClassScopedProvenance

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedProvenance (Event Base)
open SeedClassProvenance (proposal_exists value_of_unique_proposal)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem target_cone_input
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {code : SeedClass.Code V} (rows : SeedClass.SoundRows T κ B code)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0)
    (v₀ v₁ : V) (different : v₀ ≠ v₁)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions) (valid : Proto.env M)
    {v : V} (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose,[z]⟩ → z = v)
    {d : World P (Event V)} (member : d ∈ M.history.val) (honest : HonestCone d) :
    ∀ t ∈ cone d, ∀ a u, t.event = .some ⟨.deliverSlow,[a,u]⟩ →
      (∃ b ∈ learners, code.Related a b) → PaddedEcho.Proposed t.time u := by
  classical
  have admitted : Environment B T κ 0 M := environment ▸ valid
  let C := coneHist M.history d member
  intro t ht a u label relevant
  obtain ⟨b,inLearners,related⟩ := relevant
  have tM : t ∈ M.history.val :=
    (mem_cone.mp ht).elim (fun eq => eq ▸ member) (M.history.time_subset member t)
  have honestT : HonestCone t := by
    intro p
    apply isSequential_of_events_in (H' := C.val) _ (honest p)
    intro s hs _
    exact (mem_cone.mp hs).elim (fun eq => eq ▸ ht) (C.time_subset ht s)
  have envHonest (N : Model (signature V) P) (topology : N.learner = T)
      (correlation : corrOf (Base V) N = κ) (seq : ∀ p, isSequential p N.history.val) : Proto.env N :=
    environment ▸ ExposureProfileEnvironment.environment_of_sequential_mono exposure stable admitted
      topology correlation (fun p _ => seq p)
  have edge (N : Model (signature V) P) (env : Proto.env N) (p : P) :
      Correlated N (symbols 0).correlationSymb (finalWorld N p) a b := by
    have validN : Environment B T κ 0 N := environment ▸ env
    change corrOf (Base V) N p N.history.val a b
    rw [validN.2.2]
    exact rows N validN p a b related
  have opposite : ∃ z, u ≠ z := by
    by_cases eq : u = v₀
    · exact ⟨v₁,eq ▸ different⟩
    · exact ⟨v₀,eq⟩
  obtain ⟨other,ne⟩ := opposite
  obtain ⟨z,s,st,sl⟩ := proposal_exists Proto correct T κ envHonest edge inLearners ne
    execution admitted.2.1 admitted.2.2 tM label honestT
  have zv := unique s (M.history.time_subset tM s st) z sl
  have proposed : PaddedEcho.Proposed t.time v := ⟨s,st,zv ▸ sl⟩
  have same : u = v := value_of_unique_proposal Proto correct T κ envHonest edge inLearners
    execution admitted.2.1 admitted.2.2 tM label honestT
    (fun w hw z label => unique w
      ((mem_cone.mp hw).elim (fun eq => eq ▸ tM) (M.history.time_subset tM w)) z label)
    proposed
  exact same ▸ proposed

theorem input_of_sources
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {code : SeedClass.Code V} (rows : SeedClass.SoundRows T κ B code)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0)
    (v₀ v₁ : V) (different : v₀ ≠ v₁)
    {cap : Nat} {keys : List (SeedTargetEnumeration.Key P V)}
    {seeds : List (World P (Event V))} {F : History P (Event V)}
    (sources : ∀ d ∈ seeds, ∃ k ∈ keys, SeedWitnessExtraction.Source Proto cap k d)
    (cover : SeedHistoryFinite.Covers seeds F) : SeedClass.SeedInput F learners code := by
  intro t ht a u label relevant
  obtain ⟨d,hd,member⟩ := (cover t).mp ht
  obtain ⟨_,_,M,execution,valid,dM,witness,unique⟩ := sources d hd
  exact target_cone_input Proto correct rows exposure stable environment v₀ v₁ different
    execution valid unique dM witness.2.2.2.1 t member a u label relevant

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedProvenance.target_cone_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_cone_input

end ModalDistribution.LowerBound.SeedClassScopedProvenance
