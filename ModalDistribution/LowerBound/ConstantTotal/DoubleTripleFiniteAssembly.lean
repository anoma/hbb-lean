import ModalDistribution.LowerBound.ConstantTotal.DoubleTripleSeedConstruction
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum

/-! # Finite assembly of all depth-three target seeds

Each original finite target is represented by an enumerated quorum key.
Unions preserve literal seed certificates, clean labels, and every selected
witness. The existing checked continuation compiler therefore applies to one
finite history serving all targets simultaneously.
-/

namespace ModalDistribution.LowerBound.DoubleTripleFiniteAssembly

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DoubleTripleSeedSafety (Shaped T DoubleTriple)
open ExposureProfileEnvironment (QuorumBasis)
open TopologyDepth.Synthesis (Target Within)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

abbrev H (P V : Type) := History P (signature V).EventType
abbrev K (P V : Type) := SeedTargetEnumeration.Key P V

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem seedTarget_mono {F G : H P V} (within : F.val ⊆ G.val)
    {T : Topology (signature V) P} {cap : Nat} {x : Target T}
    (target : SeedReady.SeedTarget F cap x) : SeedReady.SeedTarget G cap x := by
  obtain ⟨d,hd,rest⟩ := target
  exact ⟨d,within d hd,rest⟩

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem shaped_union (L : Semifilter P) {F G : H P V}
    (left : Shaped L F) (right : Shaped L G) : Shaped L (unionHist F G) := by
  intro d hd a v label
  exact (mem_unionHist.mp hd).elim (fun h => left d h a v label) (fun h => right d h a v label)

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem clean_union {F G : H P V} (left : SeedReady.Fast.Clean F)
    (right : SeedReady.Fast.Clean G) : SeedReady.Fast.Clean (unionHist F G) := by
  intro w hw
  exact (mem_unionHist.mp hw).elim (left w) (right w)

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem unary_union {F G : H P V} (left : SeedReady.Startup.Unary F)
    (right : SeedReady.Startup.Unary G) : SeedReady.Startup.Unary (unionHist F G) := by
  intro d hd a v label
  exact (mem_unionHist.mp hd).elim (fun h => left d h a v label) (fun h => right d h a v label)

/-- Choose the first quorum member different from the designated deliverer.
The default is used only on ineligible keys, which the enumeration excludes. -/
def chosenProposer (k : K P V) : P :=
  (k.quorum.find? fun p => decide (p ≠ k.deliverer)).getD k.deliverer

omit [Nonempty P] [DecidableEq V] in
theorem chosenProposer_spec (L : Semifilter P) (k : K P V)
    (eligible : SeedTargetEnumeration.Eligible (T L) k) :
    chosenProposer k ∈ k.quorum ∧ chosenProposer k ≠ k.deliverer := by
  cases found : k.quorum.find? (fun p => decide (p ≠ k.deliverer)) with
  | none =>
    obtain ⟨p,member,different⟩ := eligible.2.2
    have missing := (List.find?_eq_none.mp found) p member
    exact (missing (decide_eq_true different)).elim
  | some p =>
    simp only [chosenProposer,found,Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some found,
      of_decide_eq_true (List.find?_some (p := fun x : P => decide (x ≠ k.deliverer)) found)⟩

/-- A fully computed honest prefix for a target key. -/
def keyHistory (k : K P V) : H P V :=
  DoubleTripleSeedConstruction.history k.quorum (chosenProposer k) k.deliverer k.learner k.value

/-- Literal union of all computed prefixes. -/
def historyFromKeys : List (K P V) → H P V
  | [] => emptyHist
  | k :: ks => unionHist (keyHistory k) (historyFromKeys ks)

/-- The direct executable seed constructor; no search over arbitrary histories
or choice of a witness protocol occurs in this definition. -/
def seedHistory (participants : List P) (values learners : List V)
    (bases : V → List (List P)) : H P V :=
  historyFromKeys (SeedTargetEnumeration.enumerate participants values learners bases)

omit [Nonempty P] [DecidableEq V] in
theorem keyHistory_conditions (L : Semifilter P) (k : K P V)
    (eligible : SeedTargetEnumeration.Eligible (T L) k) :
    Shaped L (keyHistory k) ∧ SeedReady.Fast.Clean (keyHistory k) ∧
      SeedReady.Startup.Unary (keyHistory k) ∧
      SeedReady.SeedTarget (keyHistory k) 3 (SeedTargetEnumeration.target (T L) k eligible) := by
  obtain ⟨member,different⟩ := chosenProposer_spec L k eligible
  refine ⟨DoubleTripleSeedConstruction.shaped L k.quorum (chosenProposer k) k.deliverer
      k.learner k.value eligible.1 member different,
    DoubleTripleSeedConstruction.clean k.quorum (chosenProposer k) k.deliverer k.learner k.value,
    DoubleTripleSeedConstruction.unary k.quorum (chosenProposer k) k.deliverer k.learner k.value,
    DoubleTripleSeedConstruction.delivery k.quorum (chosenProposer k) k.deliverer k.learner k.value,
    DoubleTripleSeedConstruction.delivery_mem ..,?_⟩
  exact DoubleTripleSeedConstruction.witness k.quorum (chosenProposer k) k.deliverer k.learner k.value
    member eligible.2.1 different

omit [Nonempty P] [DecidableEq V] in
theorem historyFromKeys_conditions (L : Semifilter P) (keys : List (K P V))
    (eligible : ∀ k ∈ keys, SeedTargetEnumeration.Eligible (T L) k) :
    Shaped L (historyFromKeys keys) ∧ SeedReady.Fast.Clean (historyFromKeys keys) ∧
      SeedReady.Startup.Unary (historyFromKeys keys) ∧
      ∀ k ∈ keys, ∀ hk : SeedTargetEnumeration.Eligible (T L) k,
        SeedReady.SeedTarget (historyFromKeys keys) 3 (SeedTargetEnumeration.target (T L) k hk) := by
  induction keys with
  | nil =>
    refine ⟨?_,?_,?_,?_⟩
    · intro d hd; exact (mem_emptyHist d hd).elim
    · intro d hd; exact (mem_emptyHist d hd).elim
    · intro d hd; exact (mem_emptyHist d hd).elim
    · intro k hk; cases hk
  | cons k keys ih =>
    obtain ⟨shapeF,cleanF,unaryF,serveF⟩ := ih (fun j hj => eligible j (List.mem_cons_of_mem k hj))
    obtain ⟨shapeG,cleanG,unaryG,serveG⟩ := keyHistory_conditions L k (eligible k (List.mem_cons_self ..))
    refine ⟨shaped_union L shapeG shapeF,clean_union cleanG cleanF,unary_union unaryG unaryF,?_⟩
    intro j hj hjGood
    rcases List.mem_cons.mp hj with rfl | rest
    · exact seedTarget_mono (fun w hw => mem_unionHist.mpr (Or.inl hw)) serveG
    · exact seedTarget_mono (fun w hw => mem_unionHist.mpr (Or.inr hw)) (serveF j rest hjGood)

omit [Nonempty P] [DecidableEq V] in
/-- All compiler obligations for the actual computed seed history. -/
theorem seedHistory_conditions (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases) :
    let F := seedHistory participants values learners bases
    Shaped L F ∧ SeedReady.Fast.Clean F ∧ SeedReady.Startup.Unary F ∧
      ∀ x : Target (T L), x.learner ∈ learners → SeedReady.SeedTarget F 3 x := by
  let keys := SeedTargetEnumeration.enumerate participants values learners bases
  obtain ⟨shape,clean,unary,coverage⟩ := historyFromKeys_conditions L keys
    (fun k hk => SeedTargetEnumeration.enumerate_eligible (T L) bases basis
      participants values learners hk)
  refine ⟨shape,clean,unary,?_⟩
  intro x hx
  obtain ⟨k,hk,matching⟩ := SeedTargetEnumeration.enumerate_complete (T L) bases basis
    participants allP values allV learners x hx
  have good := SeedTargetEnumeration.matches_eligible matching
  have covered := coverage k hk good
  rwa [SeedTargetEnumeration.target_eq matching good] at covered

omit [Nonempty P] [DecidableEq V] in
/-- The concrete three-layer prefix realizes every eligible finite key. -/
theorem one_key (L : Semifilter P) (k : K P V)
    (eligible : SeedTargetEnumeration.Eligible (T L) k) :
    ∃ F : H P V, Shaped L F ∧ SeedReady.Fast.Clean F ∧ SeedReady.Startup.Unary F ∧
      SeedReady.SeedTarget F 3 (SeedTargetEnumeration.target (T L) k eligible) := by
  obtain ⟨p,member,different⟩ := eligible.2.2
  let F := DoubleTripleSeedConstruction.history k.quorum p k.deliverer k.learner k.value
  let d := DoubleTripleSeedConstruction.delivery k.quorum p k.deliverer k.learner k.value
  refine ⟨F,DoubleTripleSeedConstruction.shaped L k.quorum p k.deliverer k.learner k.value
      eligible.1 member different,
    DoubleTripleSeedConstruction.clean k.quorum p k.deliverer k.learner k.value,
    DoubleTripleSeedConstruction.unary k.quorum p k.deliverer k.learner k.value,d,?_,?_⟩
  · exact DoubleTripleSeedConstruction.delivery_mem k.quorum p k.deliverer k.learner k.value
  · exact DoubleTripleSeedConstruction.witness k.quorum p k.deliverer k.learner k.value
      member eligible.2.1 different

omit [Nonempty P] [DecidableEq V] in
/-- A finite family of eligible target keys is served by one finite clean seed
history. All auxiliary commitments retain their literal causal histories. -/
theorem assemble_keys (L : Semifilter P) (keys : List (K P V))
    (eligible : ∀ k ∈ keys, SeedTargetEnumeration.Eligible (T L) k) :
    ∃ F : H P V, Shaped L F ∧ SeedReady.Fast.Clean F ∧ SeedReady.Startup.Unary F ∧
      ∀ k ∈ keys, ∀ hk : SeedTargetEnumeration.Eligible (T L) k,
        SeedReady.SeedTarget F 3 (SeedTargetEnumeration.target (T L) k hk) := by
  induction keys with
  | nil =>
    refine ⟨emptyHist,?_,?_,?_,?_⟩
    · intro d hd; exact (mem_emptyHist d hd).elim
    · intro d hd; exact (mem_emptyHist d hd).elim
    · intro d hd; exact (mem_emptyHist d hd).elim
    · intro k hk; cases hk
  | cons k keys ih =>
    obtain ⟨F,shapeF,cleanF,unaryF,serveF⟩ := ih (fun j hj => eligible j (List.mem_cons_of_mem k hj))
    obtain ⟨G,shapeG,cleanG,unaryG,serveG⟩ := one_key L k (eligible k (List.mem_cons_self ..))
    refine ⟨unionHist G F,shaped_union L shapeG shapeF,clean_union cleanG cleanF,
      unary_union unaryG unaryF,?_⟩
    intro j hj hjGood
    rcases List.mem_cons.mp hj with rfl | rest
    · exact seedTarget_mono (fun w hw => mem_unionHist.mpr (Or.inl hw)) serveG
    · exact seedTarget_mono (fun w hw => mem_unionHist.mpr (Or.inr hw)) (serveF j rest hjGood)

omit [Nonempty P] [DecidableEq V] in
/-- Enumerating all quorum masks, not merely minimal quorums, preserves the
original all-target convention including every designated delivery author. -/
theorem finite_assembly (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases) :
    ∃ F : H P V, Shaped L F ∧ SeedReady.Fast.Clean F ∧ SeedReady.Startup.Unary F ∧
      ∀ x : Target (T L), x.learner ∈ learners → SeedReady.SeedTarget F 3 x := by
  exact ⟨seedHistory participants values learners bases,
    seedHistory_conditions L participants allP values allV learners bases basis⟩

/-- One original correct hiding-completable protocol serves every target
within depth three and retains all five original fast contracts. -/
theorem compile (L : Semifilter P) (triple : DoubleTriple L) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B (T L) κTop 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target (T L), x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 3 x M := by
  letI : DecidableEq (World P (signature V).EventType) :=
    ExposureSeedFiniteTest.Executable.worldDecidableEq
  obtain ⟨F,shape,clean,_,coverage⟩ := finite_assembly L participants allP values allV learners bases basis
  apply SeedReady.Fast.compile F (T L) κTop B participants allP values allV learners anchor
    (fun _ _ _ _ => rfl) stable (fun _ _ _ _ => trivial)
    (DoubleTripleSeedSafety.checks L triple B F shape participants values learners)
    clean (DoubleTripleSeedSafety.seed_input L F shape)
    (DoubleTripleSeedSafety.seed_agreement L B F shape) nonempty 3 coverage

/-- Slow feasibility for the original protected optimization objective. -/
theorem realizable (L : Semifilter P) (triple : DoubleTriple L) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    SeedProtectedOptimum.RealizableOn (T L) (Environment B (T L) κTop 0) learners 3 := by
  obtain ⟨Proto,correct,hide,_,env,network,coverage⟩ := compile L triple B participants allP
    values allV learners anchor bases basis stable nonempty
  exact ⟨Proto,correct,hide,env,network,coverage⟩

/-- A small execution check of the direct constructor: two participants,
two payloads, one protected learner, and the full pair quorum. -/
private def exampleSeeds : H (Fin 2) Bool :=
  seedHistory [0,1] [false,true] [false] (fun _ => [[0,1]])

#guard exampleSeeds.val.toList.length == 16

/-- info: 'ModalDistribution.LowerBound.DoubleTripleFiniteAssembly.realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable

end ModalDistribution.LowerBound.DoubleTripleFiniteAssembly
