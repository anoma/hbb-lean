import ModalDistribution.LowerBound.SeedCompiler.SeedFamilySafety

/-! # Uniform depth seals for an arbitrary seed family

One numerical depth bound replaces enumeration of the seed tuples. The
construction appends finitely many null tuples, preserves the exact old
tuples and every sequentiality bit, and fixes compatibility with every
finite history whose tuples belong to the family.
-/

namespace ModalDistribution.LowerBound.SeedFamilySeals

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension (nullPad nullPad_subset nullPad_height nullPad_new nullPad_sequential)
open scoped Formula PreHistory

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

def DeepSeals (cap : Nat) (H : Hist P V) (Live : Set P) : Prop :=
  ∀ p ∈ Live, ∃ s ∈ H.val, s.place = p ∧ cap < worldDepth s

def sealed (cap : Nat) (H : Hist P V) (p : P) (participants : List P) : Hist P V :=
  ObservationClosure.layer (nullPad H p cap) participants

theorem deep_seals (cap : Nat) (H : Hist P V) (p : P) (participants : List P) :
    DeepSeals cap (sealed cap H p participants) (fun q => q ∈ participants) := by
  intro q member
  refine ⟨ObservationClosure.tick (nullPad H p cap) q,ObservationClosure.tick_mem member,rfl,?_⟩
  have bound := nullPad_height H p cap
  change cap < PreHistory.height (nullPad H p cap).val
  omega

theorem subset (cap : Nat) (H : Hist P V) (p : P) (participants : List P) :
    H.val ⊆ (sealed cap H p participants).val :=
  fun w member => ObservationClosure.subset_layer _ _ w (nullPad_subset H p cap w member)

theorem sequential (cap : Nat) (H : Hist P V) (p : P) (participants : List P) (q : P) :
    isSequential q (sealed cap H p participants).val ↔ isSequential q H.val :=
  ObservationClosure.sequential_layer_iff.trans (nullPad_sequential H p cap q)

theorem new_null (cap : Nat) (H : Hist P V) (p : P) (participants : List P)
    (author : p ∈ participants) {w : W P V}
    (member : w ∈ (sealed cap H p participants).val) (fresh : w ∉ H.val) :
    w.place ∈ participants ∧ w.event = † := by
  rcases ObservationClosure.mem_layer.mp member with ⟨q,listed,rfl⟩ | prior
  · exact ⟨listed,rfl⟩
  · obtain ⟨same,null⟩ := nullPad_new H p cap prior fresh
    exact ⟨same ▸ author,null⟩

theorem seed_before_seal (family : SeedFamily P V) {cap : Nat}
    (bound : family.Bounded cap) {H : Hist P V} {Live : Set P}
    (seals : DeepSeals cap H Live) (C : Hist P V)
    (within : ∀ w ∈ C.val, family.member w) :
    ExposureSeedExtension.DeepSeals C.val.toList H Live := by
  intro p live
  obtain ⟨s,member,author,deep⟩ := seals p live
  refine ⟨s,member,author,?_⟩
  intro w listed
  exact Nat.lt_of_le_of_lt (bound w (within w (mem_toList.mp listed))) deep

theorem outside_of_deep_past (family : SeedFamily P V) {cap : Nat}
    (bound : family.Bounded cap) {s w : W P V} (before : s ≪ w)
    (deep : cap < worldDepth s) : ¬ family.member w := by
  intro member
  have smaller := worldDepth_lt_of_accessible before
  have shallow := bound w member
  omega

theorem graft_sequential_iff (family : SeedFamily P V) {cap : Nat}
    (bound : family.Bounded cap) {H J C : Hist P V} {Live : Set P}
    (seals : DeepSeals cap H Live) (within : ∀ w ∈ C.val, family.member w)
    (sub : H.val ⊆ J.val) (newOnly : ∀ w ∈ J.val, w ∉ H.val → w.place ∈ Live)
    (liveSequential : ∀ p ∈ Live, isSequential p J.val) (p : P) :
    isSequential p (unionHist H C).val ↔ isSequential p (unionHist J C).val :=
  ExposureSeedExtension.graft_sequential_iff (seed_before_seal family bound seals C within)
    (fun _ member => mem_toList.mpr member) sub newOnly liveSequential p

theorem graft_correlation_eq (family : SeedFamily P V) {cap : Nat}
    (bound : family.Bounded cap) {H J C : Hist P V} {Live : Set P}
    {κ : Correlation (signature V) P} (exposure : ExposureBased κ)
    (seals : DeepSeals cap H Live) (within : ∀ w ∈ C.val, family.member w)
    (sub : H.val ⊆ J.val) (newOnly : ∀ w ∈ J.val, w ∉ H.val → w.place ∈ Live)
    (liveSequential : ∀ p ∈ Live, isSequential p J.val) (p : P) :
    κ p (unionHist H C).val = κ p (unionHist J C).val :=
  exposure p _ _ (graft_sequential_iff family bound seals within sub newOnly liveSequential)

variable [Nonempty P]

theorem graft_environment_iff (family : SeedFamily P V) {cap : Nat}
    (bound : family.Bounded cap) {H J C : Hist P V} {Live : Set P}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (seals : DeepSeals cap H Live) (within : ∀ w ∈ C.val, family.member w)
    (sub : H.val ⊆ J.val) (newOnly : ∀ w ∈ J.val, w ∉ H.val → w.place ∈ Live)
    (liveSequential : ∀ p ∈ Live, isSequential p J.val) (marks : Set P) :
    Environment B T κ 0 (PaddedEcho.run T κ marks (unionHist H C)) ↔
      Environment B T κ 0 (PaddedEcho.run T κ marks (unionHist J C)) :=
  ExposureSeedExtension.graft_environment_iff exposure stable (seed_before_seal family bound seals C within)
    (fun _ member => mem_toList.mpr member) sub newOnly liveSequential marks

theorem execution (Proto : Protocol (signature V) P (symbols 0).toBase)
    {M : Model (signature V) P} (old : M ∈ Proto.executions)
    (cap : Nat) (p : P) (participants : List P) (author : p ∈ participants)
    (Live : Set P) :
    PaddedEcho.run M.learner (corrOf (symbols 0).toBase M) Live
      (sealed cap M.history p participants) ∈ Proto.executions := by
  apply Proto.local_closure
  intro w member E label
  have prior : w ∈ M.history.val := by
    apply Classical.byContradiction
    intro fresh
    have null := (new_null cap M.history p participants author member fresh).2
    cases null.symm.trans label
  exact ⟨M,old,rfl,(PaddedEcho.run_corr ..).symm,prior⟩

/-- info: 'ModalDistribution.LowerBound.SeedFamilySeals.graft_environment_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graft_environment_iff

end ModalDistribution.LowerBound.SeedFamilySeals
