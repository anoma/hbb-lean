import ModalDistribution.LowerBound.SeedCompiler.SeedFamily
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedSafety

/-! # Exact seed safety for arbitrary hereditary seed families

The safety test quantifies over exact permitted seed tuples. It is equivalent
to the original finite-history safety test on every finite hereditary slice.
No finiteness of the payload type or of the seed family is assumed.
-/

namespace ModalDistribution.LowerBound.SeedFamilySafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

def Safe (family : SeedFamily P V) (H : Hist P V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (a v : V) : Prop :=
  ∀ d (member : family.member d) b u, d.event = .some ⟨.deliverSlow,[b,u]⟩ →
    let M := PaddedEcho.run T κ ∅ (unionHist H (family.cone d member))
    Environment B T κ 0 M →
    (∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b) → v = u

theorem safe_iff_slices (family : SeedFamily P V) (H : Hist P V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (a v : V) :
    Safe family H T κ B a v ↔
      ∀ F : Hist P V, (∀ w ∈ F.val, family.member w) → ExposureSeedSafety.Safe F H T κ B a v := by
  constructor
  · intro safe F within d member b u label
    have result := safe d (within d member) b u label
    rw [family.cone_eq (within d member) F member] at result
    exact result
  · intro slices d member b u label
    have result := slices (family.cone d member)
      (fun _ present => family.cone_members present) d (family.root_mem member) b u label
    rw [← family.cone_eq member (family.cone d member) (family.root_mem member)] at result
    exact result

theorem ofHistory_iff (F H : Hist P V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (a v : V) :
    Safe (SeedFamily.ofHistory F) H T κ B a v ↔ ExposureSeedSafety.Safe F H T κ B a v := by
  constructor
  · intro safe
    exact (safe_iff_slices (SeedFamily.ofHistory F) H T κ B a v).mp safe F (fun _ member => member)
  · intro safe d member b u label
    have result := safe d member b u label
    rw [← (SeedFamily.ofHistory F).cone_eq member F member] at result
    exact result

theorem safe_mono {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {family : SeedFamily P V} {H J : Hist P V} (sub : H.val ⊆ J.val)
    {a v : V} (safe : Safe family H T κ B a v) : Safe family J T κ B a v := by
  apply (safe_iff_slices family J T κ B a v).mpr
  intro F within
  exact ExposureSeedSafety.safe_mono exposure stable participants allP sub
    ((safe_iff_slices family H T κ B a v).mp safe F within)

theorem safe_agrees_with_seed
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {family : SeedFamily P V} {H J : Hist P V} (sub : H.val ⊆ J.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ J))
    {a b v u : V} (safe : Safe family H T κ B a v)
    (edge : ∀ p, κ p J.val a b)
    {d : W P V} (seed : family.member d) (present : d ∈ J.val)
    (label : d.event = .some ⟨.deliverSlow,[b,u]⟩) : v = u := by
  have finiteSafe := (safe_iff_slices family H T κ B a v).mp safe (family.cone d seed)
    (fun _ member => family.cone_members member)
  exact ExposureSeedSafety.safe_agrees_with_seed exposure stable participants allP sub valid
    finiteSafe edge (family.root_mem seed) present label

theorem safe_ofHistories_iff {I : Type} (histories : I → Hist P V) (H : Hist P V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (a v : V) :
    Safe (SeedFamily.ofHistories histories) H T κ B a v ↔
      ∀ i, ExposureSeedSafety.Safe (histories i) H T κ B a v := by
  constructor
  · intro safe i
    exact (safe_iff_slices (SeedFamily.ofHistories histories) H T κ B a v).mp safe
      (histories i) (fun _ member => ⟨i,member⟩)
  · intro each d member b u label
    obtain ⟨i,inside⟩ := member
    have result := each i d inside b u label
    rw [← (SeedFamily.ofHistories histories).cone_eq ⟨i,inside⟩ (histories i) inside] at result
    exact result

/-- info: 'ModalDistribution.LowerBound.SeedFamilySafety.safe_agrees_with_seed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safe_agrees_with_seed

end ModalDistribution.LowerBound.SeedFamilySafety
