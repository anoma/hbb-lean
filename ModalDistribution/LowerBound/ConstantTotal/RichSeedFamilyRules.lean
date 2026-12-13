import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilySafety
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastValuePoolProtocol

/-! # The fast echo/ready rules for all canonical rich payload seeds

The early permission predicate ranges over every payload of the ambient type.
All late permissions use the fixed ready tag `2` and seed depth `3`.  The
finite-slice transfer below identifies these local rules with the already
verified finite-seed rules whenever the slice preserves the queried guards.
-/

namespace ModalDistribution.LowerBound.RichSeedFamilyFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedProjection ExposureSeedExtension
open RichSeedFamilySafety (Template family)
open SeedReady (readyAtom)
open SeedReady.Fast (echoAtom startupAtom EchoNE AnyEchoCert)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

inductive Step (templates : List (Template P V))
    (T : Topology (signature V) P) (B : V → Nat)
    (learners : Set V) (anchor : V) (w : W P V) : Prop
  | seed (member : (family templates).member w)
  | proposal (v : V) (label : w.event = .some ⟨.propose,[v]⟩)
  | echo (v : V) (label : w.event = .some (echoAtom 2 v))
      (proposed : PaddedEcho.Proposed w.time v)
      (past : isHereditarilyTransitive w.time)
      (safe : SeedFamilySafety.Safe (family templates) ⟨w.time,past⟩ T κTop B anchor v)
      (ne : EchoNE 2 w v)
  | ready (v : V) (label : w.event = .some (readyAtom 2 v))
      (deep : 3 < worldDepth w)
      (cert : AnyEchoCert T 2 learners w v)
  | slow (a v : V) (label : w.event = .some ⟨.deliverSlow,[a,v]⟩)
      (deep : 3 < worldDepth w) (member : a ∈ learners)
      (cert : HBB4.HasCert T a w (readyAtom 2 v))
  | fast (a v : V) (label : w.event = .some ⟨.deliverFast,[a,v]⟩)
      (member : a ∈ learners) (guard : HubFast.CanFast w.time v)
  | startup (label : w.event = .some (startupAtom 2)) (initial : w.time = emptyHist.val)

def Rules (templates : List (Template P V))
    (T : Topology (signature V) P) (B : V → Nat)
    (learners : Set V) (anchor : V) (H : Hist P V) : Prop :=
  ∀ w ∈ H.val, ∀ A, w.event = .some A → Step templates T B learners anchor w

/-- A finite slice may be substituted throughout a finite execution once
membership, the seed depth, and the actual echo guards agree. -/
theorem rules_iff_finite
    (templates : List (Template P V)) (F H : Hist P V)
    (T : Topology (signature V) P) (B : V → Nat)
    (learners : Set V) (anchor : V)
    (depth : seedDepth F.val.toList = 3)
    (members : ∀ w ∈ H.val, (family templates).member w ↔ w ∈ F.val)
    (guards : ∀ (w : W P V) (member : w ∈ H.val), ∀ v : V, w.event = .some (echoAtom 2 v) →
      (SeedFamilySafety.Safe (family templates) ⟨w.time,H.time_hered member⟩ T κTop B anchor v ↔
        ExposureSeedSafety.Safe F ⟨w.time,H.time_hered member⟩ T κTop B anchor v)) :
    Rules templates T B learners anchor H ↔
      SeedReady.Fast.Rules F T κTop B learners anchor 2 H := by
  constructor
  · intro rules w member A label
    cases rules w member A label with
    | seed old => exact .seed ((members w member).mp old)
    | proposal v proposal => exact .proposal v proposal
    | echo v echo proposed past safe ne =>
      exact .echo v echo proposed past ((guards w member v echo).mp safe) ne
    | ready v ready deep cert => exact .ready v ready (depth ▸ deep) cert
    | slow a v slow deep learner cert => exact .slow a v slow (depth ▸ deep) learner cert
    | fast a v fast learner guard => exact .fast a v fast learner guard
    | startup startup initial => exact .startup startup initial
  · intro rules w member A label
    cases rules w member A label with
    | seed old => exact .seed ((members w member).mpr old)
    | proposal v proposal => exact .proposal v proposal
    | echo v echo proposed past safe ne =>
      exact .echo v echo proposed past ((guards w member v echo).mpr safe) ne
    | ready v ready deep cert => exact .ready v ready (depth ▸ deep) cert
    | slow a v slow deep learner cert => exact .slow a v slow (depth ▸ deep) learner cert
    | fast a v fast learner guard => exact .fast a v fast learner guard
    | startup startup initial => exact .startup startup initial

theorem seed_execution (templates : List (Template P V))
    (T : Topology (signature V) P) (B : V → Nat) (learners : Set V) (anchor : V)
    {t : Template P V} (listed : t ∈ templates) (v : V) :
    Rules templates T B learners anchor (t.history v) := by
  intro w member _ _
  exact .seed ((RichSeedFamilySafety.family_member templates w).mpr ⟨t,listed,v,member⟩)

end ModalDistribution.LowerBound.RichSeedFamilyFast
