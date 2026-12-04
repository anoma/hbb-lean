import ModalDistribution.LowerBound.SeedClassRules
import ModalDistribution.LowerBound.SeedReadyFastRules

/-! # Public fast rules with class-specific slow recovery

The original correlation program and environment are retained. The finite
class code describes correlation only on histories admitted by that original
environment. Each class has separate private echo and ready labels. Public
echoes use the original HBB4C symbol and guard fast delivery by `CanFast`.
Private echoes respect prior public echoes; public echoes respect prior
echoes from every class. Exact seed tuples retain their original permissions.
Learners with empty correlation rows may deliver any observed proposal directly.
-/

namespace ModalDistribution.LowerBound.SeedClass.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Clean := SeedReady.Fast.Clean (P := P) (V := V)
abbrev CanFast := HubFast.CanFast (P := P) (V := V)
abbrev startupAtom := SeedReady.Fast.startupAtom (V := V)

def PublicNE (w : World P (signature V).EventType) (v : V) : Prop :=
  ∀ t ∈ w.time, t.place = w.place → ∀ u : V,
    t.event = .some ⟨.echo,[u]⟩ → u = v

def PublicEchoNE (tag : Nat) (code : Code V)
    (w : World P (signature V).EventType) (v : V) : Prop :=
  ∀ t ∈ w.time, t.place = w.place → ∀ u : V,
    (t.event = .some ⟨.echo,[u]⟩ ∨
      ∃ c ∈ code.classes, t.event = .some (echoAtom tag c u)) → u = v

inductive Step (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) (tag : Nat)
    (w : World P (signature V).EventType) : Prop
  | seed (member : w ∈ F.val)
  | proposal (v : V) (label : w.event = .some ⟨.propose,[v]⟩)
  | echo (c : Nat) (v : V) (label : w.event = .some (echoAtom tag c v))
      (deep : seedDepth F.val.toList < worldDepth w)
      (class_mem : c ∈ code.classes) (proposed : PaddedEcho.Proposed w.time v)
      (past : isHereditarilyTransitive w.time)
      (safe : Safe F ⟨w.time,past⟩ T κ B (code.anchor c) v)
      (ne : EchoNE tag c w v) (public_ne : PublicNE w v)
  | ready (c : Nat) (v : V) (label : w.event = .some (readyAtom tag c v))
      (deep : seedDepth F.val.toList < worldDepth w)
      (cert : AnyEchoCert T code tag c learners w v)
  | slow (a v : V) (label : w.event = .some ⟨.deliverSlow,[a,v]⟩)
      (deep : seedDepth F.val.toList < worldDepth w)
      (member : a ∈ learners) (premise : SlowPremise T code tag w a v)
  | publicEcho (v : V) (label : w.event = .some ⟨.echo,[v]⟩)
      (proposed : PaddedEcho.Proposed w.time v) (past : isHereditarilyTransitive w.time)
      (safe : ∀ b ∈ learners, Safe F ⟨w.time,past⟩ T κ B b v)
      (ne : PublicEchoNE tag code w v)
  | fast (a v : V) (label : w.event = .some ⟨.deliverFast,[a,v]⟩)
      (member : a ∈ learners) (guard : CanFast w.time v)
  | startup (label : w.event = .some (startupAtom tag)) (initial : w.time = emptyHist.val)

def Rules (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) (tag : Nat)
    (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, ∀ A, w.event = .some A → Step F T κ B learners code tag w


theorem echo_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (echoAtom tag c v)) :
    c ∈ code.classes ∧ PaddedEcho.Proposed w.time v ∧
      Safe F ⟨w.time,H.time_hered mem⟩ T κ B (code.anchor c) v ∧ EchoNE tag c w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old c v).1 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ class_mem proposed _ safe ne _ =>
    obtain ⟨rfl,rfl⟩ := echo_injective (label.symm.trans echo)
    exact ⟨class_mem,proposed,safe,ne⟩
  | ready k u ready _ _ => exact (echo_ne_ready tag c k v u (label.symm.trans ready)).elim
  | slow a u slow _ _ _ => cases label.symm.trans slow
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ =>
    have args := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans startup))
    change [v] = [] at args
    cases args

theorem ready_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (readyAtom tag c v)) : AnyEchoCert T code tag c learners w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old c v).2 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ _ _ _ _ _ _ => exact (echo_ne_ready tag k c u v (echo.symm.trans label)).elim
  | ready k u ready _ cert =>
    obtain ⟨rfl,rfl⟩ := ready_injective (label.symm.trans ready)
    exact cert
  | slow a u slow _ _ _ => cases label.symm.trans slow
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ =>
    have args := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans startup))
    change [v] = [] at args
    cases args

theorem slow_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {a v : V}
    (label : w.event = .some ⟨.deliverSlow,[a,v]⟩) :
    w ∈ F.val ∨ a ∈ learners ∧ SlowPremise T code tag w a v := by
  cases rules w mem _ label with
  | seed old => exact Or.inl old
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ _ _ _ _ _ _ => cases label.symm.trans echo
  | ready k u ready _ _ => cases label.symm.trans ready
  | slow b u slow _ member premise =>
    have eq : a = b ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans slow))
      simp at hs
      exact hs
    obtain ⟨rfl,rfl⟩ := eq
    exact Or.inr ⟨member,premise⟩
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ => cases label.symm.trans startup

theorem agreement
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (fresh : Fresh F tag) (early : SeedAgreement F T κ B code)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rows : FixedRows T κ B code)
    {M : Model (signature V) P}
    (rules : Rules F T κ B learners code tag M.history)
    (valid : Environment B T κ 0 M)
    {a b v u : V} (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (left : Occurs M ((symbols 0).toBase.deliver a v))
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u :=
  agreement_of early exposure stable participants allP rows valid
    (fun _ mem _ _ label => echo_rule fresh rules mem label)
    (fun _ mem _ _ label => ready_rule fresh rules mem label)
    (fun _ mem _ _ label => slow_rule rules mem label) edge left right

/-- info: 'ModalDistribution.LowerBound.SeedClass.Fast.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreement

end ModalDistribution.LowerBound.SeedClass.Fast
