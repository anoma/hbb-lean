import ModalDistribution.LowerBound.SeedClassFiniteCode
import ModalDistribution.LowerBound.SeedReadyExecutable

/-! # Executable permissions and finite tests for class-specific seed recovery

The class index, payload, protected learner, quorum, seed, and history searches
all range over explicit finite lists. The specifications identify these tests
with the exact class-specific compiler predicates and original environment.
-/

namespace ModalDistribution.LowerBound.SeedClass.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureSeedExtension ExposureSeedSafety
open ExposureProfileEnvironment (Table QuorumBasis fromTable environmentCheck environmentCheck_spec)
open ExposureSeedFiniteTest.Executable (worldDecidableEq safeCheck safeCheck_spec checksCheck checksCheck_spec)
open SeedReady.Executable
  (labelCheck labelCheck_spec proposedCheck proposedCheck_spec certificateCheck certificateCheck_spec)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def relatedCheck (code : Code V) (a b : V) : Bool :=
  code.classes.any fun c => decide (code.key a = some c ∧ code.key b = some c)

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem relatedCheck_spec (code : Code V) (a b : V) :
    relatedCheck code a b = true ↔ code.Related a b := by
  simp only [relatedCheck,List.any_eq_true,decide_eq_true_eq,Code.Related]
  exact ⟨fun ⟨c,_,both⟩ => ⟨c,both⟩,
    fun ⟨c,left,right⟩ => ⟨c,code.cover a c left,left,right⟩⟩

def echoNECheck (values : List V) (tag c : Nat) (w : W P V) (v : V) : Bool :=
  decide (∀ t ∈ w.time.toList, t.place = w.place → ∀ u ∈ values,
    labelCheck t (echoAtom tag c u) = true → u = v)

omit [Nonempty P] in
theorem echoNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (tag c : Nat) (w : W P V) (v : V) :
    echoNECheck values tag c w v = true ↔ EchoNE tag c w v := by
  simp only [echoNECheck,decide_eq_true_eq,mem_toList,labelCheck_spec,EchoNE]
  exact ⟨fun h t ht hp u => h t ht hp u (allV u),fun h t ht hp u _ => h t ht hp u⟩

def anyEchoCertCheck (bases : V → List (List P)) (code : Code V)
    (tag c : Nat) (learners : List V) (w : W P V) (v : V) : Bool :=
  decide (∃ a ∈ learners, code.key a = some c ∧
    certificateCheck bases a w (echoAtom tag c v) = true)

omit [Nonempty P] in
theorem anyEchoCertCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (code : Code V)
    (tag c : Nat) (learners : List V) (w : W P V) (v : V) :
    anyEchoCertCheck bases code tag c learners w v = true ↔
      AnyEchoCert T code tag c (fun a => a ∈ learners) w v := by
  simp only [anyEchoCertCheck,decide_eq_true_eq,certificateCheck_spec T bases basis,AnyEchoCert]
  rfl

def slowPremiseCheck (bases : V → List (List P)) (code : Code V) (tag : Nat)
    (w : W P V) (a v : V) : Bool :=
  match code.key a with
  | none => proposedCheck w.time v
  | some c => certificateCheck bases a w (readyAtom tag c v)

omit [Nonempty P] in
theorem slowPremiseCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (code : Code V)
    (tag : Nat) (w : W P V) (a v : V) :
    slowPremiseCheck bases code tag w a v = true ↔ SlowPremise T code tag w a v := by
  cases key : code.key a <;>
    simp only [slowPremiseCheck,SlowPremise,key,proposedCheck_spec,
      certificateCheck_spec T bases basis,reduceCtorEq,true_and,false_and,
      exists_false,false_or,or_false,Option.some.injEq,exists_eq_left']

def stepCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (tag : Nat) (w : W P V) (past : isHereditarilyTransitive w.time) : Bool :=
  decide (w ∈ F.val.toList) ||
    decide (∃ v ∈ values, labelCheck w ⟨.propose,[v]⟩ = true) ||
    (decide (seedDepth F.val.toList < worldDepth w) &&
      (decide (∃ c ∈ code.classes, ∃ v ∈ values, labelCheck w (echoAtom tag c v) = true ∧
        proposedCheck w.time v = true ∧
        safeCheck F ⟨w.time,past⟩ participants values bases table B (code.anchor c) v = true ∧
        echoNECheck values tag c w v = true) ||
       decide (∃ c ∈ code.classes, ∃ v ∈ values, labelCheck w (readyAtom tag c v) = true ∧
        anyEchoCertCheck bases code tag c learners w v = true) ||
       decide (∃ a ∈ learners, ∃ v ∈ values, labelCheck w ⟨.deliverSlow,[a,v]⟩ = true ∧
        slowPremiseCheck bases code tag w a v = true)))

theorem stepCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) (tag : Nat) (w : W P V)
    (past : isHereditarilyTransitive w.time) :
    stepCheck F participants values learners bases table B code tag w past = true ↔
      Step F T (fromTable table) B (fun a => a ∈ learners) code tag w := by
  simp only [stepCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    mem_toList,labelCheck_spec,proposedCheck_spec,echoNECheck_spec values allV,
    safeCheck_spec T participants allP values allV bases basis table B stable,
    anyEchoCertCheck_spec T bases basis,slowPremiseCheck_spec T bases basis]
  constructor
  · rintro ((seed | ⟨v,_,proposal⟩) | ⟨deep,(echo | ready) | slow⟩)
    · exact .seed seed
    · exact .proposal v proposal
    · obtain ⟨c,member,v,_,label,proposed,safe,ne⟩ := echo
      exact .echo c v label deep member proposed past safe ne
    · obtain ⟨c,_,v,_,label,cert⟩ := ready
      exact .ready c v label deep cert
    · obtain ⟨a,member,v,_,label,premise⟩ := slow
      exact .slow a v label deep member premise
  · intro step
    cases step with
    | seed member => exact Or.inl (Or.inl member)
    | proposal v label => exact Or.inl (Or.inr ⟨v,allV v,label⟩)
    | echo c v label deep member proposed _ safe ne =>
      exact Or.inr ⟨deep,Or.inl (Or.inl ⟨c,member,v,allV v,label,proposed,safe,ne⟩)⟩
    | ready c v label deep cert =>
      obtain ⟨a,member,key,certificate⟩ := cert
      exact Or.inr ⟨deep,Or.inl (Or.inr
        ⟨c,code.cover a c key,v,allV v,label,a,member,key,certificate⟩)⟩
    | slow a v label deep member premise =>
      exact Or.inr ⟨deep,Or.inr ⟨a,member,v,allV v,label,premise⟩⟩

def rulesCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (tag : Nat) (H₀ : H P V) : Bool :=
  H₀.val.toList.attach.all fun entry =>
    match entry.val.event with
    | .none => true
    | .some _ => stepCheck F participants values learners bases table B code tag
        entry.val (H₀.time_hered (mem_toList.mp entry.property))

theorem rulesCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) (tag : Nat) (H₀ : H P V) :
    rulesCheck F participants values learners bases table B code tag H₀ = true ↔
      Rules F T (fromTable table) B (fun a => a ∈ learners) code tag H₀ := by
  simp only [rulesCheck,List.all_eq_true]
  constructor
  · intro test w hw A label
    have item := test ⟨w,mem_toList.mpr hw⟩ (List.mem_attach _ _)
    simp only [label] at item
    exact (stepCheck_spec T participants allP values allV learners bases basis table B stable
      F code tag w (H₀.time_hered hw)).mp item
  · intro rules entry _
    cases label : entry.val.event with
    | none => rfl
    | some A =>
      exact (stepCheck_spec T participants allP values allV learners bases basis table B stable
        F code tag entry.val (H₀.time_hered (mem_toList.mp entry.property))).mpr
        (rules entry.val (mem_toList.mp entry.property) A label)

def seedInputCheck (F : H P V) (values learners : List V) (code : Code V) : Bool :=
  decide (∀ d ∈ F.val.toList, ∀ a ∈ values, ∀ v ∈ values,
    labelCheck d ⟨.deliverSlow,[a,v]⟩ = true →
    (∃ b ∈ learners, relatedCheck code a b = true) → proposedCheck d.time v = true)

omit [Nonempty P] in
theorem seedInputCheck_spec (F : H P V) (values : List V) (allV : ∀ v, v ∈ values)
    (learners : List V) (code : Code V) :
    seedInputCheck F values learners code = true ↔ SeedInput F (fun a => a ∈ learners) code := by
  simp only [seedInputCheck,decide_eq_true_eq,mem_toList,labelCheck_spec,
    proposedCheck_spec,relatedCheck_spec,SeedInput]
  exact ⟨fun h d hd a v => h d hd a (allV a) v (allV v),fun h d hd a _ v _ => h d hd a v⟩

def earlyAgreementCheck (F : H P V) (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (code : Code V) : Bool :=
  F.val.toList.attach.all fun left => F.val.toList.attach.all fun right =>
    let D := coneHist F left.val (mem_toList.mp left.property)
    let E := coneHist F right.val (mem_toList.mp right.property)
    decide (∀ a ∈ values, ∀ b ∈ values, ∀ v ∈ values, ∀ u ∈ values,
      labelCheck left.val ⟨.deliverSlow,[a,v]⟩ = true →
      labelCheck right.val ⟨.deliverSlow,[b,u]⟩ = true → relatedCheck code a b = true →
      environmentCheck participants values bases table B (unionHist D E) = true → v = u)

theorem earlyAgreementCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) :
    earlyAgreementCheck F participants values bases table B code = true ↔
      SeedAgreement F T (fromTable table) B code := by
  simp only [earlyAgreementCheck,List.all_eq_true,decide_eq_true_eq,labelCheck_spec,relatedCheck_spec]
  constructor
  · intro test d hd e he a b v u dl el edge valid
    have item := test ⟨d,mem_toList.mpr hd⟩ (List.mem_attach _ _)
      ⟨e,mem_toList.mpr he⟩ (List.mem_attach _ _)
      a (allV a) b (allV b) v (allV v) u (allV u) dl el edge
    exact item ((environmentCheck_spec T participants allP values allV bases basis table B stable
      (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mpr valid)
  · intro agreement left _ right _ a _ b _ v _ u _ dl el edge valid
    exact agreement left.val (mem_toList.mp left.property) right.val (mem_toList.mp right.property)
      a b v u dl el edge ((environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mp valid)

def parametersCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (code : Code V) : Bool :=
  seedInputCheck F values learners code &&
    (earlyAgreementCheck F participants values bases table B code &&
      checksCheck F participants values learners bases table B)

theorem parametersCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) :
    parametersCheck F participants values learners bases table B code = true ↔
      SeedInput F (fun a => a ∈ learners) code ∧ SeedAgreement F T (fromTable table) B code ∧
        ExposureSeedFiniteTest.Checks F participants values learners T (fromTable table) B := by
  simp only [parametersCheck,Bool.and_eq_true,seedInputCheck_spec F values allV learners code,
    earlyAgreementCheck_spec T participants allP values allV bases basis table B stable,
    checksCheck_spec T participants allP values allV learners bases basis table B stable]

def perform (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (H₀ : H P V) (p : P) (A : (signature V).EventType) : Option (H P V) :=
  if stepCheck F participants values learners bases table B code (SeedReady.freshTag F)
      (p,.some A,H₀.val) H₀.hered then
    some (HBB4.Stable.Construction.append H₀ p (.some A)) else none

theorem perform_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) (H₀ : H P V) (p : P) (A : (signature V).EventType) :
    perform F participants values learners bases table B code H₀ p A =
      some (HBB4.Stable.Construction.append H₀ p (.some A)) ↔
      Step F T (fromTable table) B (fun a => a ∈ learners) code (SeedReady.freshTag F)
        (p,.some A,H₀.val) := by
  simp only [perform]
  split
  · rename_i accepted
    exact ⟨fun _ => (stepCheck_spec T participants allP values allV learners bases basis table B stable
      F code (SeedReady.freshTag F) (p,.some A,H₀.val) H₀.hered).mp accepted,fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro step
      exact (rejected ((stepCheck_spec T participants allP values allV learners bases basis table B stable
        F code (SeedReady.freshTag F) (p,.some A,H₀.val) H₀.hered).mpr step)).elim

/-- info: 'ModalDistribution.LowerBound.SeedClass.Executable.rulesCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rulesCheck_spec

end ModalDistribution.LowerBound.SeedClass.Executable
