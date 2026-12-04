import ModalDistribution.LowerBound.SeedClassFastRules
import ModalDistribution.LowerBound.SeedClassExecutable
import ModalDistribution.LowerBound.SeedReadyFastExecutable

/-! # Runnable class-private and public fast permissions

Every permission is a terminating check over the supplied finite lists and
exposure table. Public echoes check safety for each protected learner and
respect their author's earlier public and class-private echo values.
-/

namespace ModalDistribution.LowerBound.SeedClass.Fast.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureSeedExtension ExposureSeedSafety
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ExposureSeedFiniteTest.Executable (worldDecidableEq safeCheck safeCheck_spec)
open SeedReady.Executable (labelCheck labelCheck_spec proposedCheck proposedCheck_spec)
open SeedClass.Executable
  (echoNECheck echoNECheck_spec anyEchoCertCheck anyEchoCertCheck_spec
    slowPremiseCheck slowPremiseCheck_spec)
open SeedReady.Fast.Executable (fastCheck fastCheck_spec initialCheck initialCheck_spec
  cleanCheck cleanCheck_spec)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def publicNECheck (values : List V) (w : W P V) (v : V) : Bool :=
  decide (∀ t ∈ w.time.toList, t.place = w.place → ∀ u ∈ values,
    labelCheck t ⟨.echo,[u]⟩ = true → u = v)

omit [Nonempty P] in
theorem publicNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (w : W P V) (v : V) : publicNECheck values w v = true ↔ PublicNE w v := by
  simp only [publicNECheck,decide_eq_true_eq,mem_toList,labelCheck_spec,PublicNE]
  exact ⟨fun h t ht hp u => h t ht hp u (allV u),fun h t ht hp u _ => h t ht hp u⟩

def publicEchoNECheck (values : List V) (code : Code V) (tag : Nat) (w : W P V) (v : V) : Bool :=
  decide (∀ t ∈ w.time.toList, t.place = w.place → ∀ u ∈ values,
    (labelCheck t ⟨.echo,[u]⟩ = true ∨
      ∃ c ∈ code.classes, labelCheck t (echoAtom tag c u) = true) → u = v)

omit [Nonempty P] in
theorem publicEchoNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (code : Code V) (tag : Nat) (w : W P V) (v : V) :
    publicEchoNECheck values code tag w v = true ↔ PublicEchoNE tag code w v := by
  simp only [publicEchoNECheck,decide_eq_true_eq,mem_toList,labelCheck_spec,PublicEchoNE]
  exact ⟨fun h t ht hp u => h t ht hp u (allV u),fun h t ht hp u _ => h t ht hp u⟩

def stepCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (tag : Nat) (w : W P V) (past : isHereditarilyTransitive w.time) : Bool :=
  decide (w ∈ F.val.toList) ||
    decide (∃ v ∈ values, labelCheck w ⟨.propose,[v]⟩ = true) ||
    decide (seedDepth F.val.toList < worldDepth w ∧
      ∃ c ∈ code.classes, ∃ v ∈ values, labelCheck w (echoAtom tag c v) = true ∧
        proposedCheck w.time v = true ∧
        safeCheck F ⟨w.time,past⟩ participants values bases table B (code.anchor c) v = true ∧
        echoNECheck values tag c w v = true ∧ publicNECheck values w v = true) ||
    decide (seedDepth F.val.toList < worldDepth w ∧
      ∃ c ∈ code.classes, ∃ v ∈ values, labelCheck w (readyAtom tag c v) = true ∧
        anyEchoCertCheck bases code tag c learners w v = true) ||
    decide (seedDepth F.val.toList < worldDepth w ∧
      ∃ a ∈ learners, ∃ v ∈ values, labelCheck w ⟨.deliverSlow,[a,v]⟩ = true ∧
        slowPremiseCheck bases code tag w a v = true) ||
    decide (∃ v ∈ values, labelCheck w ⟨.echo,[v]⟩ = true ∧
      proposedCheck w.time v = true ∧
      (∀ b ∈ learners, safeCheck F ⟨w.time,past⟩ participants values bases table B b v = true) ∧
      publicEchoNECheck values code tag w v = true) ||
    decide (∃ a ∈ learners, ∃ v ∈ values, labelCheck w ⟨.deliverFast,[a,v]⟩ = true ∧
      fastCheck participants w.time v = true) ||
    decide (labelCheck w (startupAtom tag) = true ∧ initialCheck w = true)

theorem stepCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) (tag : Nat) (w : W P V)
    (past : isHereditarilyTransitive w.time) :
    stepCheck F participants values learners bases table B code tag w past = true ↔
      Step F T (fromTable table) B (fun a => a ∈ learners) code tag w := by
  simp only [stepCheck,Bool.or_eq_true,decide_eq_true_eq,
    mem_toList,labelCheck_spec,proposedCheck_spec,echoNECheck_spec values allV,
    publicNECheck_spec values allV,publicEchoNECheck_spec values allV,
    safeCheck_spec T participants allP values allV bases basis table B stable,
    anyEchoCertCheck_spec T bases basis,slowPremiseCheck_spec T bases basis,
    fastCheck_spec participants allP,initialCheck_spec]
  constructor
  · rintro (((((((seed | ⟨v,_,proposal⟩) | echo) | ready) | slow) | publicEcho) | fast) | startup)
    · exact .seed seed
    · exact .proposal v proposal
    · obtain ⟨deep,c,member,v,_,label,proposed,safe,ne,pne⟩ := echo
      exact .echo c v label deep member proposed past safe ne pne
    · obtain ⟨deep,c,_,v,_,label,cert⟩ := ready
      exact .ready c v label deep cert
    · obtain ⟨deep,a,member,v,_,label,premise⟩ := slow
      exact .slow a v label deep member premise
    · obtain ⟨v,_,label,proposed,safe,ne⟩ := publicEcho
      exact .publicEcho v label proposed past safe ne
    · obtain ⟨a,member,v,_,label,guard⟩ := fast
      exact .fast a v label member guard
    · exact .startup startup.1 startup.2
  · intro step
    cases step with
    | seed member =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl member))))))
    | proposal v label =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v,allV v,label⟩))))))
    | echo c v label deep member proposed _ safe ne pne =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨deep,c,member,v,allV v,label,proposed,safe,ne,pne⟩)))))
    | ready c v label deep cert =>
      obtain ⟨a,member,key,certificate⟩ := cert
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨deep,c,code.cover a c key,v,allV v,label,a,member,key,certificate⟩))))
    | slow a v label deep member premise =>
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨deep,a,member,v,allV v,label,premise⟩)))
    | publicEcho v label proposed _ safe ne =>
      exact Or.inl (Or.inl (Or.inr ⟨v,allV v,label,proposed,safe,ne⟩))
    | fast a v label member guard =>
      exact Or.inl (Or.inr ⟨a,member,v,allV v,label,guard⟩)
    | startup label initial => exact Or.inr ⟨label,initial⟩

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

def parametersCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (code : Code V) : Bool :=
  cleanCheck F values && SeedClass.Executable.parametersCheck F participants values learners bases table B code

theorem parametersCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) :
    parametersCheck F participants values learners bases table B code = true ↔
      Clean F ∧ SeedInput F (fun a => a ∈ learners) code ∧
        SeedAgreement F T (fromTable table) B code ∧
        ExposureSeedFiniteTest.Checks F participants values learners T (fromTable table) B := by
  simp only [parametersCheck,Bool.and_eq_true,cleanCheck_spec F values allV,
    SeedClass.Executable.parametersCheck_spec T participants allP values allV learners
      bases basis table B stable F code]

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

/-- info: 'ModalDistribution.LowerBound.SeedClass.Fast.Executable.rulesCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rulesCheck_spec

end ModalDistribution.LowerBound.SeedClass.Fast.Executable
