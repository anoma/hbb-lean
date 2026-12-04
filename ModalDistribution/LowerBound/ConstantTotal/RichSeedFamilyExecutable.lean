import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyRules
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastExecutable

/-! # Executable rules for the canonical infinite rich seed family

Only actual event arguments are enumerated. Infinite seed membership and
seed safety use their exact finite evaluators. An effective fresh-value
supply replaces every finite enumeration of the ambient payload type.
-/

namespace ModalDistribution.LowerBound.RichSeedFamilyFast.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (QuorumBasis)
open RichSeedFamilySafety (Template)
open PayloadEnumerationObstruction (eventValues historyValues)
open SeedReady (readyAtom)
open SeedReady.Fast (echoAtom startupAtom EchoNE AnyEchoCert)
open SeedReady.Executable (labelCheck labelCheck_spec proposedCheck proposedCheck_spec
  certificateCheck certificateCheck_spec)
open SeedReady.Fast.Executable (fastCheck fastCheck_spec initialCheck initialCheck_spec)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- Computational input: choose a payload outside any given finite list. -/
structure FreshSupply (V : Type) where
  choose : List V → V
  absent : ∀ values, choose values ∉ values

def fresh (supply : FreshSupply V) (H : Hist P V) (query : V) : V :=
  supply.choose (query :: historyValues H)

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem fresh_absent (supply : FreshSupply V) (H : Hist P V) (query : V) :
    fresh supply H query ∉ historyValues H := by
  intro member
  exact supply.absent _ (List.mem_cons_of_mem query member)

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem fresh_different (supply : FreshSupply V) (H : Hist P V) (query : V) :
    query ≠ fresh supply H query := by
  intro equal
  apply supply.absent (query :: historyValues H)
  rw [show supply.choose (query :: historyValues H) = query from equal.symm]
  exact List.mem_cons_self

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem label_arguments {w : W P V} {A : (signature V).EventType}
    (label : w.event = .some A) : eventValues w = A.args := by
  unfold eventValues
  rw [label]

def echoNECheck (w : W P V) (past : isHereditarilyTransitive w.time) (v : V) : Bool :=
  SeedReady.Fast.Executable.echoNECheck (V := V) (historyValues ⟨w.time,past⟩) 2 w v

omit [Nonempty P] in
theorem echoNECheck_spec (w : W P V) (past : isHereditarilyTransitive w.time) (v : V) :
    echoNECheck w past v = true ↔ EchoNE 2 w v := by
  simp only [echoNECheck,SeedReady.Fast.Executable.echoNECheck,decide_eq_true_eq,
    mem_toList,labelCheck_spec,EchoNE]
  constructor
  · intro check t member author u label
    apply check t member author u _ label
    apply RichSeedFamilySafety.values_member (H := ⟨w.time,past⟩) member
    rw [label_arguments label]
    exact List.mem_singleton.mpr rfl
  · intro ne t member author u _ label
    exact ne t member author u label

def safetyCheck (templates : List (Template P V))
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P)
    (supply : FreshSupply V) (H : Hist P V) (query : V) : Bool :=
  RichSeedFamilySafety.safeCheck templates data participants H query (fresh supply H query)

theorem safetyCheck_spec (templates : List (Template P V))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (T : Topology (signature V) P) (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (specified : data.Spec participants T κTop B)
    (supply : FreshSupply V) (H : Hist P V) (a query : V) :
    safetyCheck templates data participants supply H query = true ↔
      SeedFamilySafety.Safe (RichSeedFamilySafety.family templates) H T κTop B a query :=
  RichSeedFamilySafety.safeCheck_spec templates receivers data participants allP T B stable specified
    H a query (fresh supply H query) (fresh_absent supply H query) (fresh_different supply H query)

def stepCheck (templates : List (Template P V))
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (learners : List V)
    (bases : V → List (List P)) (supply : FreshSupply V)
    (w : W P V) (past : isHereditarilyTransitive w.time) : Bool :=
  RichSeedFamilySafety.memberCheck templates w ||
    decide (∃ v ∈ eventValues w, labelCheck w ⟨.propose,[v]⟩ = true) ||
    decide (∃ v ∈ eventValues w, labelCheck w (echoAtom 2 v) = true ∧
      proposedCheck w.time v = true ∧
      safetyCheck templates data participants supply ⟨w.time,past⟩ v = true ∧
      echoNECheck w past v = true) ||
    decide (3 < worldDepth w ∧
      ∃ v ∈ eventValues w, labelCheck w (readyAtom 2 v) = true ∧
        ∃ a ∈ learners, certificateCheck bases a w (echoAtom 2 v) = true) ||
    decide (3 < worldDepth w ∧
      ∃ a ∈ learners, ∃ v ∈ eventValues w, labelCheck w ⟨.deliverSlow,[a,v]⟩ = true ∧
        certificateCheck bases a w (readyAtom 2 v) = true) ||
    decide (∃ a ∈ learners, ∃ v ∈ eventValues w, labelCheck w ⟨.deliverFast,[a,v]⟩ = true ∧
      fastCheck participants w.time v = true) ||
    decide (labelCheck w (startupAtom 2) = true ∧ initialCheck w = true)

theorem stepCheck_spec (templates : List (Template P V))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (bases : V → List (List P))
    (T : Topology (signature V) P) (basis : QuorumBasis T bases)
    (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (specified : data.Spec participants T κTop B)
    (supply : FreshSupply V) (anchor : V) (w : W P V) (past : isHereditarilyTransitive w.time) :
    stepCheck templates data participants learners bases supply w past = true ↔
      Step templates T B (fun a => a ∈ learners) anchor w := by
  simp only [stepCheck,Bool.or_eq_true,decide_eq_true_eq,
    RichSeedFamilySafety.memberCheck_spec,labelCheck_spec,proposedCheck_spec,echoNECheck_spec,
    fastCheck_spec participants allP,initialCheck_spec,
    safetyCheck_spec templates receivers data participants allP T B stable specified supply _ anchor,
    certificateCheck_spec T bases basis]
  constructor
  · rintro ((((((seed | ⟨v,_,proposal⟩) | echo) | ready) | slow) | fast) | startup)
    · exact .seed seed
    · exact .proposal v proposal
    · obtain ⟨v,_,label,proposed,safe,ne⟩ := echo
      exact .echo v label proposed past safe ne
    · obtain ⟨deep,v,_,label,a,member,cert⟩ := ready
      exact .ready v label deep ⟨a,member,cert⟩
    · obtain ⟨deep,a,member,v,_,label,cert⟩ := slow
      exact .slow a v label deep member cert
    · obtain ⟨a,member,v,_,label,guard⟩ := fast
      exact .fast a v label member guard
    · exact .startup startup.1 startup.2
  · intro step
    cases step with
    | seed member => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl member)))))
    | proposal v label =>
      have member : v ∈ eventValues w := by rw [label_arguments label]; exact List.mem_singleton.mpr rfl
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v,member,label⟩)))))
    | echo v label proposed _ safe ne =>
      have member : v ∈ eventValues w := by rw [label_arguments label]; exact List.mem_singleton.mpr rfl
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v,member,label,proposed,safe,ne⟩))))
    | ready v label deep cert =>
      have member : v ∈ eventValues w := by rw [label_arguments label]; exact List.mem_singleton.mpr rfl
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨deep,v,member,label,cert⟩)))
    | slow a v label deep member cert =>
      have value : v ∈ eventValues w := by
        rw [label_arguments label]
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      exact Or.inl (Or.inl (Or.inr ⟨deep,a,member,v,value,label,cert⟩))
    | fast a v label member guard =>
      have value : v ∈ eventValues w := by
        rw [label_arguments label]
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      exact Or.inl (Or.inr ⟨a,member,v,value,label,guard⟩)
    | startup label initial => exact Or.inr ⟨label,initial⟩

def rulesCheck (templates : List (Template P V))
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (learners : List V)
    (bases : V → List (List P)) (supply : FreshSupply V) (H : Hist P V) : Bool :=
  H.val.toList.attach.all fun entry =>
    match entry.val.event with
    | .none => true
    | .some _ => stepCheck templates data participants learners bases supply
        entry.val (H.time_hered (mem_toList.mp entry.property))

theorem rulesCheck_spec (templates : List (Template P V))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (bases : V → List (List P))
    (T : Topology (signature V) P) (basis : QuorumBasis T bases)
    (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (specified : data.Spec participants T κTop B)
    (supply : FreshSupply V) (anchor : V) (H : Hist P V) :
    rulesCheck templates data participants learners bases supply H = true ↔
      Rules templates T B (fun a => a ∈ learners) anchor H := by
  simp only [rulesCheck,List.all_eq_true]
  constructor
  · intro test w member A label
    have item := test ⟨w,mem_toList.mpr member⟩ (List.mem_attach _ _)
    simp only [label] at item
    exact (stepCheck_spec templates receivers data participants allP learners bases T basis B stable
      specified supply anchor w (H.time_hered member)).mp item
  · intro rules entry _
    cases label : entry.val.event with
    | none => rfl
    | some A =>
      exact (stepCheck_spec templates receivers data participants allP learners bases T basis B stable
        specified supply anchor entry.val (H.time_hered (mem_toList.mp entry.property))).mpr
        (rules entry.val (mem_toList.mp entry.property) A label)

/-- Append one selected non-null event exactly when the global rule permits it. -/
def perform (templates : List (Template P V))
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (learners : List V)
    (bases : V → List (List P)) (supply : FreshSupply V)
    (H : Hist P V) (p : P) (A : (signature V).EventType) : Option (Hist P V) :=
  if stepCheck templates data participants learners bases supply (p,.some A,H.val) H.hered then
    some (HBB4.Stable.Construction.append H p (.some A)) else none

theorem perform_spec (templates : List (Template P V))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (bases : V → List (List P))
    (T : Topology (signature V) P) (basis : QuorumBasis T bases)
    (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (specified : data.Spec participants T κTop B)
    (supply : FreshSupply V) (anchor : V) (H : Hist P V) (p : P) (A : (signature V).EventType) :
    perform templates data participants learners bases supply H p A =
      some (HBB4.Stable.Construction.append H p (.some A)) ↔
      Step templates T B (fun a => a ∈ learners) anchor (p,.some A,H.val) := by
  simp only [perform]
  split
  · rename_i accepted
    exact ⟨fun _ => (stepCheck_spec templates receivers data participants allP learners bases T basis B stable
      specified supply anchor (p,.some A,H.val) H.hered).mp accepted,fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro step
      exact (rejected ((stepCheck_spec templates receivers data participants allP learners bases T basis B stable
        specified supply anchor (p,.some A,H.val) H.hered).mpr step)).elim

def natFresh : FreshSupply Nat where
  choose values := RichSeedFamilySafety.NatPayload.maximum values + 1
  absent values member := by
    have bound := RichSeedFamilySafety.NatPayload.le_maximum member
    omega

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.Executable.rulesCheck_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rulesCheck_spec

end ModalDistribution.LowerBound.RichSeedFamilyFast.Executable
