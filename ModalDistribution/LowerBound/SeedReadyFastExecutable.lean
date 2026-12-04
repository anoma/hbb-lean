import ModalDistribution.LowerBound.SeedReadyFastProtocol

/-! # Runnable finite-history permissions for the seed-ready compiler

All permission tests use finite lists, structural world equality, finite
quorum bases, and the supplied Boolean exposure table. The specifications
identify these terminating tests with the exact predicates of the compiled
protocol. No decision procedure for protocols is assumed.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedExtension ExposureSeedSafety
open ExposureProfileEnvironment (Table QuorumBasis fromTable environmentCheck environmentCheck_spec)
open ExposureSeedFiniteTest.Executable (worldDecidableEq safeCheck safeCheck_spec checksCheck checksCheck_spec)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def labelCheck (w : W P V) (A : (signature V).EventType) : Bool :=
  decide (w = (w.place,.some A,w.time))

omit [Nonempty P] in
theorem labelCheck_spec (w : W P V) (A : (signature V).EventType) :
    labelCheck w A = true ↔ w.event = .some A := by
  rcases w with ⟨p,e,h⟩
  simp [labelCheck,World.place,World.time,World.event]

def proposedCheck (h : PreHistory P (signature V).EventType) (v : V) : Bool :=
  h.toList.any fun w => labelCheck w ⟨.propose,[v]⟩

omit [Nonempty P] in
theorem proposedCheck_spec (h : PreHistory P (signature V).EventType) (v : V) :
    proposedCheck h v = true ↔ PaddedEcho.Proposed h v := by
  simp only [proposedCheck,List.any_eq_true,labelCheck_spec,mem_toList,PaddedEcho.Proposed]

def certificateCheck (bases : V → List (List P)) (a : V) (w : W P V)
    (A : (signature V).EventType) : Bool :=
  decide (∃ Q ∈ bases a, ∀ p ∈ Q, ∃ t ∈ w.time.toList,
    t.place = p ∧ labelCheck t A = true)

omit [Nonempty P] in
theorem certificateCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (a : V) (w : W P V) (A : (signature V).EventType) :
    certificateCheck bases a w A = true ↔ HBB4.HasCert T a w A := by
  simp only [certificateCheck,decide_eq_true_eq,mem_toList,labelCheck_spec]
  constructor
  · rintro ⟨Q,hQ,members⟩
    exact ⟨_,basis.sound a Q hQ,members⟩
  · rintro ⟨Q,hQ,members⟩
    obtain ⟨R,hR,inside⟩ := basis.covers a Q hQ
    exact ⟨R,hR,fun p hp => members p (inside p hp)⟩

def echoNECheck (values : List V) (tag : Nat) (w : W P V) (v : V) : Bool :=
  decide (∀ t ∈ w.time.toList, t.place = w.place → ∀ u ∈ values,
    labelCheck t (echoAtom tag u) = true → u = v)

omit [Nonempty P] in
theorem echoNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (tag : Nat) (w : W P V) (v : V) :
    echoNECheck values tag w v = true ↔ EchoNE tag w v := by
  simp only [echoNECheck,decide_eq_true_eq,mem_toList,labelCheck_spec,EchoNE]
  exact ⟨fun h t ht hp u => h t ht hp u (allV u),fun h t ht hp u _ => h t ht hp u⟩

def fastCheck (participants : List P) (h : PreHistory P (signature V).EventType) (v : V) : Bool :=
  decide (∀ p ∈ participants, HubFast.Executable.sequentialCheck p h = true →
    HubFast.Executable.ownEchoCheck p h v = true)

omit [Nonempty P] in
theorem fastCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (h : PreHistory P (signature V).EventType) (v : V) :
    fastCheck participants h v = true ↔ CanFast h v := by
  simp only [fastCheck,decide_eq_true_eq,HubFast.Executable.sequentialCheck_spec,
    HubFast.Executable.ownEchoCheck_spec,CanFast,HubFast.CanFast]
  exact ⟨fun guard p => guard p (allP p),fun guard p _ => guard p⟩

def initialCheck (w : W P V) : Bool :=
  decide (w = (w.place,w.event,emptyHist.val))

omit [Nonempty P] in
theorem initialCheck_spec (w : W P V) :
    initialCheck w = true ↔ w.time = emptyHist.val := by
  rcases w with ⟨p,e,h⟩
  simp [initialCheck,World.place,World.event,World.time]

def stepCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (anchor : V) (tag : Nat) (w : W P V) (past : isHereditarilyTransitive w.time) : Bool :=
  decide (w ∈ F.val.toList) ||
    decide (∃ v ∈ values, labelCheck w ⟨.propose,[v]⟩ = true) ||
    decide (∃ v ∈ values, labelCheck w (echoAtom tag v) = true ∧
      proposedCheck w.time v = true ∧
      safeCheck F ⟨w.time,past⟩ participants values bases table B anchor v = true ∧
      echoNECheck values tag w v = true) ||
    decide (seedDepth F.val.toList < worldDepth w ∧
      ∃ v ∈ values, labelCheck w (readyAtom tag v) = true ∧
        ∃ a ∈ learners, certificateCheck bases a w (echoAtom tag v) = true) ||
    decide (seedDepth F.val.toList < worldDepth w ∧
      ∃ a ∈ learners, ∃ v ∈ values, labelCheck w ⟨.deliverSlow,[a,v]⟩ = true ∧
        certificateCheck bases a w (readyAtom tag v) = true) ||
    decide (∃ a ∈ learners, ∃ v ∈ values, labelCheck w ⟨.deliverFast,[a,v]⟩ = true ∧
      fastCheck participants w.time v = true) ||
    decide (labelCheck w (startupAtom tag) = true ∧ initialCheck w = true)

theorem stepCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (anchor : V) (tag : Nat) (w : W P V)
    (past : isHereditarilyTransitive w.time) :
    stepCheck F participants values learners bases table B anchor tag w past = true ↔
      Step F T (fromTable table) B (fun a => a ∈ learners) anchor tag w := by
  simp only [stepCheck,Bool.or_eq_true,decide_eq_true_eq,
    mem_toList,labelCheck_spec,proposedCheck_spec,echoNECheck_spec values allV,
    fastCheck_spec participants allP,initialCheck_spec,
    safeCheck_spec T participants allP values allV bases basis table B stable,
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
    | proposal v label => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v,allV v,label⟩)))))
    | echo v label proposed _ safe ne =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v,allV v,label,proposed,safe,ne⟩))))
    | ready v label deep cert =>
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨deep,v,allV v,label,cert⟩)))
    | slow a v label deep member cert =>
      exact Or.inl (Or.inl (Or.inr ⟨deep,a,member,v,allV v,label,cert⟩))
    | fast a v label member guard =>
      exact Or.inl (Or.inr ⟨a,member,v,allV v,label,guard⟩)
    | startup label initial => exact Or.inr ⟨label,initial⟩

def rulesCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (anchor : V) (tag : Nat) (H₀ : H P V) : Bool :=
  H₀.val.toList.attach.all fun entry =>
    match entry.val.event with
    | .none => true
    | .some _ => stepCheck F participants values learners bases table B anchor tag
        entry.val (H₀.time_hered (mem_toList.mp entry.property))

theorem rulesCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (anchor : V) (tag : Nat) (H₀ : H P V) :
    rulesCheck F participants values learners bases table B anchor tag H₀ = true ↔
      Rules F T (fromTable table) B (fun a => a ∈ learners) anchor tag H₀ := by
  simp only [rulesCheck,List.all_eq_true]
  constructor
  · intro test w hw A label
    have item := test ⟨w,mem_toList.mpr hw⟩ (List.mem_attach _ _)
    simp only [label] at item
    exact (stepCheck_spec T participants allP values allV learners bases basis table B stable
      F anchor tag w (H₀.time_hered hw)).mp item
  · intro rules entry _
    cases label : entry.val.event with
    | none => rfl
    | some A =>
      exact (stepCheck_spec T participants allP values allV learners bases basis table B stable
        F anchor tag entry.val (H₀.time_hered (mem_toList.mp entry.property))).mpr
        (rules entry.val (mem_toList.mp entry.property) A label)

def seedInputCheck (F : H P V) (values : List V) : Bool :=
  decide (∀ d ∈ F.val.toList, ∀ a ∈ values, ∀ v ∈ values,
    labelCheck d ⟨.deliverSlow,[a,v]⟩ = true → proposedCheck d.time v = true)

omit [Nonempty P] in
theorem seedInputCheck_spec (F : H P V) (values : List V) (allV : ∀ v, v ∈ values) :
    seedInputCheck F values = true ↔ SeedInput F := by
  simp only [seedInputCheck,decide_eq_true_eq,mem_toList,labelCheck_spec,proposedCheck_spec,SeedInput]
  exact ⟨fun h d hd a v => h d hd a (allV a) v (allV v),fun h d hd a _ v _ => h d hd a v⟩

def earlyAgreementCheck (F : H P V) (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Bool :=
  F.val.toList.attach.all fun left => F.val.toList.attach.all fun right =>
    let D := coneHist F left.val (mem_toList.mp left.property)
    let E := coneHist F right.val (mem_toList.mp right.property)
    decide (∀ a ∈ values, ∀ b ∈ values, ∀ v ∈ values, ∀ u ∈ values,
      labelCheck left.val ⟨.deliverSlow,[a,v]⟩ = true →
      labelCheck right.val ⟨.deliverSlow,[b,u]⟩ = true →
      environmentCheck participants values bases table B (unionHist D E) = true → v = u)

theorem earlyAgreementCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) :
    earlyAgreementCheck F participants values bases table B = true ↔
      SeedAgreement F T (fromTable table) B := by
  simp only [earlyAgreementCheck,List.all_eq_true,decide_eq_true_eq,labelCheck_spec]
  constructor
  · intro test d hd e he a b v u dl el valid
    have item := test ⟨d,mem_toList.mpr hd⟩ (List.mem_attach _ _)
      ⟨e,mem_toList.mpr he⟩ (List.mem_attach _ _)
      a (allV a) b (allV b) v (allV v) u (allV u) dl el
    exact item ((environmentCheck_spec T participants allP values allV bases basis table B stable
      (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mpr valid)
  · intro agreement left _ right _ a _ b _ v _ u _ dl el valid
    exact agreement left.val (mem_toList.mp left.property) right.val (mem_toList.mp right.property)
      a b v u dl el ((environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mp valid)

def cleanCheck (F : H P V) (values : List V) : Bool :=
  decide (∀ w ∈ F.val.toList,
    (∀ v ∈ values, labelCheck w ⟨.echo,[v]⟩ = false) ∧
    ∀ a ∈ values, ∀ v ∈ values, labelCheck w ⟨.deliverFast,[a,v]⟩ = false)

omit [Nonempty P] in
theorem cleanCheck_spec (F : H P V) (values : List V) (allV : ∀ v, v ∈ values) :
    cleanCheck F values = true ↔ Clean F := by
  simp only [cleanCheck,decide_eq_true_eq,mem_toList,Bool.eq_false_iff,ne_eq,
    labelCheck_spec,Clean]
  constructor
  · intro h w hw
    exact ⟨fun v => (h w hw).1 v (allV v),
      fun a v => (h w hw).2 a (allV a) v (allV v)⟩
  · intro h w hw
    exact ⟨fun v _ => (h w hw).1 v,fun a _ v _ => (h w hw).2 a v⟩

/-- The complete finite parameters needed by the seed-ready compiler. -/
def parametersCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Bool :=
  cleanCheck F values && (seedInputCheck F values &&
    (earlyAgreementCheck F participants values bases table B &&
      checksCheck F participants values learners bases table B))

theorem parametersCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) :
    parametersCheck F participants values learners bases table B = true ↔
      Clean F ∧ SeedInput F ∧ SeedAgreement F T (fromTable table) B ∧
        ExposureSeedFiniteTest.Checks F participants values learners T (fromTable table) B := by
  simp only [parametersCheck,Bool.and_eq_true,cleanCheck_spec F values allV,seedInputCheck_spec F values allV,
    earlyAgreementCheck_spec T participants allP values allV bases basis table B stable,
    checksCheck_spec T participants allP values allV learners bases basis table B stable]

/-- Run a selected non-null local action over a well-formed observed history.
The event label is accepted precisely when the compiled permission holds. -/
def perform (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (anchor : V) (H₀ : H P V) (p : P) (A : (signature V).EventType) : Option (H P V) :=
  if stepCheck F participants values learners bases table B anchor (freshTag F)
      (p,.some A,H₀.val) H₀.hered then
    some (HBB4.Stable.Construction.append H₀ p (.some A)) else none

theorem perform_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (anchor : V) (H₀ : H P V) (p : P) (A : (signature V).EventType) :
    perform F participants values learners bases table B anchor H₀ p A =
      some (HBB4.Stable.Construction.append H₀ p (.some A)) ↔
      Step F T (fromTable table) B (fun a => a ∈ learners) anchor (freshTag F)
        (p,.some A,H₀.val) := by
  simp only [perform]
  split
  · rename_i accepted
    exact ⟨fun _ => (stepCheck_spec T participants allP values allV learners bases basis table B stable
      F anchor (freshTag F) (p,.some A,H₀.val) H₀.hered).mp accepted,fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro step
      exact (rejected ((stepCheck_spec T participants allP values allV learners bases basis table B stable
        F anchor (freshTag F) (p,.some A,H₀.val) H₀.hered).mpr step)).elim

/-- info: true -/
#guard_msgs in
#eval parametersCheck (P := Fin 1) (V := Fin 2) emptyHist [0] [0,1] [0,1]
  (fun _ => [[0]]) (fun _ _ _ _ => true) (fun _ => 0)

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.Executable.rulesCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rulesCheck_spec

end ModalDistribution.LowerBound.SeedReady.Fast.Executable
