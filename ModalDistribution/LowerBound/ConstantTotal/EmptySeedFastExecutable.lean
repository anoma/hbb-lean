import ModalDistribution.LowerBound.ConstantTotal.EmptySeedFastProtocol

/-! # Exact finite-history permissions for the empty-seed depth-four protocol

The executable tests need finite participant and learner lists, decidable
payload equality, and finite quorum bases. Every value quantifier is bounded
by the actual event arguments. Neither a finite payload cover nor an oracle
for recovery tags or infinite seed safety is used.
-/

namespace ModalDistribution.LowerBound.EmptySeedFast.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (QuorumBasis)
open SeedReady (readyAtom)
open SeedReady.Fast (Step Rules echoAtom startupAtom EchoNE)
open SeedReady.Executable (labelCheck labelCheck_spec proposedCheck proposedCheck_spec
  certificateCheck certificateCheck_spec)
open SeedReady.Fast.Executable (fastCheck fastCheck_spec initialCheck initialCheck_spec)
open HubFast.Executable (args allEchoCheck allEchoCheck_spec)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

def echoNECheck (w : W P V) (v : V) : Bool := allEchoCheck w.place w.time v

omit [Nonempty P] in
theorem echoNECheck_spec (w : W P V) (v : V) :
    echoNECheck w v = true ↔ EchoNE 1 w v := by
  rw [echoNECheck,allEchoCheck_spec]
  constructor
  · intro checked t member author u label
    exact checked u ⟨t,member,author,label⟩
  · rintro ne u ⟨t,member,author,label⟩
    exact ne t member author u label

def stepCheck (participants : List P) (learners : List V)
    (bases : V → List (List P)) (w : W P V) : Bool :=
  decide (∃ v ∈ args w.event, labelCheck w ⟨.propose,[v]⟩ = true) ||
  decide (∃ v ∈ args w.event, labelCheck w (echoAtom 1 v) = true ∧
    proposedCheck w.time v = true ∧ echoNECheck w v = true) ||
  decide (∃ v ∈ args w.event, labelCheck w (readyAtom 1 v) = true ∧
    ∃ a ∈ learners, certificateCheck bases a w (echoAtom 1 v) = true) ||
  decide (∃ a ∈ learners, ∃ v ∈ args w.event, labelCheck w ⟨.deliverSlow,[a,v]⟩ = true ∧
    certificateCheck bases a w (readyAtom 1 v) = true) ||
  decide (∃ a ∈ learners, ∃ v ∈ args w.event, labelCheck w ⟨.deliverFast,[a,v]⟩ = true ∧
    fastCheck participants w.time v = true) ||
  decide (labelCheck w (startupAtom 1) = true ∧ initialCheck w = true)

theorem stepCheck_spec (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (anchor : V) (w : W P V) (past : isHereditarilyTransitive w.time) :
    stepCheck participants learners bases w = true ↔
      Step emptyHist T κTop B (fun a => a ∈ learners) anchor 1 w := by
  simp only [stepCheck,Bool.or_eq_true,decide_eq_true_eq,labelCheck_spec,proposedCheck_spec,
    echoNECheck_spec,fastCheck_spec participants allP,initialCheck_spec,
    certificateCheck_spec T bases basis]
  constructor
  · rintro (((((⟨v,_,label⟩ | ⟨v,_,label,proposed,ne⟩) | ⟨v,_,label,cert⟩) |
      ⟨a,member,v,_,label,cert⟩) | ⟨a,member,v,_,label,guard⟩) | ⟨label,initial⟩)
    · exact .proposal v label
    · exact .echo v label proposed past (safe T B ⟨w.time,past⟩ anchor v) ne
    · exact .ready v label (worldDepth_pos w) cert
    · exact .slow a v label (worldDepth_pos w) member cert
    · exact .fast a v label member guard
    · exact .startup label initial
  · intro step
    cases step with
    | seed member => exact (mem_emptyHist w member).elim
    | proposal v label =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨v,by rw [label]; exact List.mem_cons_self,label⟩))))
    | echo v label proposed _ _ ne =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨v,by rw [label]; exact List.mem_cons_self,label,proposed,ne⟩))))
    | ready v label _ cert =>
      exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨v,by rw [label]; exact List.mem_cons_self,label,cert⟩)))
    | slow a v label _ member cert =>
      exact Or.inl (Or.inl (Or.inr
        ⟨a,member,v,by rw [label]; exact List.mem_cons_of_mem _ List.mem_cons_self,label,cert⟩))
    | fast a v label member guard =>
      exact Or.inl (Or.inr ⟨a,member,v,by rw [label]; exact List.mem_cons_of_mem _ List.mem_cons_self,label,guard⟩)
    | startup label initial => exact Or.inr ⟨label,initial⟩

def rulesCheck (participants : List P) (learners : List V)
    (bases : V → List (List P)) (H₀ : H P V) : Bool :=
  H₀.val.toList.all fun w => match w.event with
    | .none => true
    | .some _ => stepCheck participants learners bases w

theorem rulesCheck_spec (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (anchor : V) (H₀ : H P V) :
    rulesCheck participants learners bases H₀ = true ↔
      Rules emptyHist T κTop B (fun a => a ∈ learners) anchor 1 H₀ := by
  simp only [rulesCheck,List.all_eq_true]
  constructor
  · intro test w member A label
    have checked := test w (mem_toList.mpr member)
    simp only [label] at checked
    exact (stepCheck_spec T B participants allP learners bases basis anchor w
      (H₀.time_hered member)).mp checked
  · intro rules w member
    cases label : w.event with
    | none => rfl
    | some A => exact (stepCheck_spec T B participants allP learners bases basis anchor w
        (H₀.time_hered (mem_toList.mp member))).mpr (rules w (mem_toList.mp member) A label)

theorem protocol_check_spec (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (anchor : V)
    (stable : LocalEnvStable T κTop B) (M : Model (signature V) P) :
    rulesCheck participants learners bases M.history = true ↔
      M ∈ (protocol T B participants allP learners anchor stable).executions :=
  rulesCheck_spec T B participants allP learners bases basis anchor M.history

/-- Append a chosen non-null event when and only when the original local
rule permits that exact event and observed history. -/
def perform (participants : List P) (learners : List V)
    (bases : V → List (List P)) (H₀ : H P V) (p : P) (A : (signature V).EventType) : Option (H P V) :=
  if stepCheck participants learners bases (p,.some A,H₀.val) then
    some (HBB4.Stable.Construction.append H₀ p (.some A)) else none

theorem perform_spec (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (anchor : V)
    (H₀ : H P V) (p : P) (A : (signature V).EventType) :
    perform participants learners bases H₀ p A =
      some (HBB4.Stable.Construction.append H₀ p (.some A)) ↔
      Step emptyHist T κTop B (fun a => a ∈ learners) anchor 1 (p,.some A,H₀.val) := by
  unfold perform
  split
  · rename_i accepted
    exact ⟨fun _ => (stepCheck_spec T B participants allP learners bases basis anchor
      (p,.some A,H₀.val) H₀.hered).mp accepted,fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible; cases impossible
    · intro step
      exact (rejected ((stepCheck_spec T B participants allP learners bases basis anchor
        (p,.some A,H₀.val) H₀.hered).mpr step)).elim

#guard rulesCheck ([0,1,2] : List (Fin 3)) [7,9] (fun _ => [[0,1]])
  (slowPrefix [0,1] 0 1 (7 : Nat) 1000000)

#guard rulesCheck ([0,1,2] : List (Fin 3)) [7,9] (fun _ => [[0,1]])
  (HubFast.fastPrefix [0,1,2] 0 2 (7 : Nat) 1000000)

#guard !(rulesCheck ([0,1,2] : List (Fin 3)) [7,9] (fun _ => [[0,1]])
  (HBB4.Stable.Construction.append
    (singleHist 0 (.some (⟨.propose,[(1000000 : Nat)]⟩ : (signature Nat).EventType)))
    1 (.some ⟨.deliverFast,[(7 : Nat),(1000000 : Nat)]⟩)))

/-- info: 'ModalDistribution.LowerBound.EmptySeedFast.Executable.protocol_check_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_check_spec

end ModalDistribution.LowerBound.EmptySeedFast.Executable
