import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryDiagramIso

/-! # Recovering actual labels from a unary diagram

The diagram stores the learner index of each proper slow label and omits
only its payload, which is supplied by the family's unary condition. An
auxiliary-label list and the family's payload therefore reconstruct every
actual label. This discharges the label premise of finite diagram transport.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryLabelTransport

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram
open FiniteUnaryDiagramIso

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

def decode (own : V) (learners : List V) (aux : List (Label V)) : LabelCode → Option (Label V)
  | .null => some .none
  | .proposal => some (.some ⟨.propose,[own]⟩)
  | .slow index => (learners[index]?).map fun a => .some ⟨.deliverSlow,[a,own]⟩
  | .auxiliary index => aux[index]?

theorem decode_spec (own : V) (learners : List V) (history : H P V)
    (unary : Unary history own) (slow : OnlyProtectedSlow history learners)
    {w : W P V} (member : w ∈ history.val) :
    decode own learners (auxiliary history) (labelCode learners history w.event) = some w.event := by
  have auxiliaryCase {label : Label V} (equal : w.event = label) (aux : isAuxiliary label = true) :
      decode own learners (auxiliary history) (.auxiliary (position (auxiliary history) label)) = some label := by
    have present : label ∈ auxiliary history := by
      have own : isAuxiliary w.event = true := by rw [equal]; exact aux
      simpa only [equal] using auxiliary_mem history member own
    exact position_get (auxiliary history) present
  have proposalCase (v : V) (equal : w.event = .some ⟨.propose,[v]⟩) :
      decode own learners (auxiliary history)
        (labelCode learners history (.some ⟨.propose,[v]⟩)) = some (.some ⟨.propose,[v]⟩) := by
    have value := unary.1 w member v equal
    rw [value]
    rfl
  have slowCase (a v : V) (equal : w.event = .some ⟨.deliverSlow,[a,v]⟩) :
      decode own learners (auxiliary history)
        (labelCode learners history (.some ⟨.deliverSlow,[a,v]⟩)) = some (.some ⟨.deliverSlow,[a,v]⟩) := by
    have value := unary.2 w member a v equal
    have present := slow w member a v equal
    simp only [labelCode,decode,position_get learners present,value]
    rfl
  cases label : w.event with
  | none => rfl
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => exact auxiliaryCase label rfl
    | cons a rest =>
      cases rest with
      | nil => first | exact proposalCase a label | exact auxiliaryCase label rfl
      | cons b tail =>
        cases tail with
        | nil => first | exact slowCase a b label | exact auxiliaryCase label rfl
        | cons c tail => exact auxiliaryCase label rfl

omit [DecidableEq V] in
theorem decode_map (sourceValue targetValue : V) (learners : List V)
    (sourceAux targetAux : List (Label V)) (rename : Label V → Label V)
    (null : rename .none = .none)
    (proposal : rename (.some ⟨.propose,[sourceValue]⟩) = .some ⟨.propose,[targetValue]⟩)
    (slow : ∀ a ∈ learners,
      rename (.some ⟨.deliverSlow,[a,sourceValue]⟩) = .some ⟨.deliverSlow,[a,targetValue]⟩)
    (aux : sourceAux.map rename = targetAux) (code : LabelCode) :
    (decode sourceValue learners sourceAux code).map rename = decode targetValue learners targetAux code := by
  cases code with
  | null => exact congrArg some null
  | proposal => exact congrArg some proposal
  | slow index =>
    cases found : learners[index]? with
    | none => simp only [decode,found]; rfl
    | some a =>
      simp only [decode,found]
      exact congrArg some (slow a (List.mem_of_getElem? found))
  | auxiliary index =>
    simp only [decode,← aux,List.getElem?_map]

theorem labels (participants : List P) (learners : List V)
    (source target : H P V) (sourceRoots targetRoots : List (W P V))
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue) (targetUnary : Unary target targetValue)
    (sourceSlow : OnlyProtectedSlow source learners) (targetSlow : OnlyProtectedSlow target learners)
    (rename : Label V → Label V) (null : rename .none = .none)
    (proposal : rename (.some ⟨.propose,[sourceValue]⟩) = .some ⟨.propose,[targetValue]⟩)
    (slow : ∀ a ∈ learners,
      rename (.some ⟨.deliverSlow,[a,sourceValue]⟩) = .some ⟨.deliverSlow,[a,targetValue]⟩)
    (aux : (auxiliary source).map rename = auxiliary target)
    {w : W P V} (member : w ∈ source.val) :
    (mapWorld source target w).event = rename w.event := by
  have equality := decode_map sourceValue targetValue learners (auxiliary source) (auxiliary target)
    rename null proposal slow aux (labelCode learners source w.event)
  rw [decode_spec sourceValue learners source sourceUnary sourceSlow member,Option.map_some] at equality
  rw [labelCodes same member,
    decode_spec targetValue learners target targetUnary targetSlow (mapWorld_mem (same_count same) member)] at equality
  exact (Option.some.inj equality).symm

theorem realized (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (source target : H P V) (sourceRoots targetRoots : List (W P V))
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue) (targetUnary : Unary target targetValue)
    (sourceSlow : OnlyProtectedSlow source learners) (targetSlow : OnlyProtectedSlow target learners)
    (rename : Label V ≃ Label V) (null : rename.toFun .none = .none)
    (proposal : rename.toFun (.some ⟨.propose,[sourceValue]⟩) = .some ⟨.propose,[targetValue]⟩)
    (slow : ∀ a ∈ learners,
      rename.toFun (.some ⟨.deliverSlow,[a,sourceValue]⟩) = .some ⟨.deliverSlow,[a,targetValue]⟩)
    (aux : (auxiliary source).map rename.toFun = auxiliary target) :
    ∃ f : HistoryListAutomorphism.ListIso (W P V),
      ∀ w ∈ source.val, FiniteSeedSyntax.normalize f rename w = mapWorld source target w :=
  FiniteUnaryDiagramIso.realized allP same rename
    (fun _ member => labels participants learners source target sourceRoots targetRoots same
      sourceValue targetValue sourceUnary targetUnary sourceSlow targetSlow rename.toFun
      null proposal slow aux member)

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryLabelTransport.realized' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realized

end ModalDistribution.LowerBound.FiniteUnaryLabelTransport
