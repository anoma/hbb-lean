import ModalDistribution.LowerBound.Clocks.HidingClockExclusion

/-! # Enumerating permitted histories requires countably listable payloads

This necessary condition uses only locality and free proposals. It does not
assume correctness, a finite learner type, environment stability, or any
latency bound. Consequently literal computable enumeration of all permitted
histories cannot be demanded for every infinite Lean value type.
-/

namespace ModalDistribution.LowerBound.PayloadEnumerationObstruction

open ModalDistribution.Logic ModalDistribution.Examples.ThyHBB4
open scoped PreHistory

/-- Even a noneffective sequence of finite lists must cover the type. -/
def Listable (A : Type) : Prop := ∃ rows : Nat → List A, ∀ a, ∃ n, a ∈ rows n

variable {S : Signature} {P : Type} [Nonempty P]
variable {σ : ProtocolSignature S}

/-- A countable cover of every permitted finite history on the fixed topology
and correlation. Exact or computable enumerations imply this weaker property. -/
def HistoriesListable (Proto : Protocol S P σ) (T : Topology S P) (κ : Correlation S P) : Prop :=
  ∃ rows : Nat → List (History P S.EventType),
    ∀ H, HidingClockExclusion.model σ T κ H ∈ Proto.executions → ∃ n, H ∈ rows n

def eventValues (w : World P S.EventType) : List S.Value :=
  match w.event with
  | .none => []
  | .some event => event.args

def historyValues (H : History P S.EventType) : List S.Value :=
  H.val.toList.flatMap eventValues

/-- Every value labels a permitted singleton proposal history. -/
theorem singleton_proposal (Proto : Protocol S P σ) (T : Topology S P) (κ : Correlation S P)
    (p : P) (v : S.Value) :
    HidingClockExclusion.model σ T κ (singleHist p (.some ⟨σ.proposeSymb,[v]⟩)) ∈
      Proto.executions := by
  have empty : HidingClockExclusion.model σ T κ emptyHist ∈ Proto.executions := by
    apply Proto.local_closure
    intro w member
    exact (mem_emptyHist w member).elim
  apply Proto.propose_free (HidingClockExclusion.model σ T κ emptyHist)
    (HidingClockExclusion.model σ T κ (singleHist p (.some ⟨σ.proposeSymb,[v]⟩)))
    empty rfl rfl (p,.some ⟨σ.proposeSymb,[v]⟩,PreHistory.empty) v rfl
  intro w
  change w ∈ (singleHist p (.some ⟨σ.proposeSymb,[v]⟩)).val ↔
    w ∈ (emptyHist : History P S.EventType).val ∨ w = (p,.some ⟨σ.proposeSymb,[v]⟩,PreHistory.empty)
  rw [mem_singleHist]
  exact ⟨Or.inr,fun alternatives => alternatives.resolve_left (mem_emptyHist w)⟩

/-- A history enumerator induces a payload enumeration by reading event arguments. -/
theorem values_listable (Proto : Protocol S P σ) (T : Topology S P) (κ : Correlation S P)
    (listed : HistoriesListable Proto T κ) : Listable S.Value := by
  classical
  obtain ⟨rows,covers⟩ := listed
  let p : P := Classical.ofNonempty
  refine ⟨fun n => (rows n).flatMap historyValues,?_⟩
  intro v
  let H : History P S.EventType := singleHist p (.some ⟨σ.proposeSymb,[v]⟩)
  obtain ⟨n,member⟩ := covers H (singleton_proposal Proto T κ p v)
  refine ⟨n,List.mem_flatMap.mpr ⟨H,member,?_⟩⟩
  change v ∈ [v]
  exact List.mem_singleton.mpr rfl

/-- The type of Boolean functions on Nat × Nat has no countable finite-list cover. -/
theorem bool_functions_not_listable : ¬ Listable ((Nat × Nat) → Bool) := by
  rintro ⟨rows,covers⟩
  let diagonal : (Nat × Nat) → Bool := fun ij =>
    match (rows ij.1)[ij.2]? with
    | none => false
    | some f => !(f ij)
  obtain ⟨n,member⟩ := covers diagonal
  obtain ⟨j,found⟩ := List.getElem?_of_mem member
  have equation : diagonal (n,j) = !(diagonal (n,j)) := by
    change (match (rows n)[j]? with | none => false | some f => !(f (n,j))) = _
    rw [found]
  cases value : diagonal (n,j) <;> simp [value] at equation

/-- The requested enumerability is impossible on this explicit infinite
payload type, independently of every protocol guarantee other than proposal freedom. -/
theorem no_enumerable_protocol
    (Proto : Protocol S P σ) (T : Topology S P) (κ : Correlation S P)
    (unlistable : ¬ Listable S.Value) : ¬ HistoriesListable Proto T κ :=
  fun listed => unlistable (values_listable Proto T κ listed)

/-- info: 'ModalDistribution.LowerBound.PayloadEnumerationObstruction.values_listable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms values_listable

/-- info: 'ModalDistribution.LowerBound.PayloadEnumerationObstruction.bool_functions_not_listable' depends on axioms:
  [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms bool_functions_not_listable

end ModalDistribution.LowerBound.PayloadEnumerationObstruction
