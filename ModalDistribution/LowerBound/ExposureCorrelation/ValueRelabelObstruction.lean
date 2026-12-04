import ModalDistribution.LowerBound.Recovery.FrozenRecoveryEnvironment

/-! # What exposure invariance does and does not imply for value relabeling

Injective relabeling preserves the set of sequential participants, hence every
exposure-based correlation. A noninjective compression need not do so. The
example below maps two distinct concurrent proposals by one participant to one
identical tuple; after compression that participant is sequential.

This refutes the naive correlation-preservation lemma for binary compression.
It does not assert that the optimized delivery depths differ.
-/

namespace ModalDistribution.LowerBound.ValueRelabelObstruction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open scoped Formula PreHistory

section Generic

variable {P V : Type}

theorem exposure_relabel
    {κ : Correlation (signature V) P}
    (exposure : HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ)
    (f : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType)
    (injective : Function.Injective f) (p : P) (h : PreHistory P (signature V).EventType) :
    κ p (HistoryRelabel.history f h) = κ p h :=
  exposure p _ _ (HistoryRelabel.sequential_iff f injective h)

end Generic

namespace Compression

abbrev V := Fin 3
abbrev P := Unit
abbrev E := (signature V).EventType
abbrev H := PreHistory P E
abbrev W := World P E

def value (v : V) : V := if v = 1 then 1 else 0

def label : MaybeEvent E → MaybeEvent E
  | .none => .none
  | .some e => .some ⟨e.sym,e.args.map value⟩

def left : W := ((),.some ⟨.propose,[(0 : V)]⟩,.mk [])
def right : W := ((),.some ⟨.propose,[(2 : V)]⟩,.mk [])
def history : H := .mk [left,right]

theorem history_valid : isHereditarilyTransitive history :=
  (unionHist (singleHist (E := E) () (.some ⟨.propose,[(0 : V)]⟩))
    (singleHist (E := E) () (.some ⟨.propose,[(2 : V)]⟩))).hered

theorem original_nonsequential : ¬ isSequential () history := by
  intro seq
  have l : left ∈ history := List.mem_cons_self
  have r : right ∈ history := List.mem_cons_of_mem _ List.mem_cons_self
  rcases seq left right l r rfl rfl with h | h | h
  · exact List.not_mem_nil h
  · exact List.not_mem_nil h
  · have vals := congrArg Signature.Event.args (MaybeEvent.some.inj (congrArg World.event h))
    exact (by decide : (0 : V) ≠ 2) (List.cons.inj vals).1

theorem compressed_sequential : isSequential () (HistoryRelabel.history label history) := by
  have mapped : HistoryRelabel.history label history = (.mk [left,left] : H) := by
    simp [HistoryRelabel.history,history,label,left,right,value]
    exact ⟨⟨0, rfl, rfl⟩, ⟨2, rfl, rfl⟩⟩
  rw [mapped]
  intro s t hs ht _ _
  have es : s = left := by change s ∈ [left,left] at hs; simpa using hs
  have et : t = left := by change t ∈ [left,left] at ht; simpa using ht
  exact Or.inr (Or.inr (es.trans et.symm))

def κ : Correlation (signature V) P := fun _ h _ _ => isSequential () h

theorem exposure : HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ := by
  intro p h k same
  funext a b
  exact propext (same ())

theorem correlation_changes :
    κ () (HistoryRelabel.history label history) (0 : V) (0 : V) ∧
      ¬ κ () history (0 : V) (0 : V) :=
  ⟨compressed_sequential,original_nonsequential⟩

end Compression

/-- info: 'ModalDistribution.LowerBound.ValueRelabelObstruction.Compression.correlation_changes' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Compression.correlation_changes

end ModalDistribution.LowerBound.ValueRelabelObstruction
