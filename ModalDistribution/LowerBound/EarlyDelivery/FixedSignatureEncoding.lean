import ModalDistribution.LowerBound.SyntaxTransport.HistoryRelabel
import ModalDistribution.LowerBound.FuseLowerBound.Statement
import ModalDistribution.LowerBound.HBB4Analysis.BudgetDepth

/-! # Helper atoms in a fixed abstract event signature

Arity separates protocol atoms even when proposal and delivery use the same
symbol. The alphabet consists exactly of well-formed protocol atoms; no inverse
is asserted for arbitrary malformed event labels.
-/
namespace ModalDistribution.LowerBound.FixedSignatureEncoding
open ModalDistribution.Logic
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open scoped PreHistory

inductive Atom (V : Type) where
  | propose (v : V)
  | echo (v : V)
  | vote (n : Nat) (l v : V)
  | deliver (l v : V)

def canonical {V : Type} : Atom V → (BudgetDepth.Rounds.signature V).EventType
  | .propose v => ⟨.propose,[v]⟩
  | .echo v => ⟨.echo,[v]⟩
  | .vote n l v => ⟨.vote n,[l,v]⟩
  | .deliver l v => ⟨.deliverSlow,[l,v]⟩

 theorem canonical_injective {V : Type} : Function.Injective (canonical (V := V)) := by
  intro a b he
  cases a <;> cases b <;> simp [canonical] at he
  all_goals simp_all
  exact BudgetDepth.Rounds.EventSymbol.vote.inj he.1

 def canonicalLabel {V : Type} : MaybeEvent (Atom V) → MaybeEvent (BudgetDepth.Rounds.signature V).EventType
  | .none => .none
  | .some a => .some (canonical a)

 theorem canonicalLabel_injective {V : Type} : Function.Injective (canonicalLabel (V := V)) := by
  intro a b he
  cases a with
  | none => cases b <;> cases he <;> rfl
  | some a =>
    cases b with
    | none => cases he
    | some b => exact congrArg MaybeEvent.some (canonical_injective (MaybeEvent.some.inj he))

variable {S : Signature} {P : Type}

def encode (σ : ProtocolSignature S) : Atom S.Value → S.EventType
  | .propose v => ⟨σ.proposeSymb,[v]⟩
  | .echo v => ⟨σ.proposeSymb,[v,v,v]⟩
  | .vote n l v => ⟨σ.proposeSymb,[l,v] ++ List.replicate (n+2) v⟩
  | .deliver l v => ⟨σ.deliverSymb,[l,v]⟩

 theorem injective (σ : ProtocolSignature S) : Function.Injective (encode σ) := by
  intro a b he
  have hlen := congrArg (fun e : S.EventType => e.args.length) he
  have hargs := congrArg Signature.Event.args he
  cases a <;> cases b <;> simp only [encode,List.length_append,List.length_cons,
    List.length_nil,List.length_replicate] at hlen hargs
  all_goals try omega
  all_goals simp only [List.cons_append,List.nil_append,List.cons.injEq,
    and_true] at hargs
  all_goals first | (congr 1 <;> simp_all) | simp_all

 def label (σ : ProtocolSignature S) : MaybeEvent (Atom S.Value) → MaybeEvent S.EventType
  | .none => .none
  | .some a => .some (encode σ a)

 theorem label_injective (σ : ProtocolSignature S) : Function.Injective (label σ) := by
  intro a b he
  cases a with
  | none => cases b <;> cases he <;> rfl
  | some a =>
    cases b with
    | none => cases he
    | some b => exact congrArg MaybeEvent.some (injective σ (MaybeEvent.some.inj he))

 def encodeHistory (σ : ProtocolSignature S) : History P (Atom S.Value) → History P S.EventType :=
  HistoryRelabel.map (label σ)

 theorem history_injective (σ : ProtocolSignature S) :
    Function.Injective (HistoryRelabel.history (P := P) (label σ)) :=
  HistoryRelabel.history_injective (label σ) (label_injective σ)

 theorem world_injective (σ : ProtocolSignature S) :
    Function.Injective (HistoryRelabel.world (P := P) (label σ)) :=
  HistoryRelabel.world_injective (label σ) (label_injective σ)

 theorem membership (σ : ProtocolSignature S) (H : PreHistory P (Atom S.Value))
    (t : World P (Atom S.Value)) :
    HistoryRelabel.world (label σ) t ∈ HistoryRelabel.history (label σ) H ↔ t ∈ H :=
  HistoryRelabel.mem_world_iff (label σ) (label_injective σ) H t

 theorem accessible (σ : ProtocolSignature S) (s t : World P (Atom S.Value)) :
    HistoryRelabel.world (label σ) s ≪ HistoryRelabel.world (label σ) t ↔ s ≪ t :=
  HistoryRelabel.accessible_iff (label σ) (label_injective σ) s t

 theorem sequential (σ : ProtocolSignature S) (H : PreHistory P (Atom S.Value)) (p : P) :
    isSequential (Event := S.EventType) p (HistoryRelabel.history (label σ) H) ↔
      isSequential (Event := Atom S.Value) p H :=
  HistoryRelabel.sequential_iff (label σ) (label_injective σ) H p

 theorem depth (σ : ProtocolSignature S) (t : World P (Atom S.Value)) :
    PreHistory.height (HistoryRelabel.world (label σ) t).time = PreHistory.height t.time :=
  HistoryRelabel.height (label σ) t.time

/-- Every actual non-null label has one of the displayed protocol forms. -/
def WellFormed (σ : ProtocolSignature S) (H : History P S.EventType) : Prop :=
  ∀ t ∈ H.val, ∀ E, t.event = .some E → ∃ a : Atom S.Value, encode σ a = E

noncomputable def decodeHistory (σ : ProtocolSignature S) :
    History P S.EventType → History P (Atom S.Value) := HistoryRelabel.map (HistoryRelabel.inverse (label σ))

/-- The inverse holds on the exact source alphabet, including null worlds. -/
theorem decode_encode (σ : ProtocolSignature S) (H : History P (Atom S.Value)) :
    (decodeHistory σ (encodeHistory σ H)).val = H.val :=
  HistoryRelabel.history_left_inverse (label σ) (label_injective σ) H.val

/-- Malformed labels are excluded explicitly, so no success-shaped decoder is assumed. -/
theorem encode_decode (σ : ProtocolSignature S) (H : History P S.EventType)
    (hH : WellFormed σ H) : (encodeHistory σ (decodeHistory σ H)).val = H.val := by
  change HistoryRelabel.history (label σ)
    (HistoryRelabel.history (HistoryRelabel.inverse (label σ)) H.val) = H.val
  rw [HistoryRelabel.history_comp]
  apply HistoryRelabel.eq_self_on _ H.val H.hered
  intro t ht
  apply HistoryRelabel.inverse_on_range
  cases he : t.event with
  | none => exact ⟨.none,rfl⟩
  | some E =>
    obtain ⟨a,ha⟩ := hH t ht E he
    exact ⟨.some a,congrArg MaybeEvent.some ha⟩

 theorem possible (σ : ProtocolSignature S) (h k : PreHistory P (Atom S.Value)) :
    HistoryRelabel.history (label σ) h ⪯ HistoryRelabel.history (label σ) k ↔ h ⪯ k :=
  HistoryRelabel.possible_iff (label σ) (label_injective σ) h k

/-- Certificates retain the signers and the exact atom, rather than only a label count. -/
theorem certificate (σ : ProtocolSignature S) (T : S.Value → Semifilter P) (l : S.Value)
    (h : PreHistory P (Atom S.Value)) (a : Atom S.Value) :
    (∃ Q ∈ (T l).quorums, ∀ p ∈ Q,
      ∃ t ∈ HistoryRelabel.history (label σ) h,
        t.place = p ∧ t.event = .some (encode σ a)) ↔
    (∃ Q ∈ (T l).quorums, ∀ p ∈ Q,
      ∃ t ∈ h, t.place = p ∧ t.event = .some a) := by
  constructor
  · rintro ⟨Q,hQ,hall⟩
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨t,ht,htp,hte⟩ := hall p hp
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (label σ) h t).mp ht
    exact ⟨s,hs,htp,label_injective σ hte⟩
  · rintro ⟨Q,hQ,hall⟩
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨t,ht,htp,hte⟩ := hall p hp
    exact ⟨HistoryRelabel.world (label σ) t,HistoryRelabel.mem_map _ ht,htp,
      by change label σ t.event = _; rw [hte]; rfl⟩

end ModalDistribution.LowerBound.FixedSignatureEncoding
