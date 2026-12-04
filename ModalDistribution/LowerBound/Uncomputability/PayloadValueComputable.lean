import ModalDistribution.LowerBound.Uncomputability.PayloadValueScope
import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryComputable

/-! # A total executable evaluator for the three-payload clock -/

namespace ModalDistribution.LowerBound.PayloadHistoryClock.Values.Computable

open scoped PreHistory

local instance : DecidableEq Sig.Value := inferInstanceAs (DecidableEq (Fin 6))

def proposalb (e : MaybeEvent Sig.EventType) (v : V) : Bool :=
  match e with
  | .some ⟨.propose,args⟩ => decide (args = [v])
  | _ => false

theorem proposalb_eq_true (e : MaybeEvent Sig.EventType) (v : V) :
    proposalb e v = true ↔ e = .some ⟨.propose,[v]⟩ := by
  cases e with
  | none => simp [proposalb]
  | some e =>
    rcases e with ⟨s,args⟩
    cases s <;> simp [proposalb]
    exact Iff.rfl

def proposedb (h : Past) (v : V) : Bool := h.toList.any fun w => proposalb w.event v

theorem proposedb_eq_true (h : Past) (v : V) : proposedb h v = true ↔ Proposed h v := by
  simp only [proposedb,List.any_eq_true,proposalb_eq_true,mem_toList,Proposed]

def threeb (h : Past) : Bool :=
  (List.finRange 6).any fun a => (List.finRange 6).any fun b => (List.finRange 6).any fun c =>
    decide (a ≠ b ∧ a ≠ c ∧ b ≠ c) && proposedb h a && proposedb h b && proposedb h c

theorem threeb_eq_true (h : Past) : threeb h = true ↔ Three h := by
  have mem (v : V) : v ∈ List.finRange 6 := List.mem_ofFn.mpr ⟨v,rfl⟩
  simp only [threeb,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,proposedb_eq_true,mem,
    true_and,Three]
  constructor
  · rintro ⟨a,b,c,⟨⟨⟨ab,ac,bc⟩,pa⟩,pb⟩,pc⟩
    exact ⟨a,b,c,ab,ac,bc,pa,pb,pc⟩
  · rintro ⟨a,b,c,ab,ac,bc,pa,pb,pc⟩
    exact ⟨a,b,c,⟨⟨⟨ab,ac,bc⟩,pa⟩,pb⟩,pc⟩

abbrev triggerb := InvariantHistoryOptimality.Computable.triggerb

def gateb (h : Past) : Bool := !triggerb h || threeb h

theorem gateb_eq_true (h : Past) : gateb h = true ↔ Gate Three h := by
  simp only [gateb,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,threeb_eq_true,Gate]
  exact or_congr (not_congr (InvariantHistoryOptimality.Computable.triggerb_eq_true h)) Iff.rfl

def clockb (h : Past) : Bool :=
  gateb h && h.toList.attach.all (fun w => clockb w.val.time)
termination_by PreHistory.height h
decreasing_by
  exact PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem (mem_toList.mp w.property))

theorem clockb_eq_true (h : Past) : clockb h = true ↔ K Three h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  rw [clockb,Bool.and_eq_true,gateb_eq_true,K_iff]
  refine and_congr Iff.rfl ?_
  simp only [List.all_eq_true]
  constructor
  · intro all w hw
    let w' : {u // u ∈ h.toList} := ⟨w,mem_toList.mpr hw⟩
    exact (ih w.time (History.happensBefore_of_mem hw)).mp
      (all w' (List.mem_attach _ _))
  · intro all w _
    have hw := mem_toList.mp w.property
    exact (ih w.val.time (History.happensBefore_of_mem hw)).mpr (all w.val hw)

def correlationb (_observer : P) (h : Past) (a b : V) : Bool :=
  decide (a = b) || (decide (a.val < 3) && decide (b.val < 3) && clockb h)

theorem correlationb_eq_true (p : P) (h : Past) (a b : V) :
    correlationb p h a b = true ↔ κ Three p h a b := by
  simp only [correlationb,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,clockb_eq_true,κ,
    Core,InvariantHistoryOptimality.Core]
  exact or_congr Iff.rfl and_assoc

/-- info: false -/
#guard_msgs in
#eval correlationb 0 Scope.small.val 0 1

/-- info: true -/
#guard_msgs in
#eval correlationb 0 Scope.large.val 0 1

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.Computable.correlationb_eq_true' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correlationb_eq_true

end ModalDistribution.LowerBound.PayloadHistoryClock.Values.Computable
