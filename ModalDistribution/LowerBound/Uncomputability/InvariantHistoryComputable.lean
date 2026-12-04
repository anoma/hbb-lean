import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryOptimality
import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityMachines

/-! # Total finite-history evaluation of the invariant computation clock -/

namespace ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable

open scoped PreHistory

def nonnullb : MaybeEvent Sig.EventType → Bool
  | .none => false
  | .some _ => true

theorem nonnullb_eq_true (e : MaybeEvent Sig.EventType) :
    nonnullb e = true ↔ e ≠ † := by
  cases e <;> simp [nonnullb]

def triggerb (h : Past) : Bool :=
  h.toList.any fun w => nonnullb w.event &&
    w.time.toList.any fun u => decide (u.place = (2 : P)) && nonnullb u.event

theorem triggerb_eq_true (h : Past) : triggerb h = true ↔ Trigger h := by
  simp only [triggerb,List.any_eq_true,Bool.and_eq_true,nonnullb_eq_true,
    decide_eq_true_eq,mem_toList,Trigger]

def evidenceb (test : Nat → Bool) (h : Past) : Bool :=
  h.toList.any fun w => (List.range (worldDepth w + 1)).any test

theorem evidenceb_eq_true (test : Nat → Bool) (h : Past) :
    evidenceb test h = true ↔ Evidence (fun n => test n = true) h := by
  simp only [evidenceb,List.any_eq_true,List.mem_range,mem_toList]
  constructor
  · rintro ⟨w,hw,n,hn,hit⟩
    exact ⟨w,hw,n,by omega,hit⟩
  · rintro ⟨w,hw,n,hn,hit⟩
    exact ⟨w,hw,n,by omega,hit⟩

def gateb (test : Nat → Bool) (h : Past) : Bool := !triggerb h || evidenceb test h

theorem gateb_eq_true (test : Nat → Bool) (h : Past) :
    gateb test h = true ↔ Gate (fun n => test n = true) h := by
  simp only [gateb,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    evidenceb_eq_true,Gate]
  exact or_congr (not_congr (triggerb_eq_true h)) Iff.rfl

def clockb (test : Nat → Bool) (h : Past) : Bool :=
  gateb test h && h.toList.attach.all (fun w => clockb test w.val.time)
termination_by PreHistory.height h
decreasing_by
  exact PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem (mem_toList.mp w.property))

theorem clockb_eq_true (test : Nat → Bool) (h : Past) :
    clockb test h = true ↔ K (fun n => test n = true) h := by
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

def correlationb (test : Nat → Bool) (_observer : P) (h : Past) (a b : V) : Bool :=
  decide (a = b) || (decide (a.val < 3) && decide (b.val < 3) && clockb test h)

theorem correlationb_eq_true (test : Nat → Bool) (p : P) (h : Past) (a b : V) :
    correlationb test p h a b = true ↔ κ (fun n => test n = true) p h a b := by
  simp only [correlationb,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    clockb_eq_true,κ,Core]
  exact or_congr Iff.rfl and_assoc

namespace Machines

abbrev Program := HistoryOptimalityObstruction.Machines.Program
abbrev test := HistoryOptimalityObstruction.Machines.test
abbrev Halts := HistoryOptimalityObstruction.Machines.Halts

def rule (program : Program) (input : List Bool) (p : P) (h : Past) (a b : V) : Bool :=
  correlationb (test program input) p h a b

theorem rule_correct (program : Program) (input : List Bool) (p : P) (h : Past) (a b : V) :
    rule program input p h a b = true ↔ κ (fun n => test program input n = true) p h a b :=
  correlationb_eq_true (test program input) p h a b

theorem rule_invariant (program : Program) (input : List Bool) :
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.Invariant
      (κ (fun n => test program input n = true)) := invariant _

theorem rule_stable (program : Program) (input : List Bool) :
    HBB4.Local.Hiding.EnvStable T (κ (fun n => test program input n = true)) 1 := stable _

theorem rule_tickInvariant (program : Program) (input : List Bool) :
    HBB4.Local.Hiding.TickInvariant (κ (fun n => test program input n = true)) := tickInvariant _

end Machines

open HBB4.Stable.Construction (append)

/-- The trigger has depth two; computation evidence is an unrelated null chain. -/
def sample (n : Nat) : H :=
  unionHist (padding (n+1))
    (append (singleHist (2 : P) (.some ⟨.propose,[(0 : V)]⟩))
      0 (.some ⟨.echo,[(0 : V)]⟩))

/-- info: false -/
#guard_msgs in
#eval correlationb (fun _ => false) 0 (sample 6).val 0 1

/-- info: true -/
#guard_msgs in
#eval correlationb (fun n => decide (n = 6)) 0 (sample 6).val 0 1

/-- info: false -/
#guard_msgs in
#eval correlationb (fun n => decide (n = 6)) 0 (sample 3).val 0 1

/-- info: true -/
#guard_msgs in
#eval Machines.rule HistoryOptimalityObstruction.Machines.halt [] 0 (sample 6).val 0 1

/-- info: false -/
#guard_msgs in
#eval Machines.rule HistoryOptimalityObstruction.Machines.loop [] 0 (sample 6).val 0 1

/-- The reduction's finite queries agree whenever the bounded tests agree
below the height of the supplied raw prehistory. -/
theorem evidence_congr_below_height (R₀ R₁ : Nat → Prop) (h : Past)
    (same : ∀ n, n < PreHistory.height h → (R₀ n ↔ R₁ n)) :
    Evidence R₀ h ↔ Evidence R₁ h := by
  constructor <;> rintro ⟨w,hw,n,hn,hit⟩
  · have lt := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hw)
    change PreHistory.height w.time < PreHistory.height h at lt
    have bound : n < PreHistory.height h := by
      change n ≤ PreHistory.height w.time at hn
      omega
    exact ⟨w,hw,n,hn,(same n bound).mp hit⟩
  · have lt := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hw)
    change PreHistory.height w.time < PreHistory.height h at lt
    have bound : n < PreHistory.height h := by
      change n ≤ PreHistory.height w.time at hn
      omega
    exact ⟨w,hw,n,hn,(same n bound).mpr hit⟩

theorem clock_congr_below_height (R₀ R₁ : Nat → Prop) (h : Past)
    (same : ∀ n, n < PreHistory.height h → (R₀ n ↔ R₁ n)) : K R₀ h ↔ K R₁ h := by
  have go : ∀ h : Past, (∀ n, n < PreHistory.height h → (R₀ n ↔ R₁ n)) →
      (K R₀ h ↔ K R₁ h) := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih same
    rw [K_iff,K_iff]
    have gates : Gate R₀ h ↔ Gate R₁ h :=
      or_congr Iff.rfl (evidence_congr_below_height R₀ R₁ h same)
    refine and_congr gates ⟨?_,?_⟩
    · intro all w hw
      have hb := History.happensBefore_of_mem hw
      exact (ih w.time hb (fun n hn => same n (Nat.lt_trans hn
        (PreHistory.height_lt_of_happensBefore hb)))).mp (all w hw)
    · intro all w hw
      have hb := History.happensBefore_of_mem hw
      exact (ih w.time hb (fun n hn => same n (Nat.lt_trans hn
        (PreHistory.height_lt_of_happensBefore hb)))).mpr (all w hw)
  exact go h same

theorem finite_cutoff (k : Nat) (p : P) (h : Past) (bound : PreHistory.height h ≤ k) :
    κ (fun n => k ≤ n) p h = κ (fun _ => False) p h := by
  have clock : K (fun n => k ≤ n) h ↔ K (fun _ => False) h :=
    clock_congr_below_height _ _ h (by
      intro n hn
      have lt : n < k := Nat.lt_of_lt_of_le hn bound
      exact ⟨fun ge => by omega,False.elim⟩)
  funext a b
  apply propext
  unfold κ
  rw [clock]

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.correlationb_eq_true' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correlationb_eq_true

end ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable
