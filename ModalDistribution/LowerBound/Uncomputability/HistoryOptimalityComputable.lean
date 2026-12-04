import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityObstruction

namespace ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable

open Finite
open scoped PreHistory

local instance : DecidableEq Sig.EventSymb :=
  (inferInstance : DecidableEq BudgetDepth.Rounds.EventSymbol)
local instance : DecidableEq Sig.Value := (inferInstance : DecidableEq (Fin 2))

private def eventDecidableEq : DecidableEq Sig.EventType := fun a b => by
  cases a with
  | mk sa xa =>
    cases b with
    | mk sb xb =>
      by_cases hs : sa = sb
      · subst sb
        by_cases hx : xa = xb
        · subst xb; exact isTrue rfl
        · exact isFalse (fun h => hx (congrArg Signature.Event.args h))
      · exact isFalse (fun h => hs (congrArg Signature.Event.sym h))

local instance : DecidableEq Sig.EventType := eventDecidableEq

deriving instance DecidableEq for MaybeEvent
attribute [-instance] instDecidableEqMaybeEvent
local instance {E : Type} [DecidableEq E] : DecidableEq (MaybeEvent E) := instDecidableEqMaybeEvent

/-- Equality of finite lists with comparisons restricted to their members. -/
private def listDecEq {A : Type} (xs ys : List A)
    (cmp : ∀ x ∈ xs, ∀ y ∈ ys, Decidable (x = y)) : Decidable (xs = ys) :=
  match xs,ys with
  | [],[] => isTrue rfl
  | [],_ :: _ => isFalse (by intro h; cases h)
  | _ :: _,[] => isFalse (by intro h; cases h)
  | x :: xt,y :: yt =>
    match cmp x (List.mem_cons_self) y (List.mem_cons_self) with
    | isFalse hn => isFalse (fun he => hn (List.cons.inj he).1)
    | isTrue he =>
      match listDecEq xt yt (fun a ha b hb => cmp a (List.mem_cons_of_mem x ha)
          b (List.mem_cons_of_mem y hb)) with
      | isFalse hn => isFalse (fun h => hn (List.cons.inj h).2)
      | isTrue ht => isTrue (by rw [he,ht])
termination_by xs.length

/-- Literal finite-history equality compares authors, optional event labels,
and recursively the stored predecessor lists. -/
private def historyDecEq (h k : PreHistory P Sig.EventType) : Decidable (h = k) := by
  cases h with
  | mk xs =>
    cases k with
    | mk ys =>
      have cmp : ∀ t ∈ xs, ∀ u ∈ ys, Decidable (t = u) := by
        intro t ht u hu
        rcases t with ⟨pt,et,htime⟩
        rcases u with ⟨pu,eu,utime⟩
        have dp : Decidable (pt = pu) := inferInstance
        cases dp with
        | isFalse hn => exact isFalse (fun h => hn (congrArg Prod.fst h))
        | isTrue he =>
          subst pu
          have de : Decidable (et = eu) := inferInstance
          cases de with
          | isFalse hn => exact isFalse (fun h => hn (congrArg World.event h))
          | isTrue he =>
            subst eu
            cases historyDecEq htime utime with
            | isFalse hn => exact isFalse (fun h => hn (congrArg World.time h))
            | isTrue he => exact isTrue (by rw [he])
      cases listDecEq xs ys cmp with
      | isFalse hn => exact isFalse (fun he => hn (PreHistory.mk.inj he))
      | isTrue he => exact isTrue (congrArg PreHistory.mk he)
termination_by PreHistory.height h
decreasing_by
  exact PreHistory.height_lt_of_happensBefore ⟨_,_,ht⟩

local instance : DecidableEq (PreHistory P Sig.EventType) := historyDecEq

def sequentialb (p : P) (h : PreHistory P Sig.EventType) : Bool :=
  h.toList.all fun t => h.toList.all fun u =>
    decide (t.place = p → u.place = p →
      t ∈ u.time.toList ∨ u ∈ t.time.toList ∨ t = u)

theorem sequentialb_eq_true (p : P) (h : PreHistory P Sig.EventType) :
    sequentialb p h = true ↔ isSequential p h := by
  simp only [sequentialb,List.all_eq_true,decide_eq_true_eq,mem_toList]
  constructor
  · intro all t u ht hu hp hq
    exact all t ht u hu hp hq
  · intro seq t ht u hu hp hq
    exact seq t u ht hu hp hq

def evidenceb (test : Nat → Bool) (h : PreHistory P Sig.EventType) : Bool :=
  h.toList.any fun t => (List.range (worldDepth t + 1)).any test

theorem evidenceb_eq_true (test : Nat → Bool) (h : PreHistory P Sig.EventType) :
    evidenceb test h = true ↔ Evidence (fun n => test n = true) h := by
  simp only [evidenceb,List.any_eq_true,List.mem_range,mem_toList]
  constructor
  · rintro ⟨t,ht,n,hn,hr⟩
    exact ⟨t,ht,n,by omega,hr⟩
  · rintro ⟨t,ht,n,hn,hr⟩
    exact ⟨t,ht,n,by omega,hr⟩

def shallowb (h : PreHistory P Sig.EventType) : Bool :=
  h.toList.any fun t => decide (worldDepth t < 5) &&
    (List.finRange 2).any fun v =>
      decide (t.event = .some ⟨.deliverSlow,[(0 : Fin 2),v]⟩)

theorem shallowb_eq_true (h : PreHistory P Sig.EventType) :
    shallowb h = true ↔ HidingClock.Shallow σ 5 (0 : Fin 2) h := by
  simp only [shallowb,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,mem_toList]
  constructor
  · rintro ⟨t,ht,hd,v,_,he⟩
    exact ⟨t,ht,hd,v,he⟩
  · rintro ⟨t,ht,hd,v,he⟩
    exact ⟨t,ht,hd,v,List.mem_ofFn.mpr ⟨v,rfl⟩,he⟩

def observerb (h : PreHistory P Sig.EventType) : Bool :=
  h.toList.any fun t => decide (t.place = (3 : P))

theorem observerb_eq_true (h : PreHistory P Sig.EventType) :
    observerb h = true ↔ HidingClock.HasPlace (3 : P) h := by
  simp only [observerb,List.any_eq_true,decide_eq_true_eq,mem_toList,HidingClock.HasPlace]

def gateb (test : Nat → Bool) (h : PreHistory P Sig.EventType) : Bool :=
  sequentialb 2 h || (shallowb h && observerb h && evidenceb test h)

theorem gateb_eq_true (test : Nat → Bool) (h : PreHistory P Sig.EventType) :
    gateb test h = true ↔ gate (fun n => test n = true) σ 5 (0 : Fin 2) (2 : P) (3 : P) h := by
  simp only [gateb,Bool.or_eq_true,Bool.and_eq_true,sequentialb_eq_true,
    shallowb_eq_true,observerb_eq_true,evidenceb_eq_true,gate]
  exact or_congr Iff.rfl and_assoc

/-- Every recursive call reads the strict past of an actual listed world. -/
def clockb (test : Nat → Bool) (h : PreHistory P Sig.EventType) : Bool :=
  gateb test h && h.toList.attach.all (fun t => clockb test t.val.time)
termination_by PreHistory.height h
decreasing_by
  exact PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem (mem_toList.mp t.property))

theorem clockb_eq_true (test : Nat → Bool) (h : PreHistory P Sig.EventType) :
    clockb test h = true ↔ K (fun n => test n = true) σ 5 (0 : Fin 2) (2 : P) (3 : P) h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  rw [clockb,Bool.and_eq_true,gateb_eq_true,K_iff]
  refine and_congr Iff.rfl ?_
  simp only [List.all_eq_true]
  constructor
  · intro all t ht
    let t' : {u // u ∈ h.toList} := ⟨t,mem_toList.mpr ht⟩
    exact (ih t.time (History.happensBefore_of_mem ht)).mp
      (all t' (List.mem_attach _ _))
  · intro all t _
    have ht := mem_toList.mp t.property
    exact (ih t.val.time (History.happensBefore_of_mem ht)).mpr (all t.val ht)

/-- Executable correlation evaluator. Only bounded queries to `test` occur. -/
def correlationb (test : Nat → Bool) (_observer : P) (h : PreHistory P Sig.EventType)
    (a b : Fin 2) : Bool :=
  decide (a = 0 ∧ b = 0) || (decide (a = 1 ∧ b = 1) && clockb test h)

theorem correlationb_eq_true (test : Nat → Bool) (p : P) (h : PreHistory P Sig.EventType)
    (a b : Fin 2) :
    correlationb test p h a b = true ↔ κ (fun n => test n = true) p h a b := by
  simp only [correlationb,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    clockb_eq_true,κ,correlation]
  exact or_congr Iff.rfl and_assoc

/-- A bounded interpreter for any total computable machine transition. The
transition returns `none` exactly when it halts. -/
def runSteps {C : Type} (step : C → Option C) : Nat → Option C → Option C
  | 0,state => state
  | _+1,none => none
  | n+1,some c => runSteps step n (step c)

def haltedBy {C : Type} (step : C → Option C) (initial : C) (n : Nat) : Bool :=
  (runSteps step n (some initial)).isNone

/-- Uniform reduction from a machine transition and initial configuration to
a total finite-history correlation evaluator. -/
def machineCorrelation {C : Type} (step : C → Option C) (initial : C)
    (p : P) (h : PreHistory P Sig.EventType) (a b : Fin 2) : Bool :=
  correlationb (haltedBy step initial) p h a b

theorem machineCorrelation_eq_true {C : Type} (step : C → Option C) (initial : C)
    (p : P) (h : PreHistory P Sig.EventType) (a b : Fin 2) :
    machineCorrelation step initial p h a b = true ↔
      κ (fun n => haltedBy step initial n = true) p h a b :=
  correlationb_eq_true (haltedBy step initial) p h a b

/-- A hereditary test history with an equivocation by actor 2, an observer 3,
a depth-one slow delivery and an auxiliary null chain. -/
def sample (n : Nat) : History P Sig.EventType :=
  unionHist (padding (n+1))
    (unionHist (singleHist (2 : P) (.some ⟨.propose,[(0 : Fin 2)]⟩))
    (unionHist (singleHist (2 : P) (.some ⟨.propose,[(1 : Fin 2)]⟩))
    (unionHist (singleHist (3 : P) †)
      (singleHist (1 : P) (.some ⟨.deliverSlow,[(0 : Fin 2),(0 : Fin 2)]⟩)))))

/-- info: false -/
#guard_msgs in
#eval correlationb (fun _ => false) 0 (sample 6).val 1 1

/-- info: true -/
#guard_msgs in
#eval correlationb (fun n => decide (n = 6)) 0 (sample 6).val 1 1

/-- info: false -/
#guard_msgs in
#eval correlationb (fun n => decide (n = 6)) 0 (sample 4).val 1 1

/-- info: false -/
#guard_msgs in
#eval machineCorrelation (fun n : Nat => some (n+1)) 0 0 (sample 6).val 1 1

/-- info: true -/
#guard_msgs in
#eval machineCorrelation (fun n : Nat => if n = 0 then none else some (n-1))
  4 0 (sample 6).val 1 1

/-- Every computation index queried by the evidence test is strictly below the
height of the history being queried. -/
theorem evidence_congr_below_height (R₀ R₁ : Nat → Prop) (h : PreHistory P Sig.EventType)
    (same : ∀ n, n < PreHistory.height h → (R₀ n ↔ R₁ n)) :
    Evidence R₀ h ↔ Evidence R₁ h := by
  constructor <;> rintro ⟨t,ht,n,hn,hr⟩
  · have hlt := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem ht)
    change PreHistory.height t.time < PreHistory.height h at hlt
    have bound : n < PreHistory.height h := by change n ≤ PreHistory.height t.time at hn; omega
    exact ⟨t,ht,n,hn,(same n bound).mp hr⟩
  · have hlt := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem ht)
    change PreHistory.height t.time < PreHistory.height h at hlt
    have bound : n < PreHistory.height h := by change n ≤ PreHistory.height t.time at hn; omega
    exact ⟨t,ht,n,hn,(same n bound).mpr hr⟩

theorem clock_congr_below_height (R₀ R₁ : Nat → Prop) (h : PreHistory P Sig.EventType)
    (same : ∀ n, n < PreHistory.height h → (R₀ n ↔ R₁ n)) :
    K R₀ σ 5 (0 : Fin 2) (2 : P) (3 : P) h ↔
      K R₁ σ 5 (0 : Fin 2) (2 : P) (3 : P) h := by
  have go : ∀ h : PreHistory P Sig.EventType,
      (∀ n, n < PreHistory.height h → (R₀ n ↔ R₁ n)) →
      (K R₀ σ 5 (0 : Fin 2) (2 : P) (3 : P) h ↔
        K R₁ σ 5 (0 : Fin 2) (2 : P) (3 : P) h) := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih same
    have gateEq : gate R₀ σ 5 (0 : Fin 2) (2 : P) (3 : P) h ↔
        gate R₁ σ 5 (0 : Fin 2) (2 : P) (3 : P) h :=
      or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (evidence_congr_below_height R₀ R₁ h same)))
    rw [K_iff,K_iff]
    refine and_congr gateEq ⟨?_,?_⟩
    · intro all t ht
      have hb := History.happensBefore_of_mem ht
      exact (ih t.time hb (fun n hn => same n (Nat.lt_trans hn
        (PreHistory.height_lt_of_happensBefore hb)))).mp (all t ht)
    · intro all t ht
      have hb := History.happensBefore_of_mem ht
      exact (ih t.time hb (fun n hn => same n (Nat.lt_trans hn
        (PreHistory.height_lt_of_happensBefore hb)))).mpr (all t ht)
  exact go h same

/-- No finite bound on inspected history height distinguishes an identically
false test from one that first becomes true beyond that bound. -/
theorem finite_cutoff (k : Nat) (p : P) (h : PreHistory P Sig.EventType)
    (bound : PreHistory.height h ≤ k) :
    κ (fun n => k ≤ n) p h = κ (fun _ => False) p h := by
  funext a b
  apply propext
  unfold κ correlation
  have eq := clock_congr_below_height (fun n => k ≤ n) (fun _ => False) h
    (fun n hn => ⟨fun hle => by omega,fun hf => hf.elim⟩)
  exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl eq))

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable.correlationb_eq_true' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correlationb_eq_true

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable.finite_cutoff' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_cutoff

end ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable
