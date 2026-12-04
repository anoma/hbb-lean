import ModalDistribution.LowerBound.SeedCompiler.SeedClassScopedRowsCheck
import ModalDistribution.LowerBound.SeedCompiler.SeedClassFixedRowsCheck
import ModalDistribution.Examples.ThyHBB4.Semantics

/-! # A changing unprotected row admitted by the scoped optimizer

Learner `false` is protected, has budget zero, and has an empty correlation
row. Learner `true` is unprotected, has budget one, and is related to itself
exactly while participant zero is sequential. The protected quorum has both
participants. Every history satisfies the original environment when its
topology and correlation have the specified values.
-/

namespace ModalDistribution.LowerBound.ProtectedExposureExecution

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open ExposureProfileEnvironment
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open scoped Formula PreHistory

abbrev P := Fin 2
abbrev V := Bool
abbrev Mdl := Model (signature V) P
abbrev W := World P (signature V).EventType

def participants : List P := [0,1]
def values : List V := [false,true]
def learners : List V := [false]
def budgets (a : V) : Nat := if a then 1 else 0
def table : Table P V := fun _ sequential a b => a && b && sequential 0
abbrev κ := fromTable table

def T : Topology (signature V) P := fun a => {
  quorums := fun Q => 0 ∈ Q ∧ (a = false → 1 ∈ Q)
  nonempty := ⟨Set.univ,trivial,fun _ => trivial⟩
  upwardClosed := fun {_ _} h sub => ⟨sub h.1,fun eq => sub (h.2 eq)⟩
  pairwiseInter := fun {_ _} h k => ⟨0,h.1,k.1⟩ }

def bases (a : V) : List (List P) := if a then [[0]] else [[0,1]]

theorem allP (p : P) : p ∈ participants := by
  have bound := p.isLt
  have either : p = 0 ∨ p = 1 := by
    by_cases zero : p.val = 0
    · exact Or.inl (Fin.ext zero)
    · exact Or.inr (Fin.ext (by omega))
  rcases either with rfl | rfl <;> simp [participants]

theorem allV (v : V) : v ∈ values := by cases v <;> simp [values]

theorem basis : QuorumBasis T bases := by
  constructor
  · intro a Q member
    cases a <;> simp only [bases,Bool.false_eq_true,↓reduceIte,List.mem_singleton] at member
    · subst Q
      exact ⟨(show (0 : P) ∈ [0,1] from by decide),
        fun _ => (show (1 : P) ∈ [0,1] from by decide)⟩
    · subst Q
      exact ⟨(show (0 : P) ∈ [0] from by decide),fun impossible => by cases impossible⟩
  · intro a Q member
    cases a
    · refine ⟨[0,1],by simp [bases],?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact member.1
      · exact (List.mem_singleton.mp hp) ▸ member.2 rfl
    · refine ⟨[0],by simp [bases],?_⟩
      intro p hp
      exact (List.mem_singleton.mp hp) ▸ member.1

theorem row (p : P) (h : PreHistory P (signature V).EventType) (a b : V) :
    κ p h a b ↔ a = true ∧ b = true ∧ isSequential 0 h := by
  simp only [fromTable,rowCheck,table,Bool.and_eq_true,
    HubFast.Executable.sequentialCheck_spec,and_assoc]

theorem corr {M : Mdl} (equal : corrOf (symbols 0).toBase M = κ) (w : W) (a b : V) :
    Correlated M (symbols 0).correlationSymb w a b ↔
      a = true ∧ b = true ∧ isSequential 0 w.time := by
  change corrOf (symbols 0).toBase M w.place w.time a b ↔ _
  rw [equal]
  exact row w.place w.time a b

theorem depth_bound {M : Mdl} (equal : corrOf (symbols 0).toBase M = κ) (a : V) :
    ThyHBB4.maxDepth M (Correlated M (symbols 0).correlationSymb) a ≤ budgets a := by
  cases a
  · have zero : ThyHBB4.maxDepth M (Correlated M (symbols 0).correlationSymb) false = 0 := by
      apply ThyHBB4.maxDepth_eq_zero_of_constant
      intro w u
      funext b
      exact propext (by simp [ThyHBB4.correlationRow,corr equal])
    rw [zero]
    exact Nat.zero_le _
  · classical
    obtain ⟨ws,_,_,distinct⟩ := ThyHBB4.maxDepth_attained M
      (Correlated M (symbols 0).correlationSymb) true
    apply Classical.byContradiction
    intro tooLarge
    let n := ThyHBB4.maxDepth M (Correlated M (symbols 0).correlationSymb) true
    have big : 2 ≤ n := by change ¬ n ≤ 1 at tooLarge; omega
    let i : Fin (n+1) := ⟨0,by omega⟩
    let j : Fin (n+1) := ⟨1,by omega⟩
    let k : Fin (n+1) := ⟨2,by omega⟩
    have eqrow {s t : Fin (n+1)}
        (same : isSequential 0 (ws s).time ↔ isSequential 0 (ws t).time) :
        ThyHBB4.correlationRow (Correlated M (symbols 0).correlationSymb) true (ws s) =
          ThyHBB4.correlationRow (Correlated M (symbols 0).correlationSymb) true (ws t) := by
      funext b
      exact propext ((corr equal _ true b).trans
        ((and_congr Iff.rfl (and_congr Iff.rfl same)).trans (corr equal _ true b).symm))
    have two (A B C : Prop) : (A ↔ B) ∨ (A ↔ C) ∨ (B ↔ C) := by
      by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [a,b,c]
    rcases two (isSequential 0 (ws i).time) (isSequential 0 (ws j).time)
      (isSequential 0 (ws k).time) with h | h | h
    · exact distinct i j (by change 0 < 1; decide) (eqrow h)
    · exact distinct i k (by change 0 < 2; decide) (eqrow h)
    · exact distinct j k (by change 1 < 2; decide) (eqrow h)

theorem environment {M : Mdl} (topology : M.learner = T)
    (equal : corrOf (symbols 0).toBase M = κ) : Environment budgets T κ 0 M := by
  have causal {w : W} (hw : w.time ⪯ M.history.val) {a b : V}
      (edge : Correlated M (symbols 0).correlationSymb w a b)
      {u : W} (before : u ≪ w) : Correlated M (symbols 0).correlationSymb u a b := by
    obtain ⟨ha,hb,sequential⟩ := (corr equal w a b).mp edge
    exact (corr equal u a b).mpr ⟨ha,hb,
      Params.isSequential_mono (fun _ hx => accessible_trans hw hx before) sequential⟩
  refine ⟨⟨⟨depth_bound equal,?_,?_,?_,?_⟩,?_⟩,topology,equal⟩
  · intro w _ a b edge
    obtain ⟨rfl,rfl,sequential⟩ := (corr equal w a b).mp edge
    apply (sat_diamond_pair_iff M w true true Formula.seq).mpr
    intro Q hQ R hR
    rw [topology] at hQ hR
    exact ⟨0,⟨hQ.1,hR.1⟩,sequential⟩
  · intro w _ a b edge
    obtain ⟨ha,hb,sequential⟩ := (corr equal w a b).mp edge
    exact (corr equal w b a).mpr ⟨hb,ha,sequential⟩
  · intro w _ a b c left right
    obtain ⟨ha,_,sequential⟩ := (corr equal w a b).mp left
    exact (corr equal w a c).mpr ⟨ha,((corr equal w b c).mp right).2.1,sequential⟩
  · intro w hw a b edge u before _
    exact causal hw edge before
  · intro w hw a b edge u before
    exact causal hw edge before

theorem stable : LocalEnvStable T κ budgets := by
  intro _ _ _ _ Live H _ _
  exact (environment rfl (HBB4.Local.Hiding.model_correlation T κ 0 Live H)).1

theorem admitted : ∃ M, Environment budgets T κ 0 M :=
  ⟨PaddedEcho.run T κ ∅ emptyHist,environment rfl (PaddedEcho.run_corr ..)⟩

def code : SeedClass.Code V :=
  ProtectedZeroBudgetRows.code T table budgets admitted 0 values allV learners false

theorem protected_zero : ∀ a ∈ learners, budgets a = 0 := by
  intro a member
  have eq : a = false := List.mem_singleton.mp member
  subst a
  rfl

theorem scoped_passes :
    SeedClassScopedRowsCheck.check participants values learners bases table budgets code = true :=
  SeedClassScopedRowsCheck.check_of_protected_zero T participants allP values allV learners
    bases basis table budgets stable admitted 0 false protected_zero

theorem target_exists : ∃ x : TopologyDepth.Synthesis.Target T, x.learner ∈ learners := by
  exact ⟨⟨false,false,Set.univ,⟨trivial,fun _ => trivial⟩,0,trivial,
    ⟨1,trivial,by decide⟩⟩,List.mem_singleton.mpr rfl⟩

theorem not_fixed_rows : ¬ SeedClass.FixedRows T κ budgets
    (SeedClassFiniteCode.code T table budgets admitted 0 values allV false) := by
  intro fixed
  let profile : P → Bool := fun p => decide (p ≠ 0)
  let H := canonical (V := V) participants profile
  let M := PaddedEcho.run T κ ∅ H
  have related := (SeedClassFiniteCode.code_related T table budgets admitted 0 values allV
    false true true).mpr ((row 0 emptyHist.val true true).mpr
      ⟨rfl,rfl,fun _ _ impossible => (mem_emptyHist _ impossible).elim⟩)
  have edge := (fixed M (environment rfl (PaddedEcho.run_corr ..)) 0 true true).mpr related
  have seq := ((row 0 H.val true true).mp edge).2.2
  have impossible := (canonical_sequential participants allP profile 0).mp seq
  change false = true at impossible
  cases impossible

theorem global_fails :
    SeedClassFixedRowsCheck.check participants values bases table budgets 0 = false := by
  cases eq : SeedClassFixedRowsCheck.check participants values bases table budgets 0 with
  | false => rfl
  | true =>
    exact (not_fixed_rows ((SeedClassFixedRowsCheck.check_iff_fixedRows T participants allP values allV
      bases basis table budgets stable admitted 0 false).mp eq)).elim

/-- info: (true, false) -/
#guard_msgs in
#eval (SeedClassScopedRowsCheck.check participants values learners bases table budgets code,
  SeedClassFixedRowsCheck.check participants values bases table budgets 0)

/-- info: 'ModalDistribution.LowerBound.ProtectedExposureExecution.scoped_passes' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scoped_passes

end ModalDistribution.LowerBound.ProtectedExposureExecution
