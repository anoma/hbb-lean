import ModalDistribution.LowerBound.SeedCompiler.SeedClassFiniteCode

/-! # Fixed rows for classes meeting zero-budget protected learners

An unprotected learner may have a positive budget. If its empty-history row
meets a protected learner of budget zero, symmetry and transitivity force its
entire admitted row to be fixed too. Rows outside those classes may still
change. The class code below omits these unrelated rows; the current global
`FixedRows` compiler is not asserted to accept this weaker condition.
-/

namespace ModalDistribution.LowerBound.ProtectedZeroBudgetRows

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (Table fromTable)
open ZeroBudgetExposureRows (relation relationCheck relationCheck_spec)

variable {P V : Type} [Nonempty P]

theorem row_eq_empty_of_related_zero {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (observer p : P) {a b : V} (zero : B b = 0) (edge : relation κ observer a b) :
    κ p M.history.val a = relation κ observer a := by
  have rowB := ZeroBudgetExposureRows.row_eq_empty exposure stable valid zero p observer
  have corr : ∀ x y, Correlated M (symbols 0).correlationSymb (finalWorld M p) x y ↔
      κ p M.history.val x y := by
    intro x y
    change corrOf (symbols 0).toBase M p M.history.val x y ↔ _
    rw [valid.2.2]
  have ba : κ p M.history.val b a := by
    rw [rowB]
    exact ZeroBudgetExposureRows.relation_symmetric valid observer edge
  have ab := (corr a b).mp (valid.1.1.correlationSymm (w := finalWorld M p)
    (PreHistory.happensBeforeEq_refl _) ((corr b a).mpr ba))
  have rowAB : κ p M.history.val a = κ p M.history.val b := by
    funext c
    apply propext
    constructor
    · intro ac
      exact (corr b c).mp (valid.1.1.correlationTrans (w := finalWorld M p)
        (PreHistory.happensBeforeEq_refl _) ((corr b a).mpr ba) ((corr a c).mpr ac))
    · intro bc
      exact (corr a c).mp (valid.1.1.correlationTrans (w := finalWorld M p)
        (PreHistory.happensBeforeEq_refl _) ((corr a b).mpr ab) ((corr b c).mpr bc))
  exact rowAB.trans (rowB.trans (ZeroBudgetExposureRows.relation_row_eq valid observer edge).symm)

def Relevant (κ : Correlation (signature V) P) (observer : P) (learners : List V) (a : V) : Prop :=
  ∃ b ∈ learners, relation κ observer a b

def restricted (κ : Correlation (signature V) P) (observer : P) (learners : List V)
    (a b : V) : Prop := relation κ observer a b ∧ Relevant κ observer learners a

theorem restricted_symmetric {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (observer : P) (learners : List V) {a b : V}
    (edge : restricted κ observer learners a b) : restricted κ observer learners b a := by
  obtain ⟨ab,c,member,ac⟩ := edge
  have ba := ZeroBudgetExposureRows.relation_symmetric valid observer ab
  exact ⟨ba,c,member,ZeroBudgetExposureRows.relation_transitive valid observer ba ac⟩

theorem restricted_transitive {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (observer : P) (learners : List V) {a b c : V}
    (left : restricted κ observer learners a b) (right : restricted κ observer learners b c) :
    restricted κ observer learners a c :=
  ⟨ZeroBudgetExposureRows.relation_transitive valid observer left.1 right.1,left.2⟩

theorem row_eq_restricted_of_relevant {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (observer : P) (learners : List V) (zero : ∀ b ∈ learners, B b = 0)
    (p : P) {a : V} (relevant : Relevant κ observer learners a) :
    κ p M.history.val a = restricted κ observer learners a := by
  obtain ⟨b,member,edge⟩ := relevant
  rw [row_eq_empty_of_related_zero exposure stable valid observer p (zero b member) edge]
  funext c
  exact propext ⟨fun ac => ⟨ac,b,member,edge⟩,fun both => both.1⟩

theorem row_eq_restricted_of_protected {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (observer : P) (learners : List V) (zero : ∀ b ∈ learners, B b = 0)
    (p : P) {a : V} (member : a ∈ learners) :
    κ p M.history.val a = restricted κ observer learners a := by
  rw [ZeroBudgetExposureRows.row_eq_empty exposure stable valid (zero a member) p observer]
  funext b
  apply propext
  constructor
  · intro ab
    exact ⟨ab,a,member,ZeroBudgetExposureRows.relation_transitive valid observer ab
      (ZeroBudgetExposureRows.relation_symmetric valid observer ab)⟩
  · exact fun both => both.1

def relevantCheck (table : Table P V) (observer : P) (learners : List V) (a : V) : Bool :=
  learners.any (relationCheck table observer a)

def restrictedCheck (table : Table P V) (observer : P) (learners : List V) (a b : V) : Bool :=
  relationCheck table observer a b && relevantCheck table observer learners a

variable [DecidableEq P] [DecidableEq V]

omit [Nonempty P] in
theorem relevantCheck_spec (table : Table P V) (observer : P) (learners : List V) (a : V) :
    relevantCheck table observer learners a = true ↔ Relevant (fromTable table) observer learners a := by
  simp only [relevantCheck,List.any_eq_true,relationCheck_spec,Relevant]

omit [Nonempty P] in
theorem restrictedCheck_spec (table : Table P V) (observer : P) (learners : List V) (a b : V) :
    restrictedCheck table observer learners a b = true ↔ restricted (fromTable table) observer learners a b := by
  simp only [restrictedCheck,Bool.and_eq_true,relationCheck_spec,relevantCheck_spec,restricted]

private theorem table_symm (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) (learners : List V) :
    ∀ {a b}, FiniteCorrelationClasses.Related (restrictedCheck table observer learners) a b →
      FiniteCorrelationClasses.Related (restrictedCheck table observer learners) b a := by
  obtain ⟨M,valid⟩ := admitted
  intro a b edge
  exact (restrictedCheck_spec table observer learners b a).mpr
    (restricted_symmetric valid observer learners ((restrictedCheck_spec table observer learners a b).mp edge))

private theorem table_trans (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) (learners : List V) :
    ∀ {a b c}, FiniteCorrelationClasses.Related (restrictedCheck table observer learners) a b →
      FiniteCorrelationClasses.Related (restrictedCheck table observer learners) b c →
      FiniteCorrelationClasses.Related (restrictedCheck table observer learners) a c := by
  obtain ⟨M,valid⟩ := admitted
  intro a b c left right
  exact (restrictedCheck_spec table observer learners a c).mpr
    (restricted_transitive valid observer learners
      ((restrictedCheck_spec table observer learners a b).mp left)
      ((restrictedCheck_spec table observer learners b c).mp right))

def code (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (defaultValue : V) : SeedClass.Code V :=
  SeedClassFiniteCode.ofRelation (restrictedCheck table observer learners)
    (table_symm T table B admitted observer learners) (table_trans T table B admitted observer learners)
    values allV defaultValue

theorem code_related (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (defaultValue : V) (a b : V) :
    (code T table B admitted observer values allV learners defaultValue).Related a b ↔
      restricted (fromTable table) observer learners a b :=
  (SeedClassFiniteCode.ofRelation_related _ _ _ values allV defaultValue a b).trans
    (restrictedCheck_spec table observer learners a b)

/-- Protected rows and all coded active rows are fixed. No assertion is made
about unrelated unprotected rows, whose exposure behavior remains arbitrary. -/
theorem fixed_protected_or_active (T : Topology (signature V) P)
    (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (defaultValue : V)
    (stable : LocalEnvStable T (fromTable table) B) (zero : ∀ a ∈ learners, B a = 0) :
    let C := code T table B admitted observer values allV learners defaultValue
    ∀ M, Environment B T (fromTable table) 0 M → ∀ p a,
      (a ∈ learners ∨ ∃ c, C.key a = some c) → ∀ b,
      fromTable table p M.history.val a b ↔ C.Related a b := by
  intro C M valid p a scope b
  have equal : fromTable table p M.history.val a = restricted (fromTable table) observer learners a := by
    rcases scope with member | ⟨c,key⟩
    · exact row_eq_restricted_of_protected (ExposureProfileEnvironment.table_exposure table)
        stable valid observer learners zero p member
    · have related : C.Related a (C.anchor c) :=
        ⟨c,key,C.anchor_key c (C.cover a c key)⟩
      have relevant := ((code_related T table B admitted observer values allV learners defaultValue
        a (C.anchor c)).mp related).2
      exact row_eq_restricted_of_relevant (ExposureProfileEnvironment.table_exposure table)
        stable valid observer learners zero p relevant
  rw [equal]
  exact (code_related T table B admitted observer values allV learners defaultValue a b).symm

/-- info: 'ModalDistribution.LowerBound.ProtectedZeroBudgetRows.fixed_protected_or_active' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_protected_or_active

end ModalDistribution.LowerBound.ProtectedZeroBudgetRows
