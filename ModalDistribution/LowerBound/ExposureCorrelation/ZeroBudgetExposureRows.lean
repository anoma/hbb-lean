import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileOrder
import ModalDistribution.LowerBound.FiniteHistories.GlobalCausalEnvironment

/-! # Zero-budget exposure rows are fixed on every admitted history

A learner with advertised budget zero has the same row at every admitted
history and every observer. Its row is its empty-history row. This conclusion
uses the original stability condition and does not replace the original
environment by a larger constant-correlation environment.
-/

namespace ModalDistribution.LowerBound.ZeroBudgetExposureRows

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

omit [Nonempty P] in
private theorem singleton_sequential (p q : P) :
    isSequential p (singleHist (E := (signature V).EventType) q †).val := by
  intro u v hu hv _ _
  exact Or.inr (Or.inr ((mem_singleHist.mp hu).trans (mem_singleHist.mp hv).symm))

omit [Nonempty P] in
private theorem empty_sequential (p : P) :
    isSequential p (emptyHist : History P (signature V).EventType).val :=
  fun _ _ hu _ _ _ => (mem_emptyHist _ hu).elim

/-- At a zero-budget learner, even the empty-time observer is immaterial.
A one-world null history establishes this without a finiteness assumption
on the participant type. -/
theorem empty_rows_eq {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {a : V} (zero : B a = 0) (p q : P) :
    κ p emptyHist.val a = κ q emptyHist.val a := by
  let H := singleHist (E := (signature V).EventType) p †
  let N := PaddedEcho.run T κ ∅ H
  have admitted : Environment B T κ 0 N :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun r _ => singleton_sequential r p)
  have limit : maxDepth N (Correlated N (symbols 0).correlationSymb) a ≤ B a :=
    admitted.1.1.depthBound_dominates a
  have depth : maxDepth N (Correlated N (symbols 0).correlationSymb) a = 0 := by
    rw [zero] at limit
    exact Nat.eq_zero_of_le_zero limit
  let u : World P (signature V).EventType := (p,†,emptyHist.val)
  have member : u ∈ N.history.val := List.mem_cons_self ..
  have rows := HBB4.ZeroBudgetBatch.row_eq_of_depth_zero depth
    (N.time_le_of_mem member) (PreHistory.happensBeforeEq_refl _)
    (show u ≪ finalWorld N q from member)
  have equal : κ p emptyHist.val a = κ q H.val a := by
    funext b
    have h := congrFun rows b
    change corrOf (symbols 0).toBase N p emptyHist.val a b =
      corrOf (symbols 0).toBase N q H.val a b at h
    rwa [PaddedEcho.run_corr] at h
  have same : κ q H.val = κ q emptyHist.val :=
    exposure q H.val emptyHist.val (fun r =>
      ⟨fun _ => empty_sequential r,fun _ => singleton_sequential r p⟩)
  exact equal.trans (congrArg (fun R => R a) same)

/-- Every admitted row at a learner of budget zero equals that learner's
empty-history row at any chosen observer. -/
theorem row_eq_empty {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {a : V} (zero : B a = 0) (p anchor : P) :
    κ p M.history.val a = κ anchor emptyHist.val a := by
  classical
  by_cases populated : ∃ u, u ∈ M.history.val
  · obtain ⟨u,member,initial⟩ := GlobalCausalEnvironment.empty_time_predecessor
      (M := M) (w := finalWorld M p) (PreHistory.happensBeforeEq_refl _) populated
    have limit : maxDepth M (Correlated M (symbols 0).correlationSymb) a ≤ B a :=
      valid.1.1.depthBound_dominates a
    have depth : maxDepth M (Correlated M (symbols 0).correlationSymb) a = 0 := by
      rw [zero] at limit
      exact Nat.eq_zero_of_le_zero limit
    have rows := HBB4.ZeroBudgetBatch.row_eq_of_depth_zero depth
      (M.time_le_of_mem member) (PreHistory.happensBeforeEq_refl _) member
    have equal : κ u.place emptyHist.val a = κ p M.history.val a := by
      funext b
      have h := congrFun rows b
      change corrOf (symbols 0).toBase M u.place u.time a b =
        corrOf (symbols 0).toBase M p M.history.val a b at h
      rwa [valid.2.2,initial] at h
    exact equal.symm.trans (empty_rows_eq exposure stable valid zero u.place anchor)
  · have empty : M.history.val = emptyHist.val := by
      cases h : M.history.val with
      | mk worlds =>
        cases worlds with
        | nil => rfl
        | cons u rest =>
          exact (populated ⟨u,by rw [h]; exact List.mem_cons_self ..⟩).elim
    rw [empty]
    exact empty_rows_eq exposure stable valid zero p anchor

/-- The fixed partial equivalence relation. Reflexivity is deliberately not
assumed: a learner may have an empty row on every admitted history. -/
def relation (κ : Correlation (signature V) P) (anchor : P) : V → V → Prop :=
  κ anchor emptyHist.val

theorem correlation_eq_relation {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (zero : ∀ a, B a = 0) {M : Model (signature V) P}
    (valid : Environment B T κ 0 M) (p anchor : P) :
    κ p M.history.val = relation κ anchor := by
  funext a
  exact row_eq_empty exposure stable valid (zero a) p anchor

/-- The same fixed relation holds on every history with at least the source's
sequential participants, including all hereditary subhistories. -/
theorem correlation_eq_relation_of_sequential_mono {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (zero : ∀ a, B a = 0) {M : Model (signature V) P}
    (valid : Environment B T κ 0 M) (H : History P (signature V).EventType)
    (keep : ∀ p, isSequential p M.history.val → isSequential p H.val) (p anchor : P) :
    κ p H.val = relation κ anchor := by
  have admitted := ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
    (N := PaddedEcho.run T κ ∅ H) rfl (PaddedEcho.run_corr ..) keep
  exact correlation_eq_relation exposure stable zero admitted p anchor

theorem prefix_correlation_eq_relation {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (zero : ∀ a, B a = 0) {M : Model (signature V) P}
    (valid : Environment B T κ 0 M) (H : History P (signature V).EventType)
    (subset : H.val ⊆ M.history.val) (p anchor : P) :
    κ p H.val = relation κ anchor := by
  apply correlation_eq_relation_of_sequential_mono exposure stable zero valid H _ p anchor
  intro r seq u v hu hv up vp
  exact seq u v (subset u hu) (subset v hv) up vp

theorem relation_symmetric {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    {M : Model (signature V) P} (valid : Environment B T κ 0 M) (anchor : P) :
    ∀ {a b}, relation κ anchor a b → relation κ anchor b a := by
  intro a b edge
  have corr : ∀ x y, Correlated M (symbols 0).correlationSymb
      (anchor,†,emptyHist.val) x y ↔ relation κ anchor x y := by
    intro x y
    change corrOf (symbols 0).toBase M anchor emptyHist.val x y ↔ _
    rw [valid.2.2]
    rfl
  exact (corr b a).mp (valid.1.1.correlationSymm (w := (anchor,†,emptyHist.val))
    (GlobalCausalEnvironment.empty_possible M)
    ((corr a b).mpr edge))

theorem relation_transitive {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    {M : Model (signature V) P} (valid : Environment B T κ 0 M) (anchor : P) :
    ∀ {a b c}, relation κ anchor a b → relation κ anchor b c → relation κ anchor a c := by
  intro a b c left right
  have corr : ∀ x y, Correlated M (symbols 0).correlationSymb
      (anchor,†,emptyHist.val) x y ↔ relation κ anchor x y := by
    intro x y
    change corrOf (symbols 0).toBase M anchor emptyHist.val x y ↔ _
    rw [valid.2.2]
    rfl
  exact (corr a c).mp (valid.1.1.correlationTrans (w := (anchor,†,emptyHist.val))
    (GlobalCausalEnvironment.empty_possible M)
    ((corr a b).mpr left) ((corr b c).mpr right))

theorem relation_row_eq {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    {M : Model (signature V) P} (valid : Environment B T κ 0 M) (anchor : P)
    {a b : V} (edge : relation κ anchor a b) : relation κ anchor a = relation κ anchor b := by
  funext c
  apply propext
  exact ⟨fun left => relation_transitive valid anchor (relation_symmetric valid anchor edge) left,
    fun right => relation_transitive valid anchor edge right⟩

theorem inactive_iff_empty {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    {M : Model (signature V) P} (valid : Environment B T κ 0 M) (anchor : P) (a : V) :
    ¬ relation κ anchor a a ↔ ∀ b, ¬ relation κ anchor a b := by
  constructor
  · intro inactive b edge
    exact inactive (relation_transitive valid anchor edge (relation_symmetric valid anchor edge))
  · exact fun empty => empty a

/-- A table's fixed row is read directly at the all-sequential profile. -/
def relationCheck (table : ExposureProfileEnvironment.Table P V) (anchor : P) (a b : V) : Bool :=
  table anchor (fun _ => true) a b

omit [Nonempty P] in
theorem relationCheck_spec [DecidableEq P] [DecidableEq V]
    (table : ExposureProfileEnvironment.Table P V) (anchor : P) (a b : V) :
    relationCheck table anchor a b = true ↔ relation (ExposureProfileEnvironment.fromTable table) anchor a b := by
  rfl

/-- info: 'ModalDistribution.LowerBound.ZeroBudgetExposureRows.correlation_eq_relation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correlation_eq_relation

end ModalDistribution.LowerBound.ZeroBudgetExposureRows
