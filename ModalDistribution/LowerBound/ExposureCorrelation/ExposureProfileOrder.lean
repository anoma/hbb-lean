import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # Correlation order on admitted exposure profiles

The original environment-stability hypothesis forces an exposure correlation
to ignore the observer on every admitted profile. Increasing the set of
sequential participants can only add correlations. The proof inserts one
observation of a canonical larger profile into a history with the original
profile, and applies the original causal-monotonicity requirement there.

Only the participant type is assumed to have a finite covering list. The
payload/learner type and its budget function remain arbitrary.
-/

namespace ModalDistribution.LowerBound.ExposureProfileOrder

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.Stable.Construction (append mem_append append_mem)
open ExposureProfileEnvironment
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

omit [Nonempty P] in
private theorem canonical_no_author (participants : List P) (s : P → Bool)
    {p : P} (hp : s p = true) {w : World P (signature V).EventType}
    (hw : w ∈ (canonical participants s).val) (author : w.place = p) : False := by
  obtain ⟨q,_,hq,eq | eq⟩ := mem_forkList.mp hw
  all_goals
    have same : q = p := (congrArg World.place eq).symm.trans author
    subst q
    rw [hp] at hq
    cases hq

private def bridge (participants : List P) (s t : P → Bool) (q : P) :
    History P (signature V).EventType :=
  unionHist (canonical participants s) (append (canonical participants t) q †)

omit [Nonempty P] in
private theorem bridge_sequential (participants : List P) (allP : ∀ p, p ∈ participants)
    (s t : P → Bool) (grow : ∀ p, s p = true → t p = true) (q p : P) :
    isSequential p (bridge (V := V) participants s t q).val ↔ s p = true := by
  constructor
  · intro seq
    apply (canonical_sequential participants allP s p).mp
    intro u v hu hv up vp
    exact seq u v (mem_unionHist.mpr (Or.inl hu))
      (mem_unionHist.mpr (Or.inl hv)) up vp
  · intro hp
    have only (w : World P (signature V).EventType)
        (hw : w ∈ (bridge participants s t q).val) (author : w.place = p) :
        w = (q,†,(canonical participants t).val) := by
      rcases mem_unionHist.mp hw with old | later
      · exact (canonical_no_author participants s hp old author).elim
      · rcases mem_append.mp later with same | old
        · exact same
        · exact (canonical_no_author participants t (grow p hp) old author).elim
    intro u v hu hv up vp
    exact Or.inr (Or.inr ((only u hu up).trans (only v hv vp).symm))

/-- An admitted exposure correlation persists when sequentiality increases,
even if the observer changes. No finiteness assumption on values is needed. -/
theorem correlation_of_sequential_mono {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {H : History P (signature V).EventType}
    (keep : ∀ p, isSequential p M.history.val → isSequential p H.val)
    (p q : P) {a b : V} (edge : κ p M.history.val a b) : κ q H.val a b := by
  classical
  let s : P → Bool := fun p => decide (isSequential p M.history.val)
  let t : P → Bool := fun p => decide (isSequential p H.val)
  have source (p : P) : isSequential p M.history.val ↔ s p = true := by simp [s]
  have target (p : P) : isSequential p H.val ↔ t p = true := by simp [t]
  have grow (p : P) (hp : s p = true) : t p = true :=
    (target p).mp (keep p ((source p).mpr hp))
  let C := bridge (V := V) participants s t q
  let N := PaddedEcho.run T κ ∅ C
  have same (r : P) : isSequential r C.val ↔ isSequential r M.history.val :=
    (bridge_sequential participants allP s t grow q r).trans (source r).symm
  have env : Environment B T κ 0 N :=
    environment_of_sequential_mono exposure stable valid rfl (PaddedEcho.run_corr ..)
      (fun r hr => (same r).mpr hr)
  have corr (w : World P (signature V).EventType) (a b : V) :
      Correlated N (symbols 0).correlationSymb w a b ↔ κ w.place w.time a b := by
    change corrOf (symbols 0).toBase N w.place w.time a b ↔ _
    rw [show corrOf (symbols 0).toBase N = κ from PaddedEcho.run_corr ..]
  have edgeC : κ p C.val a b := by
    rw [exposure p C.val M.history.val same]
    exact edge
  have observed : (q,†,(canonical (V := V) participants t).val) ∈ C.val :=
    mem_unionHist.mpr (Or.inr (append_mem ..))
  have earlier := (corr (q,†,(canonical participants t).val) a b).mp
    (env.1.2 (w := finalWorld N p) (PreHistory.happensBeforeEq_refl _)
      ((corr (finalWorld N p) a b).mpr edgeC) observed)
  have equal := exposure q (canonical participants t).val H.val
    (fun r => (canonical_sequential participants allP t r).trans (target r).symm)
  change κ q (canonical participants t).val a b at earlier
  rwa [equal] at earlier

/-- Correlation is independent of the observer at every admitted profile. -/
theorem observer_independent {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M) (p q : P) :
    κ p M.history.val = κ q M.history.val := by
  funext a b
  apply propext
  constructor
  · exact correlation_of_sequential_mono exposure stable participants allP valid
      (fun _ => id) p q
  · exact correlation_of_sequential_mono exposure stable participants allP valid
      (fun _ => id) q p

/-- Equality of sequential profiles gives equality of the correlation relation
even across observers, provided the source profile is admitted. -/
theorem correlation_of_same_sequential {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {H : History P (signature V).EventType}
    (same : ∀ p, isSequential p M.history.val ↔ isSequential p H.val) (p q : P) :
    κ p M.history.val = κ q H.val :=
  (observer_independent exposure stable participants allP valid p q).trans
    (exposure q M.history.val H.val same)

/-- info: 'ModalDistribution.LowerBound.ExposureProfileOrder.correlation_of_sequential_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correlation_of_sequential_mono

end ModalDistribution.LowerBound.ExposureProfileOrder
