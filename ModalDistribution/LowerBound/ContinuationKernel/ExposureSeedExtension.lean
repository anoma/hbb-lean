import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # Deep null seals fix compatibility with a finite seed family

This file supplies a finite, executable sealing construction. It does not
construct an extension protocol. After every live participant has a null
tuple deeper than every seed tuple, further actions by those participants
cannot change whether a fixed seed history is compatible with sequentiality.
For exposure correlations, the exact environment and the final correlation
of each such graft are therefore unchanged.
-/

namespace ModalDistribution.LowerBound.ExposureSeedExtension

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open scoped Formula PreHistory

variable {P V : Type}

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def seedDepth : List (W P V) → Nat
  | [] => 0
  | w :: ws => max (worldDepth w) (seedDepth ws)

theorem le_seedDepth {F : List (W P V)} {w : W P V} (mem : w ∈ F) :
    worldDepth w ≤ seedDepth F := by
  induction F with
  | nil => cases mem
  | cons t ts ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

/-- Only null tuples are appended; the old tuples remain literally unchanged. -/
def nullPad (H₀ : H P V) (p : P) : Nat → H P V
  | 0 => H₀
  | n + 1 => append (nullPad H₀ p n) p †

theorem nullPad_subset (H₀ : H P V) (p : P) (n : Nat) :
    H₀.val ⊆ (nullPad H₀ p n).val := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun w hw => append_subset _ _ _ w (ih w hw)

theorem nullPad_new (H₀ : H P V) (p : P) (n : Nat) {w : W P V}
    (mem : w ∈ (nullPad H₀ p n).val) (new : w ∉ H₀.val) :
    w.place = p ∧ w.event = † := by
  induction n with
  | zero => exact (new mem).elim
  | succ n ih =>
    rcases mem_append.mp mem with rfl | mem
    · exact ⟨rfl,rfl⟩
    · exact ih mem

theorem nullPad_sequential (H₀ : H P V) (p : P) (n : Nat) (q : P) :
    isSequential q (nullPad H₀ p n).val ↔ isSequential q H₀.val := by
  induction n with
  | zero => rfl
  | succ n ih => exact append_sequential_iff.trans ih

theorem nullPad_height (H₀ : H P V) (p : P) (n : Nat) :
    n + 1 ≤ PreHistory.height (nullPad H₀ p n).val := by
  induction n with
  | zero => exact worldDepth_pos (ObservationClosure.tick H₀ p)
  | succ n ih =>
    have lt := PreHistory.height_lt_of_happensBefore
      (History.happensBefore_of_mem (append_mem (nullPad H₀ p n) p
        († : MaybeEvent (signature V).EventType)))
    change PreHistory.height (nullPad H₀ p n).val <
      PreHistory.height (nullPad H₀ p (n+1)).val at lt
    omega

/-- One finite padding chain followed by one null tuple at each listed author. -/
def sealed (F : List (W P V)) (H₀ : H P V) (p : P) (participants : List P) : H P V :=
  ObservationClosure.layer (nullPad H₀ p (seedDepth F)) participants

def DeepSeals (F : List (W P V)) (H₀ : H P V) (Live : Set P) : Prop :=
  ∀ p ∈ Live, ∃ s ∈ H₀.val, s.place = p ∧ ∀ w ∈ F, worldDepth w < worldDepth s

theorem sealed_has_deep_seals (F : List (W P V)) (H₀ : H P V) (p : P)
    (participants : List P) :
    DeepSeals F (sealed F H₀ p participants) (fun q => q ∈ participants) := by
  intro q hq
  refine ⟨ObservationClosure.tick (nullPad H₀ p (seedDepth F)) q,
    ObservationClosure.tick_mem hq,rfl,?_⟩
  intro w hw
  have low := le_seedDepth hw
  have high := nullPad_height H₀ p (seedDepth F)
  change worldDepth w < PreHistory.height (nullPad H₀ p (seedDepth F)).val
  omega

theorem sealed_subset (F : List (W P V)) (H₀ : H P V) (p : P)
    (participants : List P) : H₀.val ⊆ (sealed F H₀ p participants).val :=
  fun w hw => ObservationClosure.subset_layer _ _ w (nullPad_subset H₀ p _ w hw)

theorem sealed_sequential (F : List (W P V)) (H₀ : H P V) (p : P)
    (participants : List P) (q : P) :
    isSequential q (sealed F H₀ p participants).val ↔ isSequential q H₀.val :=
  ObservationClosure.sequential_layer_iff.trans (nullPad_sequential H₀ p _ q)

theorem sealed_new (F : List (W P V)) (H₀ : H P V) (p : P)
    (participants : List P) (hp : p ∈ participants) {w : W P V}
    (mem : w ∈ (sealed F H₀ p participants).val) (new : w ∉ H₀.val) :
    w.place ∈ participants ∧ w.event = † := by
  rcases ObservationClosure.mem_layer.mp mem with ⟨q,hq,rfl⟩ | mem
  · exact ⟨hq,rfl⟩
  · obtain ⟨place,label⟩ := nullPad_new H₀ p _ mem new
    exact ⟨place ▸ hp,label⟩

/-- Null sealing is admitted by every original protocol, by local closure. -/
theorem sealed_execution [Nonempty P] (Proto : Protocol (signature V) P (symbols 0).toBase)
    {M : Model (signature V) P} (exec : M ∈ Proto.executions)
    (F : List (W P V)) (p : P) (participants : List P) (hp : p ∈ participants)
    (Live : Set P) :
    PaddedEcho.run M.learner (corrOf (symbols 0).toBase M) Live
      (sealed F M.history p participants) ∈ Proto.executions := by
  apply Proto.local_closure
  intro w hw A label
  have old : w ∈ M.history.val := by
    apply Classical.byContradiction
    intro new
    have null := (sealed_new F M.history p participants hp hw new).2
    cases null.symm.trans label
  exact ⟨M,exec,rfl,(PaddedEcho.run_corr _ _ _ _).symm,old⟩

/-- A shallower same-author tuple in a sequential graft must precede the seal. -/
theorem before_seal {C H₀ : H P V} {p : P} {s w : W P V}
    (seq : isSequential p (unionHist H₀ C).val)
    (hseal : s ∈ H₀.val) (author : s.place = p)
    (mem : w ∈ C.val) (same : w.place = p) (depth : worldDepth w < worldDepth s) :
    w ≪ s := by
  rcases seq w s (mem_unionHist.mpr (Or.inr mem))
      (mem_unionHist.mpr (Or.inl hseal)) same author with before | after | equal
  · exact before
  · have lt := worldDepth_lt_of_accessible after
    omega
  · subst w
    exact (Nat.lt_irrefl _ depth).elim

/-- After deep sealing, later actions by sequential live participants cannot
exclude any additional fixed seed history through participant sequentiality. -/
theorem graft_sequential_iff {F : List (W P V)} {H₀ K C : H P V} {Live : Set P}
    (seals : DeepSeals F H₀ Live) (seed : ∀ w ∈ C.val, w ∈ F)
    (sub : H₀.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H₀.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val) (p : P) :
    isSequential p (unionHist H₀ C).val ↔ isSequential p (unionHist K C).val := by
  constructor
  · intro seq
    by_cases live : p ∈ Live
    · obtain ⟨s,hs,hsp,deep⟩ := seals p live
      apply isSequential_of_events_in (H' := K.val) _ (sequential p live)
      intro w hw hp
      rcases mem_unionHist.mp hw with old | early
      · exact old
      · have before := before_seal seq hs hsp early hp (deep w (seed w early))
        exact sub w (H₀.time_subset hs w before)
    · apply isSequential_of_events_in (H' := (unionHist H₀ C).val) _ seq
      intro w hw hp
      rcases mem_unionHist.mp hw with old | early
      · have original : w ∈ H₀.val := by
          apply Classical.byContradiction
          intro fresh
          exact live (hp ▸ newOnly w old fresh)
        exact mem_unionHist.mpr (Or.inl original)
      · exact mem_unionHist.mpr (Or.inr early)
  · intro seq
    apply isSequential_of_events_in (H' := (unionHist K C).val) _ seq
    intro w hw _
    exact (mem_unionHist.mp hw).elim
      (fun h => mem_unionHist.mpr (Or.inl (sub w h)))
      (fun h => mem_unionHist.mpr (Or.inr h))

theorem graft_correlation_eq {F : List (W P V)} {H₀ K C : H P V} {Live : Set P}
    {κ : Correlation (signature V) P} (exposure : ExposureBased κ)
    (seals : DeepSeals F H₀ Live) (seed : ∀ w ∈ C.val, w ∈ F)
    (sub : H₀.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H₀.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val) (p : P) :
    κ p (unionHist H₀ C).val = κ p (unionHist K C).val :=
  exposure p _ _ (graft_sequential_iff seals seed sub newOnly sequential)

/-- This is equality of the exact original environment at the whole budget
function, not a relaxation of the environment used for recovery. -/
theorem graft_environment_iff [Nonempty P] {F : List (W P V)} {H₀ K C : H P V} {Live : Set P}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (seals : DeepSeals F H₀ Live) (seed : ∀ w ∈ C.val, w ∈ F)
    (sub : H₀.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H₀.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val) (Marks : Set P) :
    Environment B T κ 0 (PaddedEcho.run T κ Marks (unionHist H₀ C)) ↔
      Environment B T κ 0 (PaddedEcho.run T κ Marks (unionHist K C)) :=
  ExposureProfileEnvironment.environment_iff_same_sequential exposure stable rfl
    (PaddedEcho.run_corr ..) rfl (PaddedEcho.run_corr ..)
    (graft_sequential_iff seals seed sub newOnly sequential)

end ModalDistribution.LowerBound.ExposureSeedExtension
