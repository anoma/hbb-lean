import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierSeedExtension
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedExtension

/-! # A finite seal condition without numeric depth

A participant with any tuple outside a finite hereditary anchor history
already excludes every missing anchor tuple at that participant from a
sequential graft. Such tuples suffice to freeze all anchor-graft profiles
under subsequent sequential actions by the sealed participants.
-/

namespace ModalDistribution.LowerBound.FiniteOutsideSeals

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open FiniteFrontierExtension
open scoped PreHistory

variable {P E : Type}

theorem seed_author_visible {F H C : History P E} {p : P}
    (sealedAuthor : HasOutside F H p) (seed : C.val ⊆ F.val)
    (sequential : isSequential p (unionHist H C).val)
    {w : World P E} (member : w ∈ C.val) (author : w.place = p) : w ∈ H.val := by
  obtain ⟨z,hz,zp,outside⟩ := sealedAuthor
  rcases sequential w z (mem_unionHist.mpr (Or.inr member))
      (mem_unionHist.mpr (Or.inl hz)) author zp with before | after | equal
  · exact H.time_subset hz w before
  · exact (outside (F.time_subset (seed w member) z after)).elim
  · exact equal.symm ▸ hz

/-- The finite condition is one outside-author bit for each chosen live
participant. The proof does not inspect labels or tuple depths. -/
theorem graft_sequential_iff {F H K C : History P E} {Live : Set P}
    (seals : ∀ p ∈ Live, HasOutside F H p) (seed : C.val ⊆ F.val)
    (sub : H.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val) (p : P) :
    isSequential p (unionHist H C).val ↔ isSequential p (unionHist K C).val := by
  constructor
  · intro old
    by_cases live : p ∈ Live
    · apply isSequential_of_events_in (H' := K.val) _ (sequential p live)
      intro w hw author
      rcases mem_unionHist.mp hw with newer | early
      · exact newer
      · exact sub w (seed_author_visible (seals p live) seed old early author)
    · apply isSequential_of_events_in (H' := (unionHist H C).val) _ old
      intro w hw author
      rcases mem_unionHist.mp hw with newer | early
      · have prior : w ∈ H.val := by
          apply Classical.byContradiction
          intro fresh
          exact live (author ▸ newOnly w newer fresh)
        exact mem_unionHist.mpr (Or.inl prior)
      · exact mem_unionHist.mpr (Or.inr early)
  · intro newer
    apply isSequential_of_events_in (H' := (unionHist K C).val) _ newer
    intro w hw _
    exact (mem_unionHist.mp hw).elim
      (fun prior => mem_unionHist.mpr (Or.inl (sub w prior)))
      (fun early => mem_unionHist.mpr (Or.inr early))

theorem new_outside {F H K : History P E} {Live : Set P}
    (seals : ∀ p ∈ Live, HasOutside F H p) (sub : H.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val)
    {w : World P E} (member : w ∈ K.val) (fresh : w ∉ H.val) : w ∉ F.val := by
  obtain ⟨z,hz,author,outside⟩ := seals w.place (newOnly w member fresh)
  intro wf
  rcases sequential w.place (newOnly w member fresh) z w (sub z hz) member author rfl
      with before | after | equal
  · exact outside (F.time_subset wf z before)
  · exact fresh (H.time_subset hz w after)
  · exact fresh (equal ▸ hz)

theorem same_summary {F H K : History P E} {Live : Set P}
    (seals : ∀ p ∈ Live, HasOutside F H p) (sub : H.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val) :
    FiniteSeedSummary.SameSummary F H K := by
  refine ⟨?_,?_,?_⟩
  · intro p
    constructor
    · intro old
      by_cases live : p ∈ Live
      · exact sequential p live
      · apply isSequential_of_events_in (H' := H.val) _ old
        intro w hw author
        by_cases prior : w ∈ H.val
        · exact prior
        · exact (live (author ▸ newOnly w hw prior)).elim
    · exact isSequential_of_events_in (fun w hw _ => sub w hw)
  · intro w wf
    refine ⟨sub w,?_⟩
    intro member
    by_cases prior : w ∈ H.val
    · exact prior
    · exact (new_outside seals sub newOnly sequential member prior wf).elim
  · intro u _
    constructor
    · intro barrier z hz author outside
      by_cases prior : z ∈ H.val
      · exact barrier z prior author outside
      · have live := newOnly z hz prior
        obtain ⟨t,ht,tp,tf⟩ := seals z.place live
        have before : t ≪ z := by
          rcases sequential z.place live t z (sub t ht) hz tp rfl with before | after | equal
          · exact before
          · exact (prior (H.time_subset ht z after)).elim
          · exact (prior (equal ▸ ht)).elim
        have ub := barrier t ht (tp.trans author) tf
        exact (⟨z.time,K.time_hered hz⟩ : History P E).time_subset before u ub
    · intro barrier z hz author outside
      exact barrier z (sub z hz) author outside

theorem same_outside {F H K : History P E} {Live : Set P}
    (seals : ∀ p ∈ Live, HasOutside F H p) (sub : H.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H.val → w.place ∈ Live) :
    SameOutside F H K := by
  intro p
  constructor
  · rintro ⟨w,hw,author,outside⟩
    exact ⟨w,sub w hw,author,outside⟩
  · rintro ⟨w,hw,author,outside⟩
    by_cases old : w ∈ H.val
    · exact ⟨w,old,author,outside⟩
    · exact seals p (author ▸ newOnly w hw old)

variable {V : Type}

theorem graft_correlation_eq
    {F H K C : History P (signature V).EventType} {Live : Set P}
    {κ : Correlation (signature V) P} (exposure : ExposureBased κ)
    (seals : ∀ p ∈ Live, HasOutside F H p) (seed : C.val ⊆ F.val)
    (sub : H.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val) (p : P) :
    κ p (unionHist H C).val = κ p (unionHist K C).val :=
  exposure p _ _ (graft_sequential_iff seals seed sub newOnly sequential)

theorem graft_environment_iff [Nonempty P]
    {F H K C : History P (signature V).EventType} {Live : Set P}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (seals : ∀ p ∈ Live, HasOutside F H p) (seed : C.val ⊆ F.val)
    (sub : H.val ⊆ K.val)
    (newOnly : ∀ w ∈ K.val, w ∉ H.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p K.val) (marks : Set P) :
    Environment B T κ 0 (PaddedEcho.run T κ marks (unionHist H C)) ↔
      Environment B T κ 0 (PaddedEcho.run T κ marks (unionHist K C)) :=
  ExposureProfileEnvironment.environment_iff_same_sequential exposure stable rfl
    (PaddedEcho.run_corr ..) rfl (PaddedEcho.run_corr ..)
    (graft_sequential_iff seals seed sub newOnly sequential)

/-- info: 'ModalDistribution.LowerBound.FiniteOutsideSeals.graft_sequential_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graft_sequential_iff

end ModalDistribution.LowerBound.FiniteOutsideSeals
