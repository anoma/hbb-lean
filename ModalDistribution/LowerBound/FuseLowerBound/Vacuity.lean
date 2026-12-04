import ModalDistribution.LowerBound.FuseLowerBound.Theorem
import ModalDistribution.LowerBound.HBB4Analysis.HBB4Protocol

/-!
# Why the lower bound is about finitely many values

Values double as learners, and histories are finite. If the learners
`π.g 0, π.g 1, …` of a fuse topology are all distinct — so that there are
infinitely many values — then **no correct protocol exists** on that topology:
infinitely many learners have the quorum `{c}`, so on a fair completion of a
single proposal with the hub live, Liveness 1 obliges the hub to deliver for each
of them, which needs infinitely many events. `correct_impossible` is that
contradiction, from the hypotheses of `fuse_depth_lower_bound` together with
injectivity of `π.g`. `HBB4.completion_impossible` is the consequence for the
HBB4 instance: its assumed fair-completion property fails in that case.

This is why `Params` asks for finitely many distinct learners only (`InjUpTo`),
and why the lower-bound theorems carry no hypothesis of the form "there are
infinitely many values": an earlier version did, and was vacuously true for this
reason. The theorems remain true, and vacuous, when the value type happens to be
infinite; they have content for finite sets of participants and values.

The same happens with infinitely many participants if all of them may be live
(every live participant must deliver), which is not formalised here.

This file is not imported by the root module.
-/

namespace ModalDistribution.LowerBound
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P] {σ : ProtocolSignature S}

theorem no_inj_into_list {α β : Type _} (lab : α → β) :
    ∀ (l : List α) (F : Nat → β), Function.Injective F → (∀ k, ∃ e ∈ l, lab e = F k) → False := by
  intro l
  induction l with
  | nil =>
    intro F _ h
    obtain ⟨e, he, _⟩ := h 0
    cases he
  | cons a t ih =>
    intro F hF h
    by_cases hex : ∃ k₀, lab a = F k₀
    · obtain ⟨k₀, hk₀⟩ := hex
      refine ih (fun k => F (k + k₀ + 1)) ?_ ?_
      · intro i j hij
        have := hF hij
        omega
      · intro k
        obtain ⟨e, he, hlab⟩ := h (k + k₀ + 1)
        rcases List.mem_cons.mp he with heq | het
        · subst heq
          have := hF (hk₀.symm.trans hlab)
          omega
        · exact ⟨e, het, hlab⟩
    · refine ih F hF ?_
      intro k
      obtain ⟨e, he, hlab⟩ := h k
      rcases List.mem_cons.mp he with heq | het
      · subst heq
        exact absurd ⟨k, hlab⟩ hex
      · exact ⟨e, het, hlab⟩

/-- With infinitely many learners there is no correct protocol on the fuse
topology: Liveness 1 on a fair completion demands infinitely many delivery events
in a finite history. -/
theorem correct_impossible (Proto : Protocol S P σ) (hProto : Proto.Correct)
    (π : Params S P) (hg : Function.Injective π.g)
    (henv : ∀ M : Model S P, M.learner = π.T → corrOf σ M = π.κ →
      EnvOK σ M → Coherent σ M → DepthLE σ M (π.D - 1) → Proto.env M) :
    False := by
  let D := π.D
  let v1 : S.Value := π.g 0
  let Live : Set P := fun p => p = π.f 1 ∨ p = π.f 0
  have hf1 : π.isFuse 1 := ⟨Nat.le_refl 1, π.D_pos⟩
  let w : World P S.EventType := (π.f 0, .some ⟨σ.proposeSymb, [v1]⟩, .mk [])
  let B : Model S P := π.mkModel σ (singleHist (π.f 0) (.some ⟨σ.proposeSymb, [v1]⟩)) Live
  let M0 : Model S P := π.mkModel σ emptyHist Live
  have hmemB : ∀ t, t ∈ B.history.val ↔ t = w := fun t => mem_singleHist
  have hM0 : M0 ∈ Proto.executions :=
    Proto.local_closure M0 (fun t ht => absurd ht (mem_emptyHist t))
  have hB : B ∈ Proto.executions := by
    refine Proto.propose_free M0 B hM0 rfl rfl w v1 rfl ?_
    intro t
    rw [hmemB]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact absurd h (mem_emptyHist t)
      · exact h
  have hBenv : EnvOK σ B := by
    apply π.envOK_of (π.mkModel_learner _ _) (π.mkModel_corrOf _ _)
    intro t ht
    rcases (PreHistory.happensBeforeEq_iff _ _).1 ht with ⟨p, e, hmem⟩ | heq
    · have := hmemB (p, e, t) |>.mp hmem
      have ht0 : t = PreHistory.mk [] := congrArg World.time this
      subst ht0
      exact ⟨Ctx.isSequential_empty _, 1, hf1, Ctx.isSequential_empty _⟩
    · subst heq
      exact ⟨Ctx.isSequential_single _ _ _, 1, hf1, Ctx.isSequential_single _ _ _⟩
  have hLiveSeq : ∀ p ∈ Live, isSequential (Event := S.EventType) p B.history.val :=
    fun p _ => Ctx.isSequential_single p _ _
  have hBpenv : Proto.env B :=
    henv B (π.mkModel_learner _ _) (π.mkModel_corrOf _ _) hBenv
      (π.coherent (π.mkModel_corrOf _ _))
      (π.depthLE_of_envOK (π.mkModel_learner _ _) (π.mkModel_corrOf _ _) hBenv)
  obtain ⟨E, hEexec, hfair, hEpenv, hET, hEκ, hElive, hBsub, hnew⟩ :=
    Proto.fair_completion B hB hBpenv Live hLiveSeq
  have hT' : E.learner = π.T := hET
  have hliveC : IsLive σ E (π.f 0) E.history.val := (hElive _ _).mpr (Or.inr rfl)
  have hwE : w ∈ E.history.val := hBsub w ((hmemB w).mpr rfl)
  have hpropose : ⟪w⟫ ⊨[E] σ.propose v1 := ofEvent_iff.mpr ⟨rfl, hwE⟩
  have hunique : UniqueOccurrence E σ.propose := by
    refine ⟨v1, ⟨w, hwE, hpropose⟩, ?_⟩
    intro u hu
    obtain ⟨e, he, hs⟩ := hu
    have hev := (ofEvent_iff.mp hs).1
    by_cases hBe : e ∈ B.history.val
    · have := (hmemB e).mp hBe
      subst this
      have h2 := MaybeEvent.some.inj hev
      have h3 := congrArg Signature.Event.args h2
      simp only [List.cons.injEq, and_true] at h3
      exact h3.symm
    · obtain ⟨_, hnp⟩ := hnew e he hBe
      exact absurd hev (hnp u)
  have hobs : ∃ e ∈ E.history.val, (⟪e⟫ ⊨[E] σ.live) ∧ ObservedAt E e (σ.propose v1) := by
    obtain ⟨e, he, hep, hobs⟩ := Proto.fair_observes E hfair (π.f 0) hliveC w hwE _ rfl
      ((hElive _ _).mpr (Or.inr rfl))
    refine ⟨e, he, ?_, hobs⟩
    show IsLive σ E e.place e.time
    rw [hep]
    exact (hElive _ _).mpr (Or.inr rfl)
  -- Liveness 1 for each of the infinitely many learners whose quorum is `{c}`
  have hdel : ∀ k : Nat, OccursAt E (π.f 0) (σ.deliver (π.g (k + D + 1)) v1) := by
    intro k
    have hquorum : ∃ Q ∈ (E.learner (π.g (k + D + 1))).quorums,
        ∀ p ∈ Q, ⟪finalWorld E p⟫ ⊨[E] σ.live := by
      refine ⟨Live, ?_, ?_⟩
      · rw [hT']
        show ∀ p ∈ π.base (π.g (k + D + 1)), p ∈ Live
        intro p hp
        rcases hp with ⟨_, hp0⟩ | ⟨i, hi, _, h | h⟩
        · exact Or.inr hp0
        · have := hg h
          omega
        · have h1 := hg h
          have h2 : i ≤ D := hi.2
          omega
      · intro p hp
        exact (hElive p _).mpr hp
    exact hProto.2.1 E hEexec hEpenv hfair (π.g (k + D + 1)) v1 hquorum hunique hobs (π.f 0) hliveC
  -- but the history is a finite list
  rcases hEl : E.history.val with ⟨l⟩
  refine no_inj_into_list (fun e : World P S.EventType => e.event) l
    (fun k => MaybeEvent.some ⟨σ.deliverSymb, [π.g (k + D + 1), v1]⟩) ?_ ?_
  · intro i j hij
    have h2 := MaybeEvent.some.inj hij
    have h3 := congrArg Signature.Event.args h2
    simp only [List.cons.injEq, and_true] at h3
    have := hg h3
    omega
  · intro k
    obtain ⟨e, he, _, hs⟩ := hdel k
    have hev := (ofEvent_iff.mp hs).1
    rw [hEl] at he
    exact ⟨e, he, hev⟩

/-- info: 'ModalDistribution.LowerBound.correct_impossible' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct_impossible

end ModalDistribution.LowerBound

namespace ModalDistribution.LowerBound.HBB4
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P] (σ : ThyHBB4C.ProtocolSignature S)

/-- With infinitely many learners, the fair-completion property assumed for
`ThyHBB4C` on the fuse topology is false. -/
theorem completion_impossible (hdist : DistinctSymbols σ) (π : Params S P)
    (hg : Function.Injective π.g)
    (B : Nat) (hB : 1 ≤ B) (hπ : π.D = B + 1) (hbudget : ∀ l, B ≤ σ.depthBound l)
    (hcomp : Completion σ π.T π.κ) : False :=
  correct_impossible (hbb4Protocol σ hdist π.T π.κ hcomp)
    (hbb4Protocol_correct σ hdist π.T π.κ hcomp) π hg
    (fun N hT hκ hE hC hD =>
      ⟨env_of_budget σ hbudget N hE hC (fun l => by have := hD l; omega), hT, hκ⟩)

/-- info: 'ModalDistribution.LowerBound.HBB4.completion_impossible' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completion_impossible

end ModalDistribution.LowerBound.HBB4
