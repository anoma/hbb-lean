import ModalDistribution.LowerBound.EarlyDelivery.CausalCompletion
import ModalDistribution.LowerBound.EarlyDelivery.CausalLiveness

/-! # A concrete protocol for every finite globally causal environment

Fairness includes full event dissemination and the model-local termination
implications. Finite saturation proves those implications for every completion;
no correctness or completion assumption is a parameter of the protocol.
-/
namespace ModalDistribution.LowerBound.Causal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]

def Happy (B : Nat) (M : Model (signature V) P) : Prop :=
  ∀ l v : V,
    (∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] (symbols B).live) →
    UniqueOccurrence M (symbols B).propose →
    (∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols B).live) ∧ ObservedAt M e ((symbols B).propose v)) →
    ∀ p, (⟪finalWorld M p⟫ ⊨[M] (symbols B).live) → OccursAt M p ((symbols B).deliverSlow l v)

def Cascade (B : Nat) (M : Model (signature V) P) : Prop :=
  ∀ a b v : V,
    (∀ p, Correlated M (symbols B).correlationSymb (finalWorld M p) a b) →
    (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] (symbols B).live) →
    Occurs M ((symbols B).deliverSlow a v) →
    ∀ p, (⟪finalWorld M p⟫ ⊨[M] (symbols B).live) → OccursAt M p ((symbols B).deliverSlow b v)

def Fair (B : Nat) (M : Model (signature V) P) : Prop :=
  (M ⊨ᵀ ThyLive (symbols B).liveSymb) ∧ Early.FullObservation M (auxiliary B) ∧ Happy B M ∧ Cascade B M

/-- Ordinary fair completion, with fixed interpretations and no added proposals. -/
theorem completion (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M₀ : Model (signature V) P) (hb : C.Executions B M₀) (he : C.Environment B M₀)
    (Live : Set P)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val) :
    ∃ M, C.Executions B M ∧ Fair B M ∧ C.Environment B M ∧
      M.learner = M₀.learner ∧ corrOf (symbols B).toBase M = corrOf (symbols B).toBase M₀ ∧
      (∀ p h, IsLive (symbols B).toBase M p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M.history.val ∧
      ∀ w ∈ M.history.val, w ∉ M₀.history.val →
        w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩ := by
  obtain ⟨H,hg,hsat⟩ := Construction.saturated_extension C B hCM
    participants hparticipants values hvalues M₀ hb he Live hlive
  let M := C.run B Live H
  have hκ : corrOf (symbols B).toBase M = C.κ :=
    EnvironmentOperations.model_correlation _ _ _ _ _
  have hl : ∀ p h, IsLive (symbols B).toBase M p h ↔ p ∈ Live :=
    EnvironmentOperations.model_live _ _ _ _ _
  refine ⟨M,hg.allowed,⟨hg.thyLive,?_,?_,?_⟩,
    ⟨rfl,hκ,hg.envOK,hg.admissible⟩,he.1.symm,hκ.trans he.2.1.symm,
    hl,hg.subset,hg.newOnly⟩
  · intro p hp t ht E hE
    exact hg.observed p ((hl p M.history.val).mp hp) t ht E hE
  · intro l v hQ hU hO p hp
    exact livenessOne_of_saturated C B Live H hg.allowed hsat hQ hU hO p
      ((hl p M.history.val).mp hp)
  · intro a b v hc hQ hd p hp
    exact livenessTwo_of_saturated C B Live H hg.allowed
      (strong C B hCM H hg.admissible hg.allowed) hsat hc hQ hd p
      ((hl p M.history.val).mp hp)

/-- The compiler accepts all standard environments and supplies finite fair
completions on the selected arbitrary globally causal topology. -/
def protocol (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (symbols B).toBase where
  executions := C.Executions B
  env := C.Environment B
  fair := Fair B
  fair_sequential := by
    intro M hf p hp
    exact thyLive_liveSeq hf.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) hp
  fair_observes := by
    intro M hf p hp t ht E hE _
    obtain ⟨w,hw,hwp,htw⟩ := hf.2.1 p hp t ht E hE
    exact ⟨w,hw,hwp,t,htw,ofEvent_iff.mpr ⟨hE,ht⟩⟩
  local_closure := by
    intro M hcover w hw E he
    obtain ⟨N,hN,_,_,hwN⟩ := hcover w hw E he
    exact hN w hwN E he
  propose_free := by
    intro M N hM _ _ w v he hmem t ht
    rcases (hmem t).mp ht with ht | rfl
    · exact hM t ht
    · rcases t with ⟨p,e,h⟩
      change e = .some ⟨.propose,[v]⟩ at he
      subst e
      exact proposal_allowed C B p h v
  fair_completion := completion C B hCM participants hparticipants values hvalues

theorem protocol_correct (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol C B hCM participants hparticipants values hvalues).Correct := by
  refine ⟨?_,?_,?_⟩
  · intro M hb he a b v u hc ⟨t,ht,htE⟩ ⟨s,hs,hsE⟩
    let p : P := Classical.ofNonempty
    have hc' : C.κ p M.history.val a b := by
      have h := hc p
      change corrOf (symbols B).toBase M p M.history.val a b at h
      rwa [he.2.1] at h
    exact strong C B hCM M.history he.2.2.2 hb p a b v u (.edge hc')
      ⟨t,ht,(ofEvent_iff.mp htE).1⟩ ⟨s,hs,(ofEvent_iff.mp hsE).1⟩
  · intro M _ _ hf
    exact hf.2.2.1
  · intro M _ _ hf
    exact hf.2.2.2

/-- Coverage is unconditional on execution validity, as in the lower-bound interface. -/
theorem protocol_covers (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M : Model (signature V) P) (hT : M.learner = C.T)
    (hκ : corrOf (symbols B).toBase M = C.κ)
    (he : EnvOK (symbols B).toBase M) (hc : Coherent (symbols B).toBase M)
    (hd : DepthLE (symbols B).toBase M B) :
    (protocol C B hCM participants hparticipants values hvalues).env M := by
  refine ⟨hT,hκ,he,.standard ⟨M.history.hered,?_⟩⟩
  have heM : Env (auxiliary B) M := env_of_budget (auxiliary B) (B := B)
    (fun _ => Nat.le_refl _) M he ⟨hc.symm,hc.trans,hc.past,hc.mono⟩ hd
  exact EnvironmentOperations.env_transfer
    (M := M) (N := C.run B (fun _ => False) M.history) hT.symm
    ((EnvironmentOperations.model_correlation _ _ _ _ _).trans hκ.symm) rfl heM

end ModalDistribution.LowerBound.Causal
