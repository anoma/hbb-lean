import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledFast
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledCorrectness

/-! # Fast-path contracts on the original unprojected environment

The target restriction affects the learners owed progress, exactly as in
`Local.CorrectOn`. Input values are unrestricted. Agreement and cascade use
the original final-correlation and `seqQuorum` premises.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Pooled (Action)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {r : Nat}

structure FastGuarantees (Proto : Protocol (signature V) P (symbols r).toBase)
    (Λ : Set V) : Prop where
  backward : ∀ M ∈ Proto.executions, ∀ (w : World P (signature V).EventType),
    w.time ⪯ M.history.val → ∀ a v,
    (⟪w⟫ ⊨[M] (symbols r).deliverFast a v) → (⟪w⟫ ⊨[M] (symbols r).seqEchoes v)
  agreement : ∀ M ∈ Proto.executions, Proto.env M → ∀ a b v u,
    (∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b) →
    (⊨[M] (symbols r).seqQuorum a) →
    Occurs M ((symbols r).deliverFast a v) → Occurs M ((symbols r).deliver b u) → v = u
  cascade : ∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ a b v, b ∈ Λ →
    (∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b) →
    (⊨[M] (symbols r).seqQuorum a) →
    (∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Concrete.Progress.Live r M q) →
    Occurs M ((symbols r).deliverFast a v) →
    ∀ p, Concrete.Progress.Live r M p → OccursAt M p ((symbols r).deliverSlow b v)
  forward : ∀ M, Proto.fair M → ∀ p, Concrete.Progress.Live r M p →
    ∀ t ∈ M.history.val, t.place = p → ∀ a ∈ Λ, ∀ v,
    (⟪t⟫ ⊨[M] (symbols r).seqEchoes v) → OccursAt M p ((symbols r).deliverFast a v)
  happy : ∀ M ∈ Proto.executions, Proto.fair M → (∀ p, Concrete.Progress.Live r M p) →
    UniqueOccurrence M (symbols r).propose → ∀ a ∈ Λ, ∀ v,
    Occurs M ((symbols r).propose v) → ∀ p, OccursAt M p ((symbols r).deliverFast a v)

namespace Run

variable {code : Code V} {M : Model (signature V) P}

theorem fast_target (hb : Executions code r M) {a v : V}
    (d : Occurs M ((symbols r).deliverFast a v)) : a ∈ code.targets := by
  obtain ⟨e,he,hv⟩ := d
  exact qualified_of_matches (hb e he) (a := .fast a v) (ofEvent_iff.mp hv).1

theorem slow_target (hb : Executions code r M) {a v : V}
    (d : Occurs M ((symbols r).deliverSlow a v)) : a ∈ code.targets := by
  obtain ⟨e,he,hv⟩ := d
  exact qualified_of_matches (hb e he) (a := .deliver a v) (ofEvent_iff.mp hv).1

theorem delivery_target (hb : Executions code r M) {a v : V}
    (d : Occurs M ((symbols r).deliver a v)) : a ∈ code.targets := by
  rcases occurs_deliver_iff.mp d with hs | hf
  · exact slow_target hb hs
  · exact fast_target hb hf

theorem projected_seqQuorum {Λ : Set V} {a : V}
    (hs : ⊨[M] (symbols r).seqQuorum a) :
    ⊨[restrictModel Λ M] (symbols r).seqQuorum a := by
  intro p
  apply Sat.imp_intro
  intro haa
  have ha : Correlated M (symbols r).correlationSymb (finalWorld M p) a a := haa.2.2
  exact Sat.imp_elim M _ (hs p) ha

theorem agreementFast (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {a b v u : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hv : Occurs M ((symbols r).deliverFast a v))
    (hu : Occurs M ((symbols r).deliver b u)) : v = u := by
  exact Pooled.agreementFast (projected_execution hb) (restrictModel_envBudget code.targets he)
    (fun p => ⟨fast_target hb hv,delivery_target hb hu,hc p⟩) (projected_seqQuorum hsafe) hv hu

theorem livenessTwoFast (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    (hf : Fair code r M) (bound : ∀ b ∈ code.targets, code.rank b ≤ r)
    {a b v : V} (good : b ∈ code.targets)
    (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Concrete.Progress.Live r M q)
    (hv : Occurs M ((symbols r).deliverFast a v))
    {p : P} (hp : Concrete.Progress.Live r M p) :
    OccursAt M p ((symbols r).deliverSlow b v) :=
  Pooled.livenessTwoFast (projected_execution hb) (restrictModel_envBudget code.targets he)
    (projected_fair hf) bound good (fun p => ⟨fast_target hb hv,good,hc p⟩)
    (projected_seqQuorum hsafe) hQ hv hp

theorem fast_forward (hf : Fair code r M) {p : P} (hp : Concrete.Progress.Live r M p)
    {t : World P (signature V).EventType} (ht : t ∈ M.history.val) (htp : t.place = p)
    {a v : V} (ha : a ∈ code.targets) (hE : ⟪t⟫ ⊨[M] (symbols r).seqEchoes v) :
    OccursAt M p ((symbols r).deliverFast a v) :=
  Pooled.fast_forward (projected_fair hf) hp ht htp ha hE

theorem livenessFast (hb : Executions code r M) (hf : Fair code r M)
    (hAll : ∀ p : P, Concrete.Progress.Live r M p) {a v : V} (ha : a ∈ code.targets)
    (hUnique : UniqueOccurrence M (symbols r).propose)
    (hProposed : Occurs M ((symbols r).propose v)) (p : P) :
    OccursAt M p ((symbols r).deliverFast a v) :=
  Pooled.livenessFast (projected_execution hb) (projected_fair hf) hAll ha hUnique hProposed p

theorem protocol_fastGuarantees (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (bound : ∀ a ∈ code.targets, code.rank a ≤ r)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (cover : ∀ a ∈ code.targets, a ∈ learners) :
    FastGuarantees
      (protocolOfExecutionStable code T κ r hstable htick participants allP learners cover)
      code.targets := by
  constructor
  · intro N hb w hw a v hv
    obtain ⟨label,actual⟩ := ofEvent_iff.mp hv
    apply (seqEchoes_iff hw v).mpr
    intro q hq
    exact own_iff.mp ((permitted_of_matches (hb w actual) (a := .fast a v) label) q hq)
  · intro N hb he a b v u hc hsafe hv hu
    exact agreementFast hb he.1 hc hsafe hv hu
  · intro N hb he hf a b v good hc hsafe hQ hv p hp
    exact livenessTwoFast hb he.1 hf bound good hc hsafe hQ hv hp
  · intro N hf p hp t ht htp a good v hE
    exact fast_forward hf hp ht htp good hE
  · intro N hb hf hAll hU a good v hV p
    exact livenessFast hb hf hAll good hU hV p

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.protocol_fastGuarantees'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_fastGuarantees

end Run
end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled
