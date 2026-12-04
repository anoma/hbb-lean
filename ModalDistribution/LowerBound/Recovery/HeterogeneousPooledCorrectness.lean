import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledCompletion
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledLiveness
import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryEnvironment

/-! # Correctness and original scheduling stability for finitely many learners

Protocol decisions use the projected row. The model in the conclusion retains
the original topology, correlation, history, live predicate, environment and
communication theory. Ordinary vote labels identify both endpoints needed by
the original vote non-equivocation guard.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols EventSymbol)
open FrozenRecovery.Pooled (Action)
open FrozenRecovery.Concrete (Matches)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem projected_fair {code : Code V} {r : Nat} {M : Model (signature V) P}
    (hf : Fair code r M) : Pooled.Fair code r (restrictModel code.targets M) :=
  ⟨(restrictModel_thyLive code.targets M r).mpr hf.1,hf.2⟩

private theorem delivered_target {code : Code V} {r : Nat} {M : Model (signature V) P}
    (hb : Executions code r M) {a v : V} (d : Occurs M ((symbols r).deliverSlow a v)) :
    a ∈ code.targets := by
  obtain ⟨e,he,hv⟩ := d
  exact qualified_of_matches (hb e he) (a := .deliver a v) (ofEvent_iff.mp hv).1

/-- Agreement remains global. Only target learners can deliver, and therefore
any two actual deliveries see the same correlation edge as in the raw model. -/
theorem correctOn (code : Code V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (bound : ∀ a ∈ code.targets, code.rank a ≤ r) (stable : ExecutionStable code T κ r)
    (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (ls : List V) (cover : ∀ a ∈ code.targets, a ∈ ls) :
    Local.CorrectOn (protocolOfExecutionStable code T κ r stable tick participants allP ls cover) code.targets := by
  constructor
  · intro M hb he a b v u hc hv hu
    exact Pooled.agreement (projected_execution hb) (restrictModel_envBudget code.targets he.1)
      (fun p => ⟨delivered_target hb hv,delivered_target hb hu,hc p⟩) hv hu
  constructor
  · intro M hb he hf a v ha hQ hU hO p hp
    exact Pooled.Progress.livenessOne bound (projected_execution hb) (restrictModel_envBudget code.targets he.1)
      (projected_fair hf) ha hQ hU hO hp
  · intro M hb he hf a b v ht hc hQ hv p hp
    exact Pooled.Progress.livenessTwo bound (projected_execution hb) (restrictModel_envBudget code.targets he.1)
      (projected_fair hf) (fun _ _ _ _ edge => edge.2.1) ht
      (fun p => ⟨delivered_target hb hv,ht,hc p⟩) hQ hv hp

omit [Nonempty P] in
private theorem voted_target {code : Code V} {r : Nat}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {w : World P (signature V).EventType} (hw : Allowed code T κ r w)
    {a v : V} {n : Nat} (hE : Matches ⟨.vote n,[a,v]⟩ w) : a ∈ code.targets := by
  rcases hw with h | ⟨u,h⟩ | ⟨act,h,hq,_⟩
  · exact nomatch h.symm.trans hE
  · exact nomatch MaybeEvent.some.inj (h.symm.trans hE)
  · have eq := MaybeEvent.some.inj (h.symm.trans hE)
    cases act <;> simp [Action.atom] at eq
    rcases eq with ⟨_,rfl,rfl⟩
    exact hq

theorem raw_auxiliary_backward {code : Code V} {r : Nat} {M : Model (signature V) P}
    (hb : Executions code r M) : BackwardRules M (CertificateSafety.safetySymbols r M) := by
  apply Stable.Construction.backward_of_local
  intro w hw
  have projected := Stable.Construction.local_of_backward
    (Pooled.auxiliary_backward (projected_execution hb)) hw
  refine ⟨projected.echo,?_,projected.voteSucc,?_,projected.fast,projected.echoNE,?_⟩
  · intro a v he
    rcases projected.voteZero a v he with h | ⟨b,m,edge,seen⟩
    · exact Or.inl h
    · exact Or.inr ⟨b,m,edge.2.2,seen⟩
  · intro a v he
    exact (CertificateSafety.unusedRank_absent M (Nat.le_refl _) hw [a,v] he).elim
  · intro a b v u n he prior edge hne
    have ha := voted_target (hb w hw) he
    obtain ⟨t,ht,hp,he'⟩ := prior
    have hb' := voted_target (hb t (M.history.time_subset hw t ht)) he'
    obtain ⟨c,m,hm,hc,seen⟩ := projected.voteNE a b v u n he ⟨t,ht,hp,he'⟩
      ⟨ha,hb',edge⟩ hne
    exact ⟨c,m,hm,hc.2.2,seen⟩

theorem executionStable_of_deliveryInvariant (code : Code V) {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat}
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : HeterogeneousRecovery.Concrete.LocalEnvStable T κ code.budget) : ExecutionStable code T κ r := by
  intro M hm Live H he keep
  apply FrozenRecovery.Concrete.EnvironmentTransfer.pullBudget FrozenRecovery.Concrete.DeliveryInvariant.recode
    FrozenRecovery.Concrete.DeliveryInvariant.recode_injective inv code.budget Live H
  exact stable M hm.1 hm.2.1 hm.2.2 Live _ (FrozenRecovery.Concrete.DeliveryInvariant.backwardBudget
    inv code.budget (raw_auxiliary_backward he) (fun u hu a v hv q hq =>
      own_iff.mp ((permitted_of_matches (he u hu) (a := .fast a v) hv) q hq)))
    (fun p hp => HistoryRelabel.sequential_forward _ (keep p hp))

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.correctOn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correctOn

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.executionStable_of_deliveryInvariant'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms executionStable_of_deliveryInvariant

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run
