import ModalDistribution.LowerBound.Recovery.PooledRecoveryActions
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledProtocol

/-! # Every enabled value is proposed in the finite history -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Concrete (Matches safeSymbols safeModel)
open HeterogeneousRecovery.Concrete (Support reportValue)
open scoped Formula PreHistory
open FrozenRecovery.Pooled (Action HasValue seen_iff own_iff)

variable {P V : Type} [Nonempty P]

/-- The visible history may be a strict part of the execution. Each enabled
value comes from a proposal in the full execution, including recovery relays. -/
theorem permitted_value {code : Code V} {r : Nat} {M : Model (signature V) P}
    (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {H : PreHistory P (signature V).EventType} (incl : H ⊆ M.history.val) (seq : ∃ q, isSequential q H)
    {p : P} {a : Action V r} (en : Permitted code M.learner p
      (view (corrOf (symbols r).toBase M) p H) a)
    {vs : List V} (proposed : ∀ w ∈ M.history.val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ vs) :
    HasValue vs a := by
  let f := finalWorld M p
  have ftime : f.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have voted {e : World P (signature V).EventType} {n a v} (hm : e ∈ M.history.val)
      (label : Matches ⟨.vote n,[a,v]⟩ e) : v ∈ vs := by
    have vote : ⟪e⟫ ⊨[safeModel r M] (safeSymbols r M).vote a v n := ofEvent_iff.mpr ⟨label,hm⟩
    obtain ⟨s,hs,hp⟩ := vote_provenance (safetyVM hb he).toBaseProtocol (M.time_le_of_mem hm) vote
    exact proposed s (M.history.time_subset hm s hs) v (ofEvent_iff.mp hp).1
  have support {s a v e} (hm : e ∈ M.history.val) (hs : Support M.learner code.rank s a v e) : v ∈ vs := by
    cases s with
    | direct => exact voted hm hs.1
    | high => exact voted hm hs
  have fromHandoff {q : P} {K : PreHistory P (signature V).EventType}
      (sub : K ⊆ M.history.val) {C v} (h : handoff code M.learner r (view
      (corrOf (symbols r).toBase M) q K) C v) : v ∈ vs := by
    obtain ⟨R,hR,_,hv⟩ := h
    have rep {d} (hrep : reportValue M.learner code.rank C R d v) : v ∈ vs := by
      obtain ⟨t,ht,e,het,_,a,_,hs⟩ := hrep
      exact support (M.history.time_subset (sub _ (hR t ht).1.1) _ het) hs
    exact hv.elim rep (fun h => rep h.2)
  have echoR {C v e} (hm : e ∈ M.history.val) (hE : Matches ((Action.echoR C v : Action V r).atom code) e) :
      v ∈ vs := fromHandoff (M.history.time_subset hm) (permitted_of_matches (hb e hm) hE).1
  have readyR {C v e} (hm : e ∈ M.history.val) (hE : Matches ((Action.readyR C v : Action V r).atom code) e) :
      v ∈ vs := by
    have src : ∃ t, t ≪ f ∧ (recoveryRules hb).ready C v t := ⟨e,hm,hm,hE⟩
    obtain ⟨k,_,Q,hQ,ht⟩ := ready_origin (recoveryRules hb) ftime src
    obtain ⟨q,hq,_⟩ := (M.learner k).pairwiseInter hQ hQ
    obtain ⟨t,_,_,htM,htE⟩ := ht q hq
    exact echoR htM htE
  have fromCert {k E} (h : Cert M.learner (view (corrOf (symbols r).toBase M) p H) k E) :
      ∃ t ∈ M.history.val, Matches E t := by
    obtain ⟨Q,hQ,hs⟩ := h
    obtain ⟨q,hq,_⟩ := (M.learner k).pairwiseInter hQ hQ
    obtain ⟨t,_,ht,htE⟩ := hs q hq
    exact ⟨t,incl t ht.1,htE⟩
  cases a with
  | echo v =>
    obtain ⟨t,ht,hE⟩ := seen_iff.mp en.1
    exact proposed t (incl t ht) v hE
  | vote k v n =>
    cases hn : n.val with
    | zero =>
      have premise := en.1
      rw [hn] at premise
      rcases premise with cert | ⟨b,m,_,seen⟩
      · obtain ⟨e,hm,hE⟩ := fromCert cert
        obtain ⟨s,hs,hsE⟩ := seen_iff.mp (permitted_of_matches (hb e hm) (a := .echo v) hE).1
        exact proposed s (M.history.time_subset hm s hs) v hsE
      · obtain ⟨t,ht,hE⟩ := seen_iff.mp seen
        exact voted (incl _ ht) hE
    | succ m =>
      have premise := en.1
      rw [hn] at premise
      obtain ⟨e,hm,hE⟩ := fromCert premise
      exact voted hm hE
  | fast k v =>
    obtain ⟨q,hq⟩ := seq
    obtain ⟨e,ht,_,hE⟩ := own_iff.mp (en q hq)
    have hm := incl _ ht
    obtain ⟨z,hz,hZ⟩ := seen_iff.mp (permitted_of_matches (hb e hm) (a := .echo v) hE).1
    exact proposed z (M.history.time_subset hm z hz) v hZ
  | trigger _ _ => trivial
  | «seal» _ => trivial
  | echoR C v => exact fromHandoff incl en.1
  | readyR C v =>
    rcases en with ⟨k,_,cert⟩ | seen
    · obtain ⟨e,hm,hE⟩ := fromCert cert
      exact echoR hm hE
    · obtain ⟨e,hm,hE⟩ := seen_iff.mp seen
      exact readyR (incl _ hm) hE
  | deliver k v =>
    rcases en with ⟨d,Q,hQ,hs⟩ | ⟨C,_,_,l,_,cert⟩
    · obtain ⟨q,hq,_⟩ := (M.learner k).pairwiseInter hQ hQ
      obtain ⟨e,_,hm,hE⟩ := hs q hq
      exact support (incl _ hm.1) hE
    · obtain ⟨e,hm,hE⟩ := fromCert cert
      exact readyR hm hE

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled
