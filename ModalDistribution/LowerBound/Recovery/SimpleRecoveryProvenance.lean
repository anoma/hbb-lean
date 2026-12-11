import ModalDistribution.LowerBound.Recovery.SimpleRecoveryProtocol

/-! # Finitely many actions: every permitted value has been proposed

With finitely many learners and the finitely many values proposed in a finite
history, the permitted actions lie in a finite list.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery (Band)
open FrozenRecovery.Concrete (Matches safeSymbols safeModel)
open HeterogeneousRecovery.Concrete (Support)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]

/-- All actions for the learners `ls` and the values `vs`. -/
def actions (ls : List L) (vs : List X) (r : Nat) : List (Action L X r) :=
  vs.map Action.echo ++
    ls.flatMap (fun a => vs.flatMap (fun v => (List.finRange (r+2)).map (Action.vote a v))) ++
    ls.map Action.seal ++
    ls.flatMap (fun a => vs.map (Action.echoR a)) ++
    ls.flatMap (fun a => vs.map (Action.readyR a)) ++
    ls.flatMap (fun a => vs.map (Action.fast a)) ++
    ls.flatMap (fun a => vs.map (Action.deliver a))

def HasValue {r : Nat} (vs : List X) : Action L X r → Prop
  | .echo v | .vote _ v _ | .deliver _ v | .fast _ v | .echoR _ v | .readyR _ v => v ∈ vs
  | .seal _ => True

theorem mem_actions {ls : List L} {vs : List X} (all : ∀ a : L, a ∈ ls)
    {r : Nat} {a : Action L X r} (hv : HasValue vs a) : a ∈ actions ls vs r := by
  have ranks (k : Fin (r+2)) : k ∈ List.finRange (r+2) := List.mem_ofFn.mpr ⟨k,rfl⟩
  cases a <;> simp only [HasValue] at hv <;> simp [actions,List.mem_flatMap,List.mem_map, *]

/-- The visible history may be a strict part of the execution. Each permitted
value comes from a proposal in the full execution. -/
theorem permitted_value {B : L → Nat} {r : Nat} {M : Model (Sig L X) P}
    (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {H : PreHistory P (Sig L X).EventType} (incl : H ⊆ M.history.val) (seq : ∃ q, isSequential q H)
    {p : P} {a : Action L X r} (en : Permitted M.learner B p
      (view (corrOf (symbols r).toBase M) p H) a)
    {vs : List X}
    (proposed : ∀ w ∈ M.history.val, ∀ v : X, w.event = .some ⟨.propose,[.inr v]⟩ → v ∈ vs) :
    HasValue vs a := by
  have voted {e : World P (Sig L X).EventType} {n} {a : L} {v : X} (hm : e ∈ M.history.val)
      (label : Matches ⟨.vote n,[.inl a,.inr v]⟩ e) : v ∈ vs := by
    have vote : ⟪e⟫ ⊨[safeModel r M] (safeSymbols r M).vote (.inl a) (.inr v) n :=
      ofEvent_iff.mpr ⟨label,hm⟩
    obtain ⟨s,hs,hp⟩ := vote_provenance (safetyVM hb he).toBaseProtocol (M.time_le_of_mem hm) vote
    exact proposed s (M.history.time_subset hm s hs) v (ofEvent_iff.mp hp).1
  have support {s : Band} {a : L} {v : X} {e} (hm : e ∈ M.history.val)
      (hs : Support M.learner (vrk B) s (.inl a) (.inr v) e) : v ∈ vs := by
    cases s with
    | direct => exact voted hm hs.1
    | high => exact voted hm hs
  have fromHandoff {q : P} {K : PreHistory P (Sig L X).EventType}
      (sub : K ⊆ M.history.val) {c : L} {v : X} (h : handoff M.learner B r (view
      (corrOf (symbols r).toBase M) q K) c v) : v ∈ vs := by
    obtain ⟨R,hR,_,hv⟩ := h
    have rep {d} (hrep : reports M.learner B (view (corrOf (symbols r).toBase M) q K) c R d v) :
        v ∈ vs := by
      obtain ⟨t,ht,e,het,_,a,_,hs⟩ := hrep
      exact support (M.history.time_subset (sub _ (hR t ht).1.1) _ het) hs
    exact hv.elim rep (fun h => rep h.2)
  have echoR {c : L} {v : X} {e} (hm : e ∈ M.history.val)
      (hE : Matches ((Action.echoR c v : Action L X r).atom) e) : v ∈ vs :=
    fromHandoff (M.history.time_subset hm) (permitted_of_matches (hb e hm) hE).1
  have readyR {c : L} {v : X} {e} (hm : e ∈ M.history.val)
      (hE : Matches ((Action.readyR c v : Action L X r).atom) e) : v ∈ vs := by
    obtain ⟨k,_,Q,hQ,h⟩ := permitted_of_matches (hb e hm) hE
    obtain ⟨q,hq,_⟩ := (M.learner (.inl k)).pairwiseInter hQ hQ
    obtain ⟨t,_,ht,htE⟩ := h q hq
    exact echoR (M.history.time_subset hm t ht.1) htE
  have fromCert {k : Val L X} {E} (h : Cert M.learner (view (corrOf (symbols r).toBase M) p H) k E) :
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
  | «seal» _ => trivial
  | echoR c v => exact fromHandoff incl en.1
  | readyR c v =>
    obtain ⟨k,_,cert⟩ := en
    obtain ⟨e,hm,hE⟩ := fromCert cert
    exact echoR hm hE
  | deliver k v =>
    rcases en with ⟨d,Q,hQ,hs⟩ | ⟨c,l,_,_,cert⟩
    · obtain ⟨q,hq,_⟩ := (M.learner (.inl k)).pairwiseInter hQ hQ
      obtain ⟨e,_,hm,hE⟩ := hs q hq
      exact support (incl _ hm.1) hE
    · obtain ⟨e,hm,hE⟩ := fromCert cert
      exact readyR hm hE

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple
