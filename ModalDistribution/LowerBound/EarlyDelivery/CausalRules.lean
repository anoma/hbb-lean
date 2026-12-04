import ModalDistribution.LowerBound.FiniteHistories.EnvironmentOperations
import ModalDistribution.LowerBound.HBB4Analysis.CertificateSafety

/-! # Local rules for a compiler with globally causal correlation

The fixed abstract delivery symbol remains `deliverSlow`. Internally it is the
decision-rank vote. Nonstandard pasts permit proposal-backed recovery guarded
against every delivery in the symmetric-transitive correlation closure.
-/
namespace ModalDistribution.LowerBound.Causal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]

/-- Symmetric-transitive closure, with no reflexivity added. -/
inductive Closure {A : Type} (R : A → A → Prop) : A → A → Prop
  | edge {a b} : R a b → Closure R a b
  | symm {a b} : Closure R a b → Closure R b a
  | trans {a b c} : Closure R a b → Closure R b c → Closure R a c

namespace Closure
variable {A : Type} {R R' : A → A → Prop}
theorem mono (h : ∀ a b, R a b → R' a b) {a b} (hc : Closure R a b) : Closure R' a b := by
  induction hc with
  | edge hc => exact .edge (h _ _ hc)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
theorem of_per (hs : ∀ a b, R a b → R b a)
    (ht : ∀ a b c, R a b → R b c → R a c) {a b} (hc : Closure R a b) : R a b := by
  induction hc with
  | edge hc => exact hc
  | symm _ ih => exact hs _ _ ih
  | trans _ _ ih ih' => exact ht _ _ _ ih ih'
end Closure

def auxiliary {V : Type} (B : Nat) : ThyHBB4C.ProtocolSignature (signature V) :=
  { symbols B with
    voteSymb := fun n => if n = B then .deliverSlow else .vote n
    deliverSlowSymb := .vote B }

structure Context (V P : Type) where
  T : Topology (signature V) P
  κ : Correlation (signature V) P

namespace Context
variable (C : Context V P)
def run (B : Nat) (Live : Set P) (H : History P (signature V).EventType) : Model (signature V) P :=
  EnvironmentOperations.model (symbols B).toBase C.T C.κ Live H

def Standard (B : Nat) (h : PreHistory P (signature V).EventType) : Prop :=
  ∃ hh : isHereditarilyTransitive h,
    Env (auxiliary B) (C.run B (fun _ => False) ⟨h,hh⟩)

def Compatible (p : P) (h : PreHistory P (signature V).EventType) (a v : V) : Prop :=
  ∀ b u, Closure (C.κ p h) a b → ∀ t ∈ h,
    t.event = .some ⟨.deliverSlow, [b,u]⟩ → v = u

def WellFormed (B : Nat) (E : (signature V).EventType) : Prop :=
  (∃ v, E = ⟨.propose,[v]⟩) ∨ (∃ v, E = ⟨.echo,[v]⟩) ∨
    ∃ n, n ≤ B ∧ ∃ a v, E = ⟨(auxiliary B).voteSymb n,[a,v]⟩

/-- Every clause depends only on the acting world and fixed interpretations. -/
def Allowed (B : Nat) (w : World P (signature V).EventType) : Prop :=
  ∀ E, w.event = .some E → Context.WellFormed B E ∧
    ((Stable.Construction.LocalRules (auxiliary B) C.T C.κ w ∧
      ∀ a v, E = ⟨.deliverSlow,[a,v]⟩ → C.Compatible w.place w.time a v) ∨
     (¬C.Standard B w.time ∧ ∃ a v, E = ⟨.deliverSlow,[a,v]⟩ ∧
       (∃ t ∈ w.time, t.event = .some ⟨.propose,[v]⟩) ∧
       C.Compatible w.place w.time a v))

def Executions (B : Nat) (M : Model (signature V) P) : Prop :=
  ∀ w ∈ M.history.val, C.Allowed B w
end Context

/-- The auxiliary proposal symbol is distinct from every protocol-owned symbol. -/
theorem auxiliary_distinct (B : Nat) : DistinctSymbols (auxiliary (V := V) B) := by
  constructor <;> intros <;> simp [auxiliary, symbols] <;> split <;> simp

/-- A permitted delivery carries the explicit compatibility guard. -/
theorem delivery_compatible (C : Context V P) (B : Nat)
    {w : World P (signature V).EventType} (hw : C.Allowed B w) {a v : V}
    (he : w.event = .some ⟨.deliverSlow,[a,v]⟩) : C.Compatible w.place w.time a v := by
  rcases (hw _ he).2 with ⟨_,hc⟩ | ⟨_,b,u,he',_,hc⟩
  · exact hc a v rfl
  · have ha := congrArg Signature.Event.args he'
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact hc

theorem proposal_allowed (C : Context V P) (B : Nat) (p : P)
    (h : PreHistory P (signature V).EventType) (v : V) :
    C.Allowed B (p,.some ⟨.propose,[v]⟩,h) := by
  intro E he
  have heq : E = ⟨.propose,[v]⟩ := (MaybeEvent.some.inj he).symm
  subst E
  refine ⟨Or.inl ⟨v,rfl⟩, Or.inl ⟨?_, ?_⟩⟩
  · constructor
    · intro u hh; simp [World.event, auxiliary, symbols] at hh
    · intro a u hh
      simp [World.event, auxiliary, symbols] at hh
    · intro a u n hh
      simp [World.event, auxiliary, symbols] at hh
    · intro a u hh; simp [World.event, auxiliary, symbols] at hh
    · intro a u hh; simp [World.event, auxiliary, symbols] at hh
    · intro u z hh; simp [World.event, auxiliary, symbols] at hh
    · intro a b u z n hh
      simp [World.event, auxiliary, symbols] at hh
  · intro a u hh; cases hh

/-- Standardness restricts to every actual possible time, rather than to
arbitrary downward-closed subsets. -/
theorem standard_prefix (C : Context V P) (B : Nat)
    {H : History P (signature V).EventType} (hs : C.Standard B H.val)
    (K : History P (signature V).EventType) (hp : K.val ⪯ H.val) :
    C.Standard B K.val := by
  obtain ⟨hh,he⟩ := hs
  exact ⟨K.hered, EnvironmentOperations.env_prefix he K hp⟩

theorem standard_env (C : Context V P) (B : Nat)
    (H : History P (signature V).EventType) (Live : Set P)
    (hs : C.Standard B H.val) : Env (auxiliary B) (C.run B Live H) := by
  obtain ⟨hh,he⟩ := hs
  exact EnvironmentOperations.env_transfer
    (M := C.run B (fun _ => False) ⟨H.val,hh⟩) (N := C.run B Live H) rfl
    ((EnvironmentOperations.model_correlation _ _ _ _ _).trans
      (EnvironmentOperations.model_correlation _ _ _ _ _).symm) rfl he

/-- In standard histories every delivery is an ordinary decision-rank vote. -/
theorem standard_backward (C : Context V P) (B : Nat)
    {M : Model (signature V) P} (hb : C.Executions B M)
    (hT : M.learner = C.T) (hκ : corrOf (auxiliary B).toBase M = C.κ)
    (hs : C.Standard B M.history.val) : BackwardRules M (auxiliary B) := by
  apply Stable.Construction.backward_of_local
  intro w hw
  cases he : w.event with
  | none =>
    constructor <;> intros <;> simp_all [World.event]
  | some E =>
    rcases (hb w hw E he).2 with ⟨hl,_⟩ | ⟨hn,_⟩
    · rw [hT,hκ]; exact hl
    · exact False.elim (hn (standard_prefix C B hs
        ⟨w.time,M.history.time_hered hw⟩ (M.time_le_of_mem hw)))

theorem echo_provenance (C : Context V P) (B : Nat)
    {w : World P (signature V).EventType} (hw : C.Allowed B w) {v : V}
    (he : w.event = .some ⟨.echo,[v]⟩) :
    ∃ t ∈ w.time, t.event = .some ⟨.propose,[v]⟩ := by
  rcases (hw _ he).2 with ⟨hl,_⟩ | ⟨_,a,u,ha,_⟩
  · exact hl.echo v he
  · cases ha

/-- No finite recovery or vote chain creates an unproposed value. -/
theorem vote_provenance (C : Context V P) (B : Nat)
    {M : Model (signature V) P} (hb : C.Executions B M)
    {w : World P (signature V).EventType} (hw : w ∈ M.history.val) {a v : V} {n : Nat}
    (he : w.event = .some ⟨(auxiliary B).voteSymb n,[a,v]⟩) :
    ∃ t ∈ w.time, t.event = .some ⟨.propose,[v]⟩ := by
  have witness {w : World P (signature V).EventType} {a : V} {E : (signature V).EventType}
      (hc : HasCert C.T a w E) : ∃ t ∈ w.time, t.event = .some E := by
    obtain ⟨Q,hQ,hc⟩ := hc
    obtain ⟨p,hp⟩ := Semifilter.quorum_nonempty hQ
    obtain ⟨t,ht,_,he⟩ := hc p hp
    exact ⟨t,ht,he⟩
  have go : ∀ k, ∀ w : World P (signature V).EventType, worldDepth w = k →
      w ∈ M.history.val → ∀ a v n,
      w.event = .some ⟨(auxiliary B).voteSymb n,[a,v]⟩ →
      ∃ t ∈ w.time, t.event = .some ⟨.propose,[v]⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hk hw a v n he
      rcases (hb w hw _ he).2 with ⟨hl,_⟩ | ⟨_,b,u,he',hp,_⟩
      · have descend (t : World P (signature V).EventType) (ht : t ∈ w.time)
            (b : V) (m : Nat) (he : t.event = .some ⟨(auxiliary B).voteSymb m,[b,v]⟩) :
            ∃ s ∈ w.time, s.event = .some ⟨.propose,[v]⟩ := by
          obtain ⟨s,hs,he⟩ := ih (worldDepth t) (hk ▸ worldDepth_lt_of_accessible ht)
            t rfl (M.history.time_subset hw t ht) b v m he
          exact ⟨s,accessible_trans (M.time_le_of_mem hw) hs ht,he⟩
        cases n with
        | zero =>
          rcases hl.voteZero a v he with hc | ⟨b,m,_,t,ht,he⟩
          · obtain ⟨t,ht,he⟩ := witness hc
            obtain ⟨s,hs,he⟩ := echo_provenance C B
              (hb t (M.history.time_subset hw t ht)) he
            exact ⟨s,accessible_trans (M.time_le_of_mem hw) hs ht,he⟩
          · exact descend t ht b m he
        | succ n =>
          obtain ⟨t,ht,he⟩ := witness (hl.voteSucc a v n he)
          exact descend t ht a n he
      · have ha := congrArg Signature.Event.args he'
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl,rfl⟩ := ha
        exact hp
  exact go _ w rfl hw a v n he

end ModalDistribution.LowerBound.Causal
