import ModalDistribution.LowerBound.FiniteHistories.LayeredHistory
import ModalDistribution.LowerBound.HBB4Analysis.StableCompletion

/-! # Honest round prefixes on any quorum -/
namespace ModalDistribution.LowerBound.QuorumRounds
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]
variable (ps : List P) (q₀ : P) (l v : V)

def actors (k : Nat) : List P := if k = 0 then [q₀] else ps

def label : Nat → MaybeEvent (signature V).EventType
  | 0 => .some ⟨.propose, [v]⟩
  | 1 => .some ⟨.echo, [v]⟩
  | k + 2 => .some ⟨.vote k, [l, v]⟩

def time := Layers.time (actors ps q₀) (label l v)
def event := Layers.event (actors ps q₀) (label l v)
def history (n : Nat) : History P (signature V).EventType :=
  ⟨time ps q₀ l v n, Layers.hered _ _ n⟩

omit [Nonempty P] in
theorem label_echo {k : Nat} {u : V}
    (h : label l v k = .some ⟨.echo, [u]⟩) : k = 1 ∧ u = v := by
  match k with
  | 0 => simp [label] at h
  | 1 => exact ⟨rfl, (by simp [label] at h; exact h.symm)⟩
  | k + 2 => simp [label] at h

omit [Nonempty P] in
theorem label_vote {k n : Nat} {a u : V}
    (h : label l v k = .some ⟨.vote n, [a,u]⟩) : k = n + 2 ∧ a = l ∧ u = v := by
  match k with
  | 0 => simp [label] at h
  | 1 => simp [label] at h
  | k + 2 =>
    simp [label] at h
    have hk := EventSymbol.vote.inj h.1
    exact ⟨by omega, h.2.1.symm, h.2.2.symm⟩

omit [Nonempty P] in
theorem label_not_slow (k : Nat) (a u : V) : label l v k ≠ .some ⟨.deliverSlow, [a,u]⟩ := by
  match k with
  | 0 | 1 | k + 2 => simp [label]

omit [Nonempty P] in
theorem label_not_fast (k : Nat) (a u : V) : label l v k ≠ .some ⟨.deliverFast, [a,u]⟩ := by
  match k with
  | 0 | 1 | k + 2 => simp [label]

variable {Q : Set P} {T : Topology (signature V) P}

/-- The same-value round prefix satisfies every original backward rule. -/
theorem backward (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (hQ : Q ∈ (T l).quorums)
    (B : Nat) (M : Model (signature V) P)
    (hH : M.history.val = time ps q₀ l v (B + 3)) (hT : M.learner = T) :
    BackwardRules M (symbols B) := by
  have certificate (k j : Nat) (p : P) (hj : 0 < j) (hjk : j < k) :
      HasCert T l (event ps q₀ l v k p)
        (match label l v j with | .some E => E | .none => ⟨.echo, [v]⟩) := by
    refine ⟨Q, hQ, fun q hq => ?_⟩
    refine ⟨event ps q₀ l v j q, Layers.event_mem _ _ hjk ?_, rfl, ?_⟩
    · change q ∈ actors ps q₀ j
      rw [actors, ite_eq_right (by omega)]
      exact (hps q).mpr hq
    · cases j with
      | zero => omega
      | succ j => cases j <;> rfl
  apply Stable.Construction.backward_of_local
  intro w hw
  rw [hH] at hw
  obtain ⟨k, _, p, _, rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
  have priorEcho {u : V}
      (h : ∃ t ∈ time ps q₀ l v k, t.place = p ∧ t.event = .some ⟨.echo, [u]⟩) : u = v := by
    obtain ⟨t, ht, _, he⟩ := h
    obtain ⟨j, _, q, _, rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    exact (label_echo l v he).2
  have priorVote {a u : V} {n : Nat}
      (h : ∃ t ∈ time ps q₀ l v k, t.place = p ∧ t.event = .some ⟨.vote n, [a,u]⟩) : u = v := by
    obtain ⟨t, ht, _, he⟩ := h
    obtain ⟨j, _, q, _, rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    exact (label_vote l v he).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u he
    obtain ⟨rfl, rfl⟩ := label_echo l v he
    exact ⟨event ps q₀ l u 0 q₀, Layers.event_mem _ _ (by omega)
      (by simp [actors]), rfl⟩
  · intro a u he
    obtain ⟨rfl, rfl, rfl⟩ := label_vote l v he
    rw [hT]
    exact Or.inl (certificate 2 1 p (by omega) (by omega))
  · intro a u n he
    obtain ⟨rfl, rfl, rfl⟩ := label_vote l v he
    rw [hT]
    exact certificate (n + 1 + 2) (n + 2) p (by omega) (by omega)
  · intro a u he
    exact (label_not_slow l v k a u he).elim
  · intro a u he
    exact (label_not_fast l v k a u he).elim
  · intro u z he hz
    exact (label_echo l v he).2.trans (priorEcho hz).symm
  · intro a b u z n he hz _ hne
    exact (hne ((priorVote hz).trans (label_vote l v he).2.2.symm)).elim

end ModalDistribution.LowerBound.QuorumRounds
