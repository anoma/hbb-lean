import ModalDistribution.LowerBound.BallotRecoveryCompletion
import ModalDistribution.LowerBound.LayeredHistory

/-!
# Ballot recovery: the rules, the obligations and fairness are satisfiable

`BallotRecovery.lean` proves Agreement from the rules `BR.Rules` and the
assumptions `BR.Env`; `BallotRecoveryLiveness.lean` proves the two liveness
properties for fair histories that also satisfy the obligations `BR.Forward`;
`BallotRecoveryCompletion.lean` builds such histories from the assumptions
`BR.EnvC`. Here is a history that satisfies all of it, in which a learner has a
certificate of each kind and everybody delivers, so those theorems are not about
an empty class.

The history has seven layers over a list `ps` of participants, the quorum of
every learner: all propose `x`; all echo `x`; all cast the direct vote for
`(l, x)`; all promise `x`; all cast the decisive vote for `(l, x)`; all deliver;
all observe. Every tuple sees all earlier layers. Nobody is exposed, every
learner is in the common row, everybody is live, and the obligations are asked
for the learner `l`.

This is the run in which nothing goes wrong. It shows that the definitions are
consistent, not that recovery works.
-/

namespace ModalDistribution.LowerBound.BR.Witness

open scoped PreHistory

set_option autoImplicit false

/-- Six distinct event symbols. -/
inductive Sym where
  | propose | echo | direct | promise | decisive | deliver
  deriving DecidableEq

/-- Values and learners are natural numbers; there are no predicate symbols to speak of. -/
abbrev sig : Signature := ⟨Sym, Unit, Nat⟩

def syms : Symbols sig := ⟨.propose, .echo, .direct, .promise, .decisive, .deliver⟩

variable {P : Type} (ps : List P) (l x : Nat)

/-- The event of each layer; the last layer is an observation. -/
def label : Nat → MaybeEvent sig.EventType
  | 0 => .some (syms.propose x)
  | 1 => .some (syms.echo x)
  | 2 => .some (syms.direct l x)
  | 3 => .some (syms.promise x)
  | 4 => .some (syms.decisive l x)
  | 5 => .some (syms.deliver l x)
  | _ => .none

/-- Everybody acts in every layer. -/
def actors (_ : Nat) : List P := ps

abbrev time (n : Nat) : PreHistory P sig.EventType := Layers.time (actors ps) (label l x) n

abbrev ev (k : Nat) (p : P) : World P sig.EventType := Layers.event (actors ps) (label l x) k p

/-- The first `n` layers. -/
def historyN (n : Nat) : History P sig.EventType := ⟨time ps l x n, Layers.hered _ _ n⟩

/-- Seven layers. -/
def history : History P sig.EventType := historyN ps l x 7

/-- The quorum of every learner is `ps`. -/
def Q (_ : Nat) : Set P := fun p => p ∈ ps

/-- Every learner is in the common row. -/
def row (_ : PreHistory P sig.EventType) (_ : Nat) : Prop := True

/-- Everybody in `ps` is live. -/
def Live : Set P := fun p => p ∈ ps

/-- The obligations are asked for the learner `l`. -/
def Lam : Set Nat := fun l' => l' = l

attribute [local simp] syms Symbols.propose Symbols.echo Symbols.direct Symbols.promise
  Symbols.decisive Symbols.deliver

theorem label_cases {k : Nat} {E : sig.EventType} (h : label l x k = MaybeEvent.some E) :
    (k = 0 ∧ E = syms.propose x) ∨ (k = 1 ∧ E = syms.echo x) ∨ (k = 2 ∧ E = syms.direct l x) ∨
      (k = 3 ∧ E = syms.promise x) ∨ (k = 4 ∧ E = syms.decisive l x) ∨
      (k = 5 ∧ E = syms.deliver l x) := by
  match k, h with
  | 0, h => exact Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩)
  | 2, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩))
  | 3, h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩)))
  | 4, h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩))))
  | 5, h =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (MaybeEvent.some.inj h).symm⟩))))
  | k + 6, h => exact MaybeEvent.noConfusion h

theorem propose_inv {k x' : Nat} (h : label l x k = MaybeEvent.some (syms.propose x')) :
    k = 0 ∧ x' = x := by
  rcases label_cases l x h with ⟨hk, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
    simp at h'
  exact ⟨hk, h'⟩

theorem echo_inv {k x' : Nat} (h : label l x k = MaybeEvent.some (syms.echo x')) :
    k = 1 ∧ x' = x := by
  rcases label_cases l x h with ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
    simp at h'
  exact ⟨hk, h'⟩

theorem direct_inv {k l' x' : Nat} (h : label l x k = MaybeEvent.some (syms.direct l' x')) :
    k = 2 ∧ l' = l ∧ x' = x := by
  rcases label_cases l x h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
    simp at h'
  exact ⟨hk, h'⟩

theorem promise_inv {k x' : Nat} (h : label l x k = MaybeEvent.some (syms.promise x')) :
    k = 3 ∧ x' = x := by
  rcases label_cases l x h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
    simp at h'
  exact ⟨hk, h'⟩

theorem decisive_inv {k l' x' : Nat} (h : label l x k = MaybeEvent.some (syms.decisive l' x')) :
    k = 4 ∧ l' = l ∧ x' = x := by
  rcases label_cases l x h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ <;>
    simp at h'
  exact ⟨hk, h'⟩

theorem deliver_inv {k l' x' : Nat} (h : label l x k = MaybeEvent.some (syms.deliver l' x')) :
    k = 5 ∧ l' = l ∧ x' = x := by
  rcases label_cases l x h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ <;>
    simp at h'
  exact ⟨hk, h'⟩

/-- A tuple with an event lies in one of the first six layers. -/
theorem real_lt {k : Nat} {E : sig.EventType} (h : label l x k = MaybeEvent.some E) : k < 6 := by
  rcases label_cases l x h with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega

theorem mem_inv {n : Nat} {t : World P sig.EventType} (ht : t ∈ time ps l x n) :
    ∃ k, k < n ∧ ∃ p, p ∈ ps ∧ t = ev ps l x k p :=
  (Layers.mem_time (actors ps) (label l x) t n).mp ht

theorem ev_mem {k n : Nat} {p : P} (hk : k < n) (hp : p ∈ ps) : ev ps l x k p ∈ time ps l x n :=
  Layers.event_mem (actors ps) (label l x) hk hp

theorem seq (n : Nat) (p : P) : isSequential (Event := sig.EventType) p (time ps l x n) :=
  Layers.sequential (actors ps) (label l x) n p

theorem not_shows (n : Nat) : ¬ Shows (time ps l x n) :=
  fun ⟨z, hz⟩ => hz (seq ps l x n z)

/-- Only `x` is supported, in any view. -/
theorem sup_value {n : Nat} {y : Nat} (h : Sup syms (Q ps) row (time ps l x n) y) : y = x := by
  obtain ⟨l', ⟨_, ⟨q, _, t', ht', _, hev'⟩, _⟩ | ⟨_, e, he, _, hev', _⟩⟩ := h
  · obtain ⟨j, _, r, _, rfl⟩ := mem_inv ps l x ht'
    exact (direct_inv l x hev').2.2
  · obtain ⟨j, _, r, _, rfl⟩ := mem_inv ps l x he
    exact (decisive_inv l x hev').2.2

/-- Every prefix of the history satisfies the rules. -/
theorem rulesN (n : Nat) : Rules syms (Q ps) row (historyN ps l x n) where
  echoNE := by
    intro t u x' y ht hev hu _ huev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ps l x ht
    obtain ⟨rfl, _⟩ := echo_inv l x hev
    obtain ⟨j, hj, q, _, rfl⟩ := mem_inv ps l x (n := 1) hu
    have := (echo_inv l x huev).1
    omega
  direct? := by
    intro t l' x' ht hev
    obtain ⟨k, _, p, hp, rfl⟩ := mem_inv ps l x ht
    obtain ⟨rfl, rfl, rfl⟩ := direct_inv l x hev
    refine ⟨hp, fun m hm => ⟨ev ps l' x' 1 m, ev_mem ps l' x' (by omega) hm, rfl, rfl⟩, ?_⟩
    rintro ⟨y, _, t', ht', _, hev'⟩
    obtain ⟨j, hj, q, _, rfl⟩ := mem_inv ps l' x' (n := 2) ht'
    have := (promise_inv l' x' hev').1
    omega
  promise? := by
    intro t x' ht hev
    obtain ⟨k, _, p, hp, rfl⟩ := mem_inv ps l x ht
    obtain ⟨rfl, rfl⟩ := promise_inv l x hev
    refine ⟨⟨l, Or.inl ⟨trivial, ⟨p, seq ps l x' 3 p, ev ps l x' 2 p, ev_mem ps l x' (by omega) hp,
      rfl, rfl⟩, fun h => not_shows ps l x' 3 h.1⟩⟩, fun y hy => sup_value ps l x' hy, ?_⟩
    rintro ⟨g, hg, _, hgev, _⟩
    obtain ⟨j, hj, r, _, rfl⟩ := mem_inv ps l x' (n := 3) hg
    have := (promise_inv l x' hgev).1
    omega
  decisive? := by
    intro t l' x' ht hev
    obtain ⟨k, _, p, hp, rfl⟩ := mem_inv ps l x ht
    obtain ⟨rfl, rfl, rfl⟩ := decisive_inv l x hev
    refine ⟨hp, trivial, fun r hr => ⟨seq ps l' x' 4 r, ev ps l' x' 3 r,
      ev_mem ps l' x' (by omega) hr, rfl, rfl, ?_⟩⟩
    rintro g' hg' hg'p ⟨z, hz⟩
    obtain ⟨j, hj, q, _, rfl⟩ := mem_inv ps l' x' (n := 4) hg'
    obtain ⟨rfl, _⟩ := promise_inv l' x' hz
    have hq : q = r := hg'p
    exact Or.inl (hq ▸ rfl)
  deliver? := by
    intro t l' x' ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ps l x ht
    obtain ⟨rfl, rfl, rfl⟩ := deliver_inv l x hev
    exact Or.inr ⟨fun m => ev ps l' x' 4 m,
      ⟨fun m hm => ⟨ev_mem ps l' x' (by omega) hm, rfl, rfl⟩, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩

/-- The history satisfies the rules. -/
theorem rules : Rules syms (Q ps) row (history ps l x) := rulesN ps l x 7

/-- Every echo has the proposal in its past. -/
theorem echo_rule {n : Nat} {t : World P sig.EventType} {x' : Nat}
    (ht : t ∈ (historyN ps l x n).val) (hev : t.event = MaybeEvent.some (syms.echo x')) :
    ∃ s : World P sig.EventType, s ≪ t ∧ s.event = MaybeEvent.some (syms.propose x') := by
  obtain ⟨k, _, p, hp, rfl⟩ := mem_inv ps l x ht
  obtain ⟨rfl, rfl⟩ := echo_inv l x hev
  exact ⟨ev ps l x' 0 p, ev_mem ps l x' (by omega) hp, rfl⟩

/-- The history satisfies the assumptions on the environment, as soon as there
is a participant. -/
theorem env {p₀ : P} (hp₀ : p₀ ∈ ps) : Env (Q ps) row (history ps l x) where
  one := fun p _ hp _ => absurd (seq ps l x 7 p) hp
  meet := fun _ _ _ => ⟨p₀, hp₀, hp₀, seq ps l x 7 p₀⟩
  rowAnti := fun _ _ => trivial

theorem envL {p₀ : P} (hp₀ : p₀ ∈ ps) : EnvL (Q ps) row (history ps l x) where
  meetAt := by
    intro t ht a b _ _
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ps l x ht
    exact ⟨p₀, hp₀, hp₀, seq ps l x k p₀⟩
  rowStable := fun _ _ _ _ _ _ => trivial

/-- The six symbols are distinct. -/
theorem distinct : Distinct syms :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Every prefix satisfies the assumptions under which completions are built. -/
theorem envCN (n : Nat) {p₀ : P} (hp₀ : p₀ ∈ ps) : EnvC (Q ps) row (historyN ps l x n) where
  one := fun p _ hp _ => absurd (seq ps l x n p) hp
  self := fun _ => ⟨p₀, hp₀, seq ps l x n p₀⟩
  meetS := fun hV _ _ => ⟨p₀, hp₀, hp₀, hV p₀ (seq ps l x n p₀)⟩
  rowExp := fun _ _ => trivial

theorem envC {p₀ : P} (hp₀ : p₀ ∈ ps) : EnvC (Q ps) row (history ps l x) := envCN ps l x 7 hp₀

/-- **The completion at work.** From the first two layers alone, the proposals
and the echoes, the history extends, by the participants themselves, to one in
which every participant has delivered. Nothing in the statement says how: the
direct votes and the deliveries are made by `BR.completion`. -/
theorem delivers_from_echoes {p₀ : P} (hp₀ : p₀ ∈ ps) :
    ∃ H' : History P sig.EventType, (historyN ps l x 2).val ⊆ H'.val ∧
      Rules syms (Q ps) row H' ∧ EnvC (Q ps) row H' ∧
      ∀ p, p ∈ ps → Has H'.val p (syms.deliver l x) := by
  obtain ⟨H', hsub, hR', hC', _, _, hdel⟩ := completion_delivers_proposal distinct
    (rulesN ps l x 2) (envCN ps l x 2 hp₀) ps (fun p _ => seq ps l x 2 p) [l] (x := x)
    (fun ht hev => echo_rule ps l x ht hev)
    (by
      intro s y hs hev
      obtain ⟨k, _, p, _, rfl⟩ := mem_inv ps l x hs
      exact (propose_inv l x hev).2)
    ⟨ev ps l x 1 p₀, ev ps l x 0 p₀, ev_mem ps l x (by omega) hp₀, hp₀,
      ev_mem ps l x (by omega) hp₀, rfl⟩
    (l := l) List.mem_cons_self (fun m hm => hm)
  exact ⟨H', hsub, hR', hC', hdel⟩

/-- The last tuple of a participant is its observation. -/
theorem terminal_eq {t : World P sig.EventType} (ht : Terminal (history ps l x) t) :
    ∃ p, p ∈ ps ∧ t = ev ps l x 6 p := by
  obtain ⟨k, hk, p, hp, rfl⟩ := mem_inv ps l x ht.1
  rcases ht.2 (ev ps l x 6 p) (ev_mem ps l x (by omega) hp) rfl with h | h
  · obtain ⟨j, hj, q, _, heq⟩ := mem_inv ps l x (n := k) h
    have hlab : label l x 6 = label l x j := congrArg World.event heq
    have hj6 : j < 6 := by omega
    match j, hj6, hlab with
    | 0, _, hlab => exact MaybeEvent.noConfusion hlab
    | 1, _, hlab => exact MaybeEvent.noConfusion hlab
    | 2, _, hlab => exact MaybeEvent.noConfusion hlab
    | 3, _, hlab => exact MaybeEvent.noConfusion hlab
    | 4, _, hlab => exact MaybeEvent.noConfusion hlab
    | 5, _, hlab => exact MaybeEvent.noConfusion hlab
    | j + 6, hj6, _ => omega
  · exact ⟨p, hp, h.symm⟩

/-- The history is fair, with everybody live. -/
theorem fair : Fair (history ps l x) (Live ps) where
  seq := fun p _ => seq ps l x 7 p
  terminal := by
    intro p hp
    refine ⟨ev ps l x 6 p, ⟨ev_mem ps l x (by omega) hp, fun u hu hup => ?_⟩, rfl⟩
    obtain ⟨k, hk, q, hq, rfl⟩ := mem_inv ps l x hu
    have hqp : q = p := hup
    subst hqp
    by_cases hk6 : k < 6
    · exact Or.inl (ev_mem ps l x hk6 hq)
    · have : k = 6 := by omega
      subst this
      exact Or.inr rfl
  sees := by
    intro t u ht _ hu _ hreal
    obtain ⟨p, _, rfl⟩ := terminal_eq ps l x ht
    obtain ⟨k, _, q, hq, rfl⟩ := mem_inv ps l x hu
    obtain ⟨E, hE⟩ := hreal
    exact ev_mem ps l x (real_lt l x hE) hq

/-- The history satisfies the obligations, for the learner `l`. -/
theorem forward : Forward syms (Q ps) row (history ps l x) (Live ps) (Lam l) where
  echo! := by
    intro t ht _ _ _
    obtain ⟨p, hp, rfl⟩ := terminal_eq ps l x ht
    exact ⟨x, ev ps l x 1 p, ev_mem ps l x (by omega) hp, rfl, rfl⟩
  direct! := by
    intro t ht _ l' x' hl' _ hquorum _
    obtain ⟨p, hp, rfl⟩ := terminal_eq ps l x ht
    have hl : l' = l := hl'
    subst hl
    obtain ⟨ε, hε, _, hεev⟩ := hquorum p hp
    obtain ⟨j, _, q, _, rfl⟩ := mem_inv ps l' x hε
    obtain ⟨_, rfl⟩ := echo_inv l' x hεev
    exact ⟨ev ps l' x' 2 p, ev_mem ps l' x' (by omega) hp, rfl, rfl⟩
  promise! := by
    intro t ht _ x' hsup _
    obtain ⟨p, hp, rfl⟩ := terminal_eq ps l x ht
    have hx : x' = x := sup_value ps l x hsup
    subst hx
    refine ⟨ev ps l x' 3 p, ev_mem ps l x' (by omega) hp, rfl, rfl, ?_⟩
    rintro g' hg' hg'p ⟨z, hz⟩
    obtain ⟨j, _, q, _, rfl⟩ := mem_inv ps l x' hg'
    obtain ⟨rfl, _⟩ := promise_inv l x' hz
    have hq : q = p := hg'p
    exact Or.inl (hq ▸ rfl)
  decisive! := by
    intro t ht _ l' x' hl' _ _ hcur
    obtain ⟨p, hp, rfl⟩ := terminal_eq ps l x ht
    have hl : l' = l := hl'
    subst hl
    obtain ⟨g, hg, _, hgev, _⟩ := (hcur p hp).2
    obtain ⟨j, _, q, _, rfl⟩ := mem_inv ps l' x hg
    obtain ⟨_, rfl⟩ := promise_inv l' x hgev
    refine ⟨ev ps l' x' 4 p, ev_mem ps l' x' (by omega) hp, rfl, rfl, ?_⟩
    rintro r _ g' hg' _ ⟨z, hz⟩
    obtain ⟨i, _, q', hq', rfl⟩ := mem_inv ps l' x' hg'
    obtain ⟨rfl, _⟩ := promise_inv l' x' hz
    exact ev_mem ps l' x' (by omega) hq'
  deliver! := by
    intro t ht _ l' x' hl' hdel
    obtain ⟨p, hp, rfl⟩ := terminal_eq ps l x ht
    have hl : l' = l := hl'
    subst hl
    have hx : x' = x := by
      rcases hdel with hD | ⟨e, he⟩
      · obtain ⟨d, hd, _, hdev⟩ := hD p hp
        obtain ⟨j, _, q, _, rfl⟩ := mem_inv ps l' x hd
        exact (direct_inv l' x hdev).2.2
      · obtain ⟨hem, _, hemev⟩ := he.mem p hp
        obtain ⟨j, _, q, _, heq⟩ := mem_inv ps l' x hem
        rw [heq] at hemev
        exact (decisive_inv l' x hemev).2.2
    subst hx
    exact ⟨ev ps l' x' 5 p, ev_mem ps l' x' (by omega) hp, rfl, rfl⟩

/-- In it `l` has a certificate of direct votes for `x`... -/
theorem fast : DQuorum syms (Q ps) (history ps l x).val l x :=
  fun m hm => ⟨ev ps l x 2 m, ev_mem ps l x (by omega) hm, rfl, rfl⟩

/-- ... and a certificate of decisive votes on one basis. -/
theorem slow : TQuorum syms (Q ps) (history ps l x).val l x :=
  ⟨fun m => ev ps l x 4 m,
    ⟨fun m hm => ⟨ev_mem ps l x (by omega) hm, rfl, rfl⟩, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩

/-- The rules, the assumptions, fairness and the obligations hold together in a
history with a delivery event. -/
theorem nonvacuous {p₀ : P} (hp₀ : p₀ ∈ ps) :
    Rules syms (Q ps) row (history ps l x) ∧ Env (Q ps) row (history ps l x) ∧
      EnvL (Q ps) row (history ps l x) ∧ Fair (history ps l x) (Live ps) ∧
      Forward syms (Q ps) row (history ps l x) (Live ps) (Lam l) ∧
      ∃ t : World P sig.EventType, t ∈ (history ps l x).val ∧
        t.event = MaybeEvent.some (syms.deliver l x) :=
  ⟨rules ps l x, env ps l x hp₀, envL ps l x hp₀, fair ps l x, forward ps l x,
    ev ps l x 5 p₀, ev_mem ps l x (by omega) hp₀, rfl⟩

end ModalDistribution.LowerBound.BR.Witness
