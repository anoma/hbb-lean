import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryProtocol
import ModalDistribution.LowerBound.FiniteHistories.LayeredHistory

/-!
# Ballot recovery on the fuse topology with two fuses: depth four, and no less

The fuse topology of `Topology.lean` with `D = 2` has a hub `f 0`, two fuses
`f 1`, `f 2`, the learner `L = g 0` with quorum `{f 1, f 2}`, a learner `g i`
with quorum `{f i, f 0}` for each fuse, and learners with quorum `{f 0}`. All of
`L`, `g 1`, `g 2` are correlated until a fuse is exposed, which removes its
learner. The standard assumptions allow one fuse to be exposed: budget one.

On it the lower bound of `Theorem.lean` says that an honest delivery for `L` by
its quorum, after a proposal, has depth at least `4`, for every correct
protocol. `HBB4.Local` attains `5` there (`HBB4.Local.finite_live_exact_witness`
with `B = 1`). This file shows that the BR rules attain `4`:

* `protocol`: `brProtocol` with the quorums and the common row of the topology.
* `protocol_correct`, `protocol_hidingCompletion`.
* `protocol_covers`: its environment assumptions follow from the standard ones,
  when every participant is the hub or a fuse.
* `depth_bound`: so the lower bound applies to it: depth at least `4`.
* `exact_witness`: a fair execution with the quorum of `L` live and an honest
  delivery for `L`, by its quorum, after a proposal, of depth exactly `4`.
* `finiteProtocol` and `finite_optimal`: the same over three participants and
  four values, in one statement.
-/

namespace ModalDistribution.LowerBound.BR.Fuse

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open scoped Formula PreHistory

set_option autoImplicit false

/-- Six event symbols. -/
inductive ESym where
  | propose | echo | direct | promise | decisive | deliver
  deriving DecidableEq

/-- Two predicate symbols. -/
inductive PSym where
  | live | corr
  deriving DecidableEq

/-- The signature over a type of values. -/
abbrev sig (V : Type) : Signature := ⟨ESym, PSym, V⟩

def syms {V : Type} : Symbols (sig V) := ⟨.propose, .echo, .direct, .promise, .decisive, .deliver⟩

theorem distinct {V : Type} : Distinct (syms (V := V)) :=
  ⟨by simp [syms], by simp [syms], by simp [syms], by simp [syms], by simp [syms],
    by simp [syms]⟩

/-- The vocabulary of the framework. -/
abbrev τ {V : Type} : ProtocolSignature (sig V) := syms.toBase PSym.live PSym.corr

variable {V P : Type} [Nonempty P] (π : Params (sig V) P)

/-! ## The environment -/

omit [Nonempty P] in
/-- The correlation relation of the fuse topology has one common row. -/
theorem rowCorr_fuse : rowCorr π.fuseOk = π.κ := rfl

omit [Nonempty P] in
/-- With two fuses and no participant besides the hub and the fuses, a history in
which the hub and a fuse are sequential meets the assumptions of the BR rules. -/
theorem envC_of_envOKAt (hD : π.D = 2) (hP : ∀ p : P, ∃ i, i ≤ π.D ∧ p = π.f i)
    {H : History P (sig V).EventType} (h : π.EnvOKAt H.val) : EnvC π.base π.fuseOk H where
  one := by
    intro p q hp hq
    obtain ⟨h0, k, hk, hks⟩ := h
    obtain ⟨i, hi, rfl⟩ := hP p
    obtain ⟨j, hj, rfl⟩ := hP q
    have hi0 : i ≠ 0 := fun e => hp (by rw [e]; exact h0)
    have hik : i ≠ k := fun e => hp (by rw [e]; exact hks)
    have hj0 : j ≠ 0 := fun e => hq (by rw [e]; exact h0)
    have hjk : j ≠ k := fun e => hq (by rw [e]; exact hks)
    have hk1 := hk.1
    have hk2 := hk.2
    have hij : i = j := by omega
    rw [hij]
  self := by
    intro a
    obtain ⟨h0, k, hk, hks⟩ := h
    by_cases ha : a = π.g 0
    · exact ⟨π.f k, Or.inr ⟨k, hk, rfl, Or.inl ha⟩, hks⟩
    · exact ⟨π.f 0, Or.inl ⟨ha, rfl⟩, h0⟩
  meetS := by
    intro W a b hW ha hb
    obtain ⟨h0, k, hk, hks⟩ := h
    rcases ha with rfl | ⟨i, hi, rfl, hsi⟩
    · rcases hb with rfl | ⟨j, hj, rfl, hsj⟩
      · exact ⟨π.f k, Or.inr ⟨k, hk, rfl, Or.inl rfl⟩, Or.inr ⟨k, hk, rfl, Or.inl rfl⟩, hW _ hks⟩
      · exact ⟨π.f j, Or.inr ⟨j, hj, rfl, Or.inl rfl⟩, Or.inr ⟨j, hj, rfl, Or.inr rfl⟩, hsj⟩
    · rcases hb with rfl | ⟨j, hj, rfl, hsj⟩
      · exact ⟨π.f i, Or.inr ⟨i, hi, rfl, Or.inr rfl⟩, Or.inr ⟨i, hi, rfl, Or.inl rfl⟩, hsi⟩
      · exact ⟨π.f 0, Or.inl ⟨π.g_fuse_ne_zero hi, rfl⟩, Or.inl ⟨π.g_fuse_ne_zero hj, rfl⟩,
          hW _ h0⟩
  rowExp := by
    intro W W' l hW hl
    rcases hl with hl | ⟨i, hi, rfl, hs⟩
    · exact Or.inl hl
    · exact Or.inr ⟨i, hi, rfl, hW _ hs⟩

/-- The standard assumption `EnvOK` gives the assumptions of the BR rules. -/
theorem envC_of_envOK (hD : π.D = 2) (hP : ∀ p : P, ∃ i, i ≤ π.D ∧ p = π.f i)
    {M : Model (sig V) P} (hT : M.learner = π.T) (hκ : corrOf τ M = π.κ) (hEnv : EnvOK τ M) :
    EnvC π.base π.fuseOk M.history :=
  envC_of_envOKAt π hD hP (π.envOKAt_of_envOK hT hκ hEnv (PreHistory.happensBeforeEq_refl _))

/-- Conversely, the assumptions of the BR rules give `EnvOK`. -/
theorem envOK_of_envC {M : Model (sig V) P} (hT : M.learner = π.T) (hκ : corrOf τ M = π.κ)
    (hC : EnvC π.base π.fuseOk M.history) : EnvOK τ M := by
  apply π.envOK_of hT hκ
  intro t ht
  have hsub : t ⊆ M.history.val := by
    rcases (PreHistory.happensBeforeEq_iff _ _).1 ht with hlt | heq
    · exact History.subset_of_happensBefore (H := M.history) hlt
    · rw [heq]; exact fun _ h => h
  constructor
  · obtain ⟨n, hn, hs⟩ := hC.self (π.g (π.D + 1))
    rcases hn with ⟨_, rfl⟩ | ⟨i, hi, _, h | h⟩
    · exact seq_mono hsub hs
    · exact absurd (π.g_inj (Nat.le_refl _) (Nat.zero_le _) h) (by omega)
    · exact absurd (π.g_inj (Nat.le_refl _) (Nat.le_succ_of_le hi.2) h)
        (by have := hi.2; omega)
  · obtain ⟨n, hn, hs⟩ := hC.self (π.g 0)
    obtain ⟨i, hi, rfl⟩ := π.mem_Q.mp hn
    exact ⟨i, hi, seq_mono hsub hs⟩

/-! ## The protocol -/

/-- The BR rules on the fuse topology. -/
def protocol (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V) :
    Protocol (sig V) P τ :=
  brProtocol syms π.base π.fuseOk PSym.live PSym.corr distinct π.T participants hall ls

theorem protocol_correct (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V)
    (hls : ∀ l, l ∈ ls) : (protocol π participants hall ls).Correct :=
  brProtocol_correct (σ := syms) (Q := π.base) (row := π.fuseOk) PSym.live PSym.corr distinct
    π.T participants hall ls hls (fun _ _ hO m hm => hO m hm)

theorem protocol_hidingCompletion (participants : List P) (hall : ∀ p, p ∈ participants)
    (ls : List V) : (protocol π participants hall ls).HidingCompletion :=
  brProtocol_hidingCompletion (σ := syms) (Q := π.base) (row := π.fuseOk) PSym.live PSym.corr
    distinct π.T participants hall ls

/-- The protocol covers every environment the standard assumptions allow on the
topology with two fuses. This is the hypothesis of the lower bound. -/
theorem protocol_covers (hD : π.D = 2) (hP : ∀ p : P, ∃ i, i ≤ π.D ∧ p = π.f i)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V)
    (M : Model (sig V) P) (hT : M.learner = π.T) (hκ : corrOf τ M = π.κ) (hEnv : EnvOK τ M) :
    (protocol π participants hall ls).env M :=
  ⟨envC_of_envOK π hD hP hT hκ hEnv, hT, hκ⟩

/-- **The lower bound applies.** A delivery for `L` by its quorum, with an honest
cone and after a proposal, has depth at least `4`. -/
theorem depth_bound (hD : π.D = 2) (hP : ∀ p : P, ∃ i, i ≤ π.D ∧ p = π.f i)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V) (hls : ∀ l, l ∈ ls) :
    ∀ M ∈ (protocol π participants hall ls).executionsOn π.T π.κ, ∀ d ∈ M.history.val,
      ∀ v : V, (⟪d⟫ ⊨[M] τ.deliver (π.g 0) v) → UsesOnly π.Q d → HonestCone d →
        AfterProposal τ d → 4 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hhon hafter
  have h := fuse_depth_lower_bound_proposal (protocol π participants hall ls)
    (protocol_correct π participants hall ls hls) π (by omega)
    (fun N hT hκ hE _ _ => protocol_covers π hD hP participants hall ls N hT hκ hE)
    (fun N he => envOK_of_envC π he.2.1 he.2.2 he.1) M hM d hd v hdel hQ hhon hafter
  omega

/-! ## A delivery of depth four -/

section Witness

/-- The first fuse proposes; then both fuses act in every layer. -/
def actors (k : Nat) : List P := if k = 0 then [π.f 1] else [π.f 1, π.f 2]

/-- Proposal, echoes, direct votes, deliveries. -/
def label : Nat → MaybeEvent (sig V).EventType
  | 0 => .some (syms.propose (π.g 0))
  | 1 => .some (syms.echo (π.g 0))
  | 2 => .some (syms.direct (π.g 0) (π.g 0))
  | 3 => .some (syms.deliver (π.g 0) (π.g 0))
  | _ => .none

abbrev time (n : Nat) : PreHistory P (sig V).EventType := Layers.time (actors π) (label π) n

abbrev ev (k : Nat) (p : P) : World P (sig V).EventType := Layers.event (actors π) (label π) k p

/-- Four layers. -/
def history : History P (sig V).EventType := ⟨time π 4, Layers.hered _ _ 4⟩

/-- The model: nobody is marked live. -/
def model : Model (sig V) P := mkModel τ π.T π.fuseOk (history π) (fun _ => False)

attribute [local simp] syms Symbols.propose Symbols.echo Symbols.direct Symbols.promise
  Symbols.decisive Symbols.deliver

omit [Nonempty P] in
theorem label_cases {k : Nat} {E : (sig V).EventType} (h : label π k = MaybeEvent.some E) :
    (k = 0 ∧ E = syms.propose (π.g 0)) ∨ (k = 1 ∧ E = syms.echo (π.g 0)) ∨
      (k = 2 ∧ E = syms.direct (π.g 0) (π.g 0)) ∨ (k = 3 ∧ E = syms.deliver (π.g 0) (π.g 0)) := by
  match k, h with
  | 0, h => exact Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩)
  | 2, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩))
  | 3, h => exact Or.inr (Or.inr (Or.inr ⟨rfl, (MaybeEvent.some.inj h).symm⟩))
  | k + 4, h => exact (nomatch h)

omit [Nonempty P] in
theorem echo_inv {k : Nat} {x : V} (h : label π k = MaybeEvent.some (syms.echo x)) :
    k = 1 ∧ x = π.g 0 := by
  rcases label_cases π h with ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

omit [Nonempty P] in
theorem direct_inv {k : Nat} {l x : V} (h : label π k = MaybeEvent.some (syms.direct l x)) :
    k = 2 ∧ l = π.g 0 ∧ x = π.g 0 := by
  rcases label_cases π h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

omit [Nonempty P] in
theorem deliver_inv {k : Nat} {l x : V} (h : label π k = MaybeEvent.some (syms.deliver l x)) :
    k = 3 ∧ l = π.g 0 ∧ x = π.g 0 := by
  rcases label_cases π h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

omit [Nonempty P] in
theorem promise_inv {k : Nat} {x : V} (h : label π k = MaybeEvent.some (syms.promise x)) :
    False := by
  rcases label_cases π h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'

omit [Nonempty P] in
theorem decisive_inv {k : Nat} {l x : V} (h : label π k = MaybeEvent.some (syms.decisive l x)) :
    False := by
  rcases label_cases π h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'

omit [Nonempty P] in
theorem mem_inv {n : Nat} {t : World P (sig V).EventType} (ht : t ∈ time π n) :
    ∃ k, k < n ∧ ∃ p, p ∈ actors π k ∧ t = ev π k p :=
  (Layers.mem_time (actors π) (label π) t n).mp ht

omit [Nonempty P] in
theorem ev_mem {k n : Nat} {p : P} (hk : k < n) (hp : p ∈ actors π k) : ev π k p ∈ time π n :=
  Layers.event_mem (actors π) (label π) hk hp

omit [Nonempty P] in
theorem seq (n : Nat) (p : P) : isSequential (Event := (sig V).EventType) p (time π n) :=
  Layers.sequential (actors π) (label π) n p

omit [Nonempty P] in
theorem first_actor (k : Nat) : π.f 1 ∈ actors π k := by
  unfold actors
  split <;> simp

omit [Nonempty P] in
theorem mem_actors_pos {k : Nat} (hk : 0 < k) {p : P} :
    p ∈ actors π k ↔ p = π.f 1 ∨ p = π.f 2 := by
  unfold actors
  rw [ite_eq_right (by omega)]
  simp

omit [Nonempty P] in
/-- With two fuses, the quorum of `L` is the two fuses. -/
theorem mem_base (hD : π.D = 2) {p : P} : p ∈ π.base (π.g 0) ↔ p = π.f 1 ∨ p = π.f 2 := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := π.mem_Q.mp hp
    have h1 := hi.1
    have h2 := hi.2
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact π.mem_Q.mpr ⟨1, ⟨Nat.le_refl 1, by omega⟩, rfl⟩
    · exact π.mem_Q.mpr ⟨2, ⟨by omega, by omega⟩, rfl⟩

omit [Nonempty P] in
theorem actor_in_Q (hD : π.D = 2) {k : Nat} {p : P} (hp : p ∈ actors π k) : p ∈ π.Q := by
  apply (mem_base π hD).mpr
  by_cases hk : k = 0
  · subst hk
    have : p = π.f 1 := by simpa [actors] using hp
    exact Or.inl this
  · exact (mem_actors_pos π (by omega)).mp hp

omit [Nonempty P] in
/-- The four layers satisfy the rules. -/
theorem rules (hD : π.D = 2) : Rules syms π.base π.fuseOk (history π) where
  echoNE := by
    intro t u x y ht hev hu _ huev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π ht
    obtain ⟨rfl, _⟩ := echo_inv π hev
    obtain ⟨j, hj, q, _, rfl⟩ := mem_inv π (n := 1) hu
    have := (echo_inv π huev).1
    omega
  direct? := by
    intro t l x ht hev
    obtain ⟨k, _, p, hp, rfl⟩ := mem_inv π ht
    obtain ⟨rfl, rfl, rfl⟩ := direct_inv π hev
    refine ⟨actor_in_Q π hD hp, fun m hm => ⟨ev π 1 m, ev_mem π (by omega)
      ((mem_actors_pos π (by omega)).mpr ((mem_base π hD).mp hm)), rfl, rfl⟩, ?_⟩
    rintro ⟨y, _, t', ht', _, hev'⟩
    obtain ⟨j, _, q, _, rfl⟩ := mem_inv π (n := 2) ht'
    exact promise_inv π hev'
  promise? := by
    intro t x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π ht
    exact (promise_inv π hev).elim
  decisive? := by
    intro t l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π ht
    exact (decisive_inv π hev).elim
  deliver? := by
    intro t l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π ht
    obtain ⟨rfl, rfl, rfl⟩ := deliver_inv π hev
    exact Or.inl fun m hm => ⟨ev π 2 m, ev_mem π (by omega)
      ((mem_actors_pos π (by omega)).mpr ((mem_base π hD).mp hm)), rfl, rfl⟩

omit [Nonempty P] in
theorem echoRule : EchoRule syms (history π) := by
  intro t x ht hev
  obtain ⟨k, _, p, _, rfl⟩ := mem_inv π ht
  obtain ⟨rfl, rfl⟩ := echo_inv π hev
  exact ⟨ev π 0 (π.f 1), ev_mem π (by omega) (first_actor π 0), rfl⟩

omit [Nonempty P] in
theorem envOKAt : π.EnvOKAt (history π).val :=
  ⟨seq π 4 _, 1, ⟨Nat.le_refl 1, π.D_pos⟩, seq π 4 _⟩

/-- The delivery by the second fuse. -/
abbrev delivery : World P (sig V).EventType := ev π 3 (π.f 2)

omit [Nonempty P] in
theorem delivery_mem : delivery π ∈ (history π).val :=
  ev_mem π (by omega) ((mem_actors_pos π (by omega)).mpr (Or.inr rfl))

omit [Nonempty P] in
theorem cone_subset : cone (delivery π) ⊆ time π 4 := by
  intro t ht
  rcases mem_cone.mp ht with rfl | ht
  · exact delivery_mem π
  · exact Layers.time_subset (actors π) (label π) (by omega) t ht

omit [Nonempty P] in
theorem honest_cone : HonestCone (delivery π) := by
  intro q t u ht hu htp hup
  exact seq π 4 q t u (cone_subset π t ht) (cone_subset π u hu) htp hup

omit [Nonempty P] in
theorem uses_only (hD : π.D = 2) : UsesOnly π.Q (delivery π) := by
  refine ⟨(mem_base π hD).mpr (Or.inr rfl), ?_⟩
  intro t ht
  obtain ⟨k, _, q, hq, rfl⟩ := mem_inv π ht
  exact actor_in_Q π hD hq

omit [Nonempty P] in
/-- The deliverer is not the proposer: everything it does comes after the
proposal. -/
theorem after_proposal (hD : π.D = 2) : AfterProposal τ (delivery π) := by
  intro t ht htp
  obtain ⟨k, _, q, hq, rfl⟩ := mem_inv π (cone_subset π t ht)
  have hq2 : q = π.f 2 := htp
  have hne : π.f 2 ≠ π.f 1 := π.f_ne (by omega) (by omega) (by omega)
  have hk : 0 < k := by
    by_cases hk0 : k = 0
    · subst hk0
      have hq1 : q = π.f 1 := by simpa [actors] using hq
      exact (hne (hq2.symm.trans hq1)).elim
    · omega
  exact ⟨ev π 0 (π.f 1), ev_mem π hk (first_actor π 0), π.g 0, rfl⟩

omit [Nonempty P] in
theorem depth_delivery : worldDepth (delivery π) = 4 :=
  Layers.height_time (actors π) (label π) (fun k => ⟨π.f 1, first_actor π k⟩) 3

/-- **Depth four is attained.** A fair execution of the protocol, within its
environment assumptions, with exactly the quorum of `L` live, in which a
delivery for `L` by its quorum, with an honest cone and after a proposal, has
depth exactly `4`. -/
theorem exact_witness (hD : π.D = 2) (hP : ∀ p : P, ∃ i, i ≤ π.D ∧ p = π.f i)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V) :
    ∃ M ∈ (protocol π participants hall ls).executions,
      (protocol π participants hall ls).env M ∧ (protocol π participants hall ls).fair M ∧
      (∀ p h, IsLive τ M p h ↔ p ∈ π.Q) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] τ.deliver (π.g 0) (π.g 0)) ∧
        UsesOnly π.Q d ∧ HonestCone d ∧ AfterProposal τ d ∧ worldDepth d = 4 := by
  have hM₀ : model π ∈ (protocol π participants hall ls).executions :=
    ⟨rules π hD, echoRule π⟩
  have henv₀ : (protocol π participants hall ls).env (model π) :=
    ⟨envC_of_envOKAt π hD hP (envOKAt π), rfl, mkModel_corrOf _ _ _ _ _⟩
  obtain ⟨M, hM, hfair, henv, _, _, hlive, hsub, _⟩ :=
    (protocol π participants hall ls).fair_completion (model π) hM₀ henv₀ π.Q
      (fun p _ => seq π 4 p)
  exact ⟨M, hM, henv, hfair, hlive, delivery π, hsub _ (delivery_mem π),
    ofEvent_iff.mpr ⟨rfl, hsub _ (delivery_mem π)⟩, uses_only π hD, honest_cone π,
    after_proposal π hD, depth_delivery π⟩

end Witness

/-! ## Three participants, four values -/

/-- The fuse topology with two fuses over three participants and four values. -/
def params : Params (sig (Fin 4)) (Fin 3) where
  f := fun i => ⟨i % 3, Nat.mod_lt _ (by omega)⟩
  g := fun i => ⟨i % 4, Nat.mod_lt _ (by omega)⟩
  D := 2
  f_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < 3 := by omega
    have hj' : j < 3 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  g_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < 4 := by omega
    have hj' : j < 4 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  D_pos := by omega

theorem params_all (p : Fin 3) : ∃ i, i ≤ params.D ∧ p = params.f i :=
  ⟨p.val, Nat.le_of_lt_succ p.isLt, Fin.ext (Nat.mod_eq_of_lt p.isLt).symm⟩

/-- The BR rules as a protocol on that topology, every value a learner. -/
def finiteProtocol : Protocol (sig (Fin 4)) (Fin 3) τ :=
  protocol params (List.finRange 3) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩) (List.finRange 4)

theorem finiteProtocol_correct : finiteProtocol.Correct :=
  protocol_correct params _ _ _ (fun l => List.mem_ofFn.mpr ⟨l, rfl⟩)

theorem finiteProtocol_hidingCompletion : finiteProtocol.HidingCompletion :=
  protocol_hidingCompletion params _ _ _

/-- The lower bound, for this protocol. -/
theorem finiteProtocol_depth_bound :
    ∀ M ∈ finiteProtocol.executionsOn params.T params.κ, ∀ d ∈ M.history.val, ∀ v : Fin 4,
      (⟪d⟫ ⊨[M] τ.deliver (params.g 0) v) → UsesOnly params.Q d → HonestCone d →
        AfterProposal τ d → 4 ≤ worldDepth d :=
  depth_bound params rfl params_all _ _ _ (fun l => List.mem_ofFn.mpr ⟨l, rfl⟩)

/-- **Optimal on the topology with two fuses.**

1. The BR protocol is correct, has the scheduling property, covers every
   environment the standard assumptions allow, and assumes no more than they do
   about quorums of correlated learners.
2. It has a fair execution, with exactly the quorum of `L` live, in which a
   delivery for `L` by its quorum, with an honest cone and after a proposal, has
   depth `4`.
3. In no execution of a correct protocol that covers these environments does
   such a delivery have depth less than `4`. -/
theorem finite_optimal :
    (finiteProtocol.Correct ∧ finiteProtocol.HidingCompletion ∧
      (∀ M : Model (sig (Fin 4)) (Fin 3), M.learner = params.T → corrOf τ M = params.κ →
        EnvOK τ M → finiteProtocol.env M) ∧
      ∀ M : Model (sig (Fin 4)) (Fin 3), finiteProtocol.env M → EnvOK τ M) ∧
    (∃ M ∈ finiteProtocol.executions, finiteProtocol.env M ∧ finiteProtocol.fair M ∧
      (∀ p h, IsLive τ M p h ↔ p ∈ params.Q) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] τ.deliver (params.g 0) (params.g 0)) ∧
        UsesOnly params.Q d ∧ HonestCone d ∧ AfterProposal τ d ∧ worldDepth d = 4) ∧
    (∀ Proto : Protocol (sig (Fin 4)) (Fin 3) τ, Proto.Correct →
      (∀ M : Model (sig (Fin 4)) (Fin 3), M.learner = params.T → corrOf τ M = params.κ →
        EnvOK τ M → Coherent τ M → DepthLE τ M 1 → Proto.env M) →
      (∀ M : Model (sig (Fin 4)) (Fin 3), Proto.env M → EnvOK τ M) →
      ∀ M ∈ Proto.executionsOn params.T params.κ, ∀ d ∈ M.history.val, ∀ v : Fin 4,
        (⟪d⟫ ⊨[M] τ.deliver (params.g 0) v) → UsesOnly params.Q d → HonestCone d →
          AfterProposal τ d → 4 ≤ worldDepth d) := by
  refine ⟨⟨finiteProtocol_correct, finiteProtocol_hidingCompletion, ?_, ?_⟩, ?_, ?_⟩
  · exact fun M hT hκ hE => protocol_covers params rfl params_all _ _ _ M hT hκ hE
  · exact fun M he => envOK_of_envC params he.2.1 he.2.2 he.1
  · exact exact_witness params rfl params_all _ _ _
  · intro Proto hProto henv henv' M hM d hd v hdel hQ hhon hafter
    exact fuse_depth_lower_bound_proposal Proto hProto params (Nat.le_refl 2) henv henv'
      M hM d hd v hdel hQ hhon hafter

end ModalDistribution.LowerBound.BR.Fuse
