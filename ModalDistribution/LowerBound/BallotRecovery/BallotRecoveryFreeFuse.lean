import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryFreeProtocol
import ModalDistribution.LowerBound.FiniteHistories.LayeredHistory

/-!
# Free exposures on the fuse topology with two fuses

Two instances of the protocol of `BallotRecoveryFreeProtocol.lean`.

**The fuse topology with two fuses, over any participants** (`protocol`). In
`BallotRecoveryFuse.lean` the BR rules needed every participant to be the hub or
a fuse, because they allow one exposure in all. Here nothing is asked of the
other participants: they are in no quorum, and may equivocate freely, as an
equivocating proposer would.

* `protocol_covers`: the environment assumptions follow from `EnvOK` alone.
* `depth_bound`, `exact_witness`: the lower bound applies, and depth `4` is
  attained.
* `finite_optimal`: the three facts over four participants, one of them outside
  every quorum, and four values.

**A free member inside a quorum** (`protocolX`). The quorum of `L` gets a further
member `x`. Exposing `x` changes no row and breaks no intersection: it is the
situation of Section 11.10 of `docs/depth-gap.md`.

* `envF_X`: the assumptions hold in every history in which the hub and one fuse
  are sequential, whatever `x` does.
* `protocolX_correct`, `protocolX_hidingCompletion`.
* `two_exposed`: a history in which `x` and a fuse are both exposed, which
  satisfies the rules and `EnvF` and does not satisfy the assumptions `BR.EnvC`
  of the BR rules.
-/

namespace ModalDistribution.LowerBound.BRF.Fuse

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open ModalDistribution.LowerBound.BR
  (Symbols Has Delivered seq_mono rowCorr mkModel mkModel_corrOf mkModel_isLive EchoRule)
open scoped Formula PreHistory

set_option autoImplicit false

/-- Seven event symbols. -/
inductive ESym where
  | propose | echo | direct | promise | prelim | decisive | deliver
  deriving DecidableEq

/-- Two predicate symbols. -/
inductive PSym where
  | live | corr
  deriving DecidableEq

/-- The signature over a type of values. -/
abbrev sig (V : Type) : Signature := ⟨ESym, PSym, V⟩

def syms {V : Type} : Symbols (sig V) := ⟨.propose, .echo, .direct, .promise, .decisive, .deliver⟩

/-- The symbol of the preliminary vote. -/
def rho {V : Type} : (sig V).EventSymb := ESym.prelim

theorem distinct {V : Type} : Distinct (syms (V := V)) rho :=
  ⟨⟨by simp [syms], by simp [syms], by simp [syms], by simp [syms], by simp [syms],
    by simp [syms]⟩, by simp [syms, rho], by simp [syms, rho], by simp [syms, rho]⟩

/-- The vocabulary of the framework. -/
abbrev τ {V : Type} : ProtocolSignature (sig V) := syms.toBase PSym.live PSym.corr

variable {V P : Type} [Nonempty P] (π : Params (sig V) P)

/-! ## The environment -/

omit [Nonempty P] in
/-- The correlation relation of the fuse topology has one common row. -/
theorem rowCorr_fuse : rowCorr π.fuseOk = π.κ := rfl

omit [Nonempty P] in
/-- With two fuses, a history in which the hub and a fuse are sequential meets
the assumptions, for any quorums that contain the hub for every learner but `L`,
and each fuse for `L` and for its own learner. Nothing is asked of anybody else. -/
theorem envF_of (hD : π.D = 2) {Q : V → Set P}
    (hq0 : ∀ l, l ≠ π.g 0 → π.f 0 ∈ Q l)
    (hq1 : ∀ i, π.isFuse i → π.f i ∈ Q (π.g 0) ∧ π.f i ∈ Q (π.g i))
    {H : History P (sig V).EventType} (h : π.EnvOKAt H.val) : EnvF Q π.fuseOk H where
  self := by
    intro a
    obtain ⟨h0, k, hk, hks⟩ := h
    by_cases ha : a = π.g 0
    · exact ⟨π.f k, ha ▸ (hq1 k hk).1, hks⟩
    · exact ⟨π.f 0, hq0 a ha, h0⟩
  meetS := by
    intro W a b hW ha hb
    obtain ⟨h0, k, hk, hks⟩ := h
    rcases ha with rfl | ⟨i, hi, rfl, hsi⟩
    · rcases hb with rfl | ⟨j, hj, rfl, hsj⟩
      · exact ⟨π.f k, (hq1 k hk).1, (hq1 k hk).1, hW _ hks⟩
      · exact ⟨π.f j, (hq1 j hj).1, (hq1 j hj).2, hsj⟩
    · rcases hb with rfl | ⟨j, hj, rfl, hsj⟩
      · exact ⟨π.f i, (hq1 i hi).2, (hq1 i hi).1, hsi⟩
      · exact ⟨π.f 0, hq0 _ (π.g_fuse_ne_zero hi), hq0 _ (π.g_fuse_ne_zero hj), hW _ h0⟩
  rowExp := by
    intro W W' l hW hl
    rcases hl with hl | ⟨i, hi, rfl, hs⟩
    · exact Or.inl hl
    · exact Or.inr ⟨i, hi, rfl, hW _ hs⟩
  two := by
    intro W hW
    obtain ⟨_, k, hk, hks⟩ := h
    -- the other fuse
    refine Classical.byCases
      (p := ∀ i, π.isFuse i → isSequential (Event := (sig V).EventType) (π.f i) W)
      (fun hall => Or.inr fun W' l hl => ?_) (fun hnall => Or.inl fun l hl => ?_)
    · rcases hl with hl | ⟨i, hi, rfl, _⟩
      · exact Or.inl hl
      · exact Or.inr ⟨i, hi, rfl, hall i hi⟩
    · rcases hl with hl | ⟨i, hi, rfl, hs⟩
      · exact Or.inl hl
      · refine Or.inr ⟨i, hi, rfl, ?_⟩
        -- a fuse is exposed in `W`; it is not `k`, and `i` is not it, so `i = k`
        have hik : i = k := Classical.byContradiction fun hne => hnall fun j hj => by
          have hj1 := hj.1
          have hj2 := hj.2
          have hi1 := hi.1
          have hi2 := hi.2
          have hk1 := hk.1
          have hk2 := hk.2
          have hjc : j = i ∨ j = k := by omega
          rcases hjc with rfl | rfl
          · exact hs
          · exact hW _ hks
        rw [hik]
        exact hks

omit [Nonempty P] in
theorem base_hub (l : V) (hl : l ≠ π.g 0) : π.f 0 ∈ π.base l := Or.inl ⟨hl, rfl⟩

omit [Nonempty P] in
theorem base_fuse (i : Nat) (hi : π.isFuse i) :
    π.f i ∈ π.base (π.g 0) ∧ π.f i ∈ π.base (π.g i) :=
  ⟨Or.inr ⟨i, hi, rfl, Or.inl rfl⟩, Or.inr ⟨i, hi, rfl, Or.inr rfl⟩⟩

/-- The standard assumption `EnvOK` gives the assumptions of the rules. -/
theorem envF_of_envOK (hD : π.D = 2) {M : Model (sig V) P} (hT : M.learner = π.T)
    (hκ : corrOf τ M = π.κ) (hEnv : EnvOK τ M) : EnvF π.base π.fuseOk M.history :=
  envF_of π hD (base_hub π) (base_fuse π)
    (π.envOKAt_of_envOK hT hκ hEnv (PreHistory.happensBeforeEq_refl _))

/-- Conversely, the assumptions of the rules give `EnvOK`. -/
theorem envOK_of_envF {M : Model (sig V) P} (hT : M.learner = π.T) (hκ : corrOf τ M = π.κ)
    (hC : EnvF π.base π.fuseOk M.history) : EnvOK τ M := by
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

/-! ## The protocol on the fuse topology -/

/-- The rules on the fuse topology. -/
def protocol (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V) :
    Protocol (sig V) P τ :=
  brfProtocol syms rho π.base π.fuseOk PSym.live PSym.corr distinct π.T participants hall ls

theorem protocol_correct (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V)
    (hls : ∀ l, l ∈ ls) : (protocol π participants hall ls).Correct :=
  brfProtocol_correct (σ := syms) (ρ := rho) (Q := π.base) (row := π.fuseOk) PSym.live PSym.corr
    distinct π.T participants hall ls hls (fun _ _ hO m hm => hO m hm)

theorem protocol_hidingCompletion (participants : List P) (hall : ∀ p, p ∈ participants)
    (ls : List V) : (protocol π participants hall ls).HidingCompletion :=
  brfProtocol_hidingCompletion (σ := syms) (ρ := rho) (Q := π.base) (row := π.fuseOk) PSym.live
    PSym.corr distinct π.T participants hall ls

/-- The protocol covers every environment the standard assumptions allow on the
topology with two fuses, over any participants. -/
theorem protocol_covers (hD : π.D = 2) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List V)
    (M : Model (sig V) P) (hT : M.learner = π.T) (hκ : corrOf τ M = π.κ) (hEnv : EnvOK τ M) :
    (protocol π participants hall ls).env M :=
  ⟨envF_of_envOK π hD hT hκ hEnv, hT, hκ⟩

/-- **The lower bound applies.** A delivery for `L` by its quorum, with an honest
cone and after a proposal, has depth at least `4`. -/
theorem depth_bound (hD : π.D = 2) (participants : List P) (hall : ∀ p, p ∈ participants)
    (ls : List V) (hls : ∀ l, l ∈ ls) :
    ∀ M ∈ (protocol π participants hall ls).executionsOn π.T π.κ, ∀ d ∈ M.history.val,
      ∀ v : V, (⟪d⟫ ⊨[M] τ.deliver (π.g 0) v) → UsesOnly π.Q d → HonestCone d →
        AfterProposal τ d → 4 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hhon hafter
  have h := fuse_depth_lower_bound_proposal (protocol π participants hall ls)
    (protocol_correct π participants hall ls hls) π (by omega)
    (fun N hT hκ hE _ _ => protocol_covers π hD participants hall ls N hT hκ hE)
    (fun N he => envOK_of_envF π he.2.1 he.2.2 he.1) M hM d hd v hdel hQ hhon hafter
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

attribute [local simp] syms rho prelim BR.Symbols.propose BR.Symbols.echo BR.Symbols.direct
  BR.Symbols.promise BR.Symbols.decisive BR.Symbols.deliver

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
theorem prelim_inv {k : Nat} {l x : V} (h : label π k = MaybeEvent.some (prelim rho l x)) :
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
theorem rules (hD : π.D = 2) : Rules syms rho π.base π.fuseOk (history π) where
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
  prelim? := by
    intro t l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π ht
    exact (prelim_inv π hev).elim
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
theorem exact_witness (hD : π.D = 2) (participants : List P) (hall : ∀ p, p ∈ participants)
    (ls : List V) :
    ∃ M ∈ (protocol π participants hall ls).executions,
      (protocol π participants hall ls).env M ∧ (protocol π participants hall ls).fair M ∧
      (∀ p h, IsLive τ M p h ↔ p ∈ π.Q) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] τ.deliver (π.g 0) (π.g 0)) ∧
        UsesOnly π.Q d ∧ HonestCone d ∧ AfterProposal τ d ∧ worldDepth d = 4 := by
  have hM₀ : model π ∈ (protocol π participants hall ls).executions :=
    ⟨rules π hD, echoRule π⟩
  have henv₀ : (protocol π participants hall ls).env (model π) :=
    ⟨envF_of π hD (base_hub π) (base_fuse π) (envOKAt π), rfl, mkModel_corrOf _ _ _ _ _⟩
  obtain ⟨M, hM, hfair, henv, _, _, hlive, hsub, _⟩ :=
    (protocol π participants hall ls).fair_completion (model π) hM₀ henv₀ π.Q
      (fun p _ => seq π 4 p)
  exact ⟨M, hM, henv, hfair, hlive, delivery π, hsub _ (delivery_mem π),
    ofEvent_iff.mpr ⟨rfl, hsub _ (delivery_mem π)⟩, uses_only π hD, honest_cone π,
    after_proposal π hD, depth_delivery π⟩

end Witness

/-! ## A free member inside the quorum of `L` -/

section FreeMember

variable (x : P)

/-- The quorums of the fuse topology, with `x` added to the quorum of `L`. -/
def baseX (l : V) : Set P := fun p => p ∈ π.base l ∨ (l = π.g 0 ∧ p = x)

/-- The topology: the quorums of `l` are the supersets of `baseX l`. -/
def TX (l : V) : Semifilter P where
  quorums := fun O => ∀ p ∈ baseX π x l, p ∈ O
  nonempty := ⟨Set.univ, fun _ _ => trivial⟩
  upwardClosed := fun {_ _} hO hsub p hp => hsub (hO p hp)
  pairwiseInter := fun {O O'} hO hO' => by
    obtain ⟨q, hq⟩ := π.base_nonempty l
    exact ⟨q, hO q (Or.inl hq), hO' q (Or.inl hq)⟩

omit [Nonempty P] in
/-- With two fuses, the assumptions hold in every history in which the hub and
one fuse are sequential, whatever `x` does. -/
theorem envF_X (hD : π.D = 2) {H : History P (sig V).EventType} (h : π.EnvOKAt H.val) :
    EnvF (baseX π x) π.fuseOk H :=
  envF_of π hD (fun l hl => Or.inl (base_hub π l hl))
    (fun i hi => ⟨Or.inl (base_fuse π i hi).1, Or.inl (base_fuse π i hi).2⟩) h

/-- The rules on the topology with the free member. -/
def protocolX (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V) :
    Protocol (sig V) P τ :=
  brfProtocol syms rho (baseX π x) π.fuseOk PSym.live PSym.corr distinct (TX π x)
    participants hall ls

theorem protocolX_correct (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V)
    (hls : ∀ l, l ∈ ls) : (protocolX π x participants hall ls).Correct :=
  brfProtocol_correct (σ := syms) (ρ := rho) (Q := baseX π x) (row := π.fuseOk) PSym.live
    PSym.corr distinct (TX π x) participants hall ls hls (fun _ _ hO m hm => hO m hm)

theorem protocolX_hidingCompletion (participants : List P) (hall : ∀ p, p ∈ participants)
    (ls : List V) : (protocolX π x participants hall ls).HidingCompletion :=
  brfProtocol_hidingCompletion (σ := syms) (ρ := rho) (Q := baseX π x) (row := π.fuseOk)
    PSym.live PSym.corr distinct (TX π x) participants hall ls

/-- `x` and the first fuse each propose two values, on two branches. -/
def twoHist (a b : V) : History P (sig V).EventType :=
  unionHist
    (unionHist (singleHist x (.some (syms.propose a))) (singleHist x (.some (syms.propose b))))
    (unionHist (singleHist (π.f 1) (.some (syms.propose a)))
      (singleHist (π.f 1) (.some (syms.propose b))))

omit [Nonempty P] in
theorem mem_twoHist {a b : V} {t : World P (sig V).EventType} :
    t ∈ (twoHist π x a b).val ↔
      (t = (x, .some (syms.propose a), .mk []) ∨ t = (x, .some (syms.propose b), .mk [])) ∨
      (t = (π.f 1, .some (syms.propose a), .mk []) ∨
        t = (π.f 1, .some (syms.propose b), .mk [])) := by
  unfold twoHist
  rw [mem_unionHist, mem_unionHist, mem_unionHist, mem_singleHist, mem_singleHist,
    mem_singleHist, mem_singleHist]

omit [Nonempty P] in
/-- A participant with two proposals of different values, each with empty past,
is exposed. -/
theorem not_seq_of_two {H : PreHistory P (sig V).EventType} {p : P} {a b : V} (hab : a ≠ b)
    (h₁ : ((p, .some (syms.propose a), .mk []) : World P (sig V).EventType) ∈ H)
    (h₂ : ((p, .some (syms.propose b), .mk []) : World P (sig V).EventType) ∈ H) :
    ¬ isSequential (Event := (sig V).EventType) p H := by
  intro hs
  rcases hs _ _ h₁ h₂ rfl rfl with h | h | h
  · exact absurd h (fun h' => (nomatch h'))
  · exact absurd h (fun h' => (nomatch h'))
  · have h2 := congrArg Signature.Event.args (MaybeEvent.some.inj (congrArg World.event h))
    exact hab (by simpa [syms, BR.Symbols.propose] using h2)

omit [Nonempty P] in
/-- **A free exposure inside a quorum.** With `x` different from the hub and the
fuses, there is a history in which `x`, a member of the quorum of `L`, and a
fuse are both exposed, which satisfies the rules and the assumptions `EnvF`. It
does not satisfy the assumptions `BR.EnvC` of the BR rules, which allow one
exposure. -/
theorem two_exposed (hD : π.D = 2) (hx0 : x ≠ π.f 0) (hx1 : x ≠ π.f 1) (hx2 : x ≠ π.f 2) :
    ∃ H : History P (sig V).EventType,
      Rules syms rho (baseX π x) π.fuseOk H ∧ EnvF (baseX π x) π.fuseOk H ∧
      x ∈ baseX π x (π.g 0) ∧
      ¬ isSequential (Event := (sig V).EventType) x H.val ∧
      ¬ isSequential (Event := (sig V).EventType) (π.f 1) H.val ∧
      ¬ BR.EnvC (baseX π x) π.fuseOk H := by
  have hab : π.g 0 ≠ π.g 1 := π.g_ne (by omega) (by omega) (by omega)
  have hxns := not_seq_of_two (p := x) hab
    ((mem_twoHist π x).mpr (Or.inl (Or.inl rfl))) ((mem_twoHist π x).mpr (Or.inl (Or.inr rfl)))
  have hfns := not_seq_of_two (p := π.f 1) hab
    ((mem_twoHist π x).mpr (Or.inr (Or.inl rfl))) ((mem_twoHist π x).mpr (Or.inr (Or.inr rfl)))
  -- nobody else acts
  have hother : ∀ q : P, q ≠ x → q ≠ π.f 1 →
      isSequential (Event := (sig V).EventType) q (twoHist π x (π.g 0) (π.g 1)).val := by
    intro q hqx hqf t u ht _ htp _
    exfalso
    rcases (mem_twoHist π x).mp ht with (rfl | rfl) | (rfl | rfl)
    · exact hqx htp.symm
    · exact hqx htp.symm
    · exact hqf htp.symm
    · exact hqf htp.symm
  have hf0 := hother (π.f 0) (fun h => hx0 h.symm) (π.f_ne (by omega) (by omega) (by omega))
  have hf2 := hother (π.f 2) (fun h => hx2 h.symm) (π.f_ne (by omega) (by omega) (by omega))
  refine ⟨twoHist π x (π.g 0) (π.g 1), ?_, envF_X π x hD ⟨hf0, 2, ⟨by omega, by omega⟩, hf2⟩,
    Or.inr ⟨rfl, rfl⟩, hxns, hfns, fun hC => hx1 (hC.one x (π.f 1) hxns hfns)⟩
  -- every tuple is a proposal, and the rules ask nothing of a proposal
  apply rules_of_ok
  intro t ht
  rcases (mem_twoHist π x).mp ht with (rfl | rfl) | (rfl | rfl)
  · exact ok_propose distinct rfl
  · exact ok_propose distinct rfl
  · exact ok_propose distinct rfl
  · exact ok_propose distinct rfl

end FreeMember

/-! ## Four participants, one outside every quorum; four values -/

/-- The fuse topology with two fuses over four participants and four values.
The fourth participant is in no quorum. -/
def params : Params (sig (Fin 4)) (Fin 4) where
  f := fun i => ⟨i % 4, Nat.mod_lt _ (by omega)⟩
  g := fun i => ⟨i % 4, Nat.mod_lt _ (by omega)⟩
  D := 2
  f_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < 4 := by omega
    have hj' : j < 4 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  g_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < 4 := by omega
    have hj' : j < 4 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  D_pos := by omega

/-- The rules as a protocol on that topology, every value a learner. -/
def finiteProtocol : Protocol (sig (Fin 4)) (Fin 4) τ :=
  protocol params (List.finRange 4) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩) (List.finRange 4)

theorem finiteProtocol_correct : finiteProtocol.Correct :=
  protocol_correct params _ _ _ (fun l => List.mem_ofFn.mpr ⟨l, rfl⟩)

theorem finiteProtocol_hidingCompletion : finiteProtocol.HidingCompletion :=
  protocol_hidingCompletion params _ _ _

/-- **Optimal on the topology with two fuses and a participant outside every
quorum.**

1. The protocol is correct, has the scheduling property, covers every
   environment the standard assumptions allow, and assumes no more than they do
   about quorums of correlated learners. In particular the fourth participant
   may be exposed together with a fuse.
2. It has a fair execution, with exactly the quorum of `L` live, in which a
   delivery for `L` by its quorum, with an honest cone and after a proposal, has
   depth `4`.
3. In no execution of a correct protocol that covers these environments does
   such a delivery have depth less than `4`. -/
theorem finite_optimal :
    (finiteProtocol.Correct ∧ finiteProtocol.HidingCompletion ∧
      (∀ M : Model (sig (Fin 4)) (Fin 4), M.learner = params.T → corrOf τ M = params.κ →
        EnvOK τ M → finiteProtocol.env M) ∧
      ∀ M : Model (sig (Fin 4)) (Fin 4), finiteProtocol.env M → EnvOK τ M) ∧
    (∃ M ∈ finiteProtocol.executions, finiteProtocol.env M ∧ finiteProtocol.fair M ∧
      (∀ p h, IsLive τ M p h ↔ p ∈ params.Q) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] τ.deliver (params.g 0) (params.g 0)) ∧
        UsesOnly params.Q d ∧ HonestCone d ∧ AfterProposal τ d ∧ worldDepth d = 4) ∧
    (∀ Proto : Protocol (sig (Fin 4)) (Fin 4) τ, Proto.Correct →
      (∀ M : Model (sig (Fin 4)) (Fin 4), M.learner = params.T → corrOf τ M = params.κ →
        EnvOK τ M → Coherent τ M → DepthLE τ M 1 → Proto.env M) →
      (∀ M : Model (sig (Fin 4)) (Fin 4), Proto.env M → EnvOK τ M) →
      ∀ M ∈ Proto.executionsOn params.T params.κ, ∀ d ∈ M.history.val, ∀ v : Fin 4,
        (⟪d⟫ ⊨[M] τ.deliver (params.g 0) v) → UsesOnly params.Q d → HonestCone d →
          AfterProposal τ d → 4 ≤ worldDepth d) := by
  refine ⟨⟨finiteProtocol_correct, finiteProtocol_hidingCompletion, ?_, ?_⟩, ?_, ?_⟩
  · exact fun M hT hκ hE => protocol_covers params rfl _ _ _ M hT hκ hE
  · exact fun M he => envOK_of_envF params he.2.1 he.2.2 he.1
  · exact exact_witness params rfl _ _ _
  · intro Proto hProto henv henv' M hM d hd v hdel hQ hhon hafter
    exact fuse_depth_lower_bound_proposal Proto hProto params (Nat.le_refl 2) henv henv'
      M hM d hd v hdel hQ hhon hafter

end ModalDistribution.LowerBound.BRF.Fuse
