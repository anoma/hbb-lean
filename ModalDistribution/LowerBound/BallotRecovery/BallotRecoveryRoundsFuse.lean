import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryRoundsProtocol
import ModalDistribution.LowerBound.FiniteHistories.LayeredHistory

/-!
# Ballot recovery on the fuse topology, for every budget: depth `B + 3`, and no less

The fuse topology of `Topology.lean` with `D = b + 2` fuses allows `B = b + 1`
of them to be exposed: the common row changes `B` times. The lower bound of
`Theorem.lean` says that an honest delivery for `L` by its quorum, after a
proposal, has depth at least `D + 2 = B + 3`, for every correct protocol.

This file shows that the rules of `BallotRecoveryRounds.lean`, with `B` direct
rounds and `B + 1` recovery rounds, attain it. They name no hub and no fuse.

* `envK_of`: the assumptions `EnvK` hold in every history in which the hub and
  one fuse are sequential; the rank of a view is the number of fuses it shows
  exposed (`Params.exposed`).
* `protocol`, `protocol_correct`, `protocol_hidingCompletion`.
* `protocol_covers`: the environment assumptions follow from `EnvOK`, over any
  participants.
* `depth_bound`: so the lower bound applies: depth at least `b + 4`.
* `exact_witness`: a fair execution with the quorum of `L` live and an honest
  delivery for `L`, by its quorum, after a proposal, of depth exactly `b + 4`.
* `finiteProtocol` and `finite_optimal`: the same over `b + 4` participants, one
  of them outside every quorum, and `b + 4` values, in one statement.
-/

namespace ModalDistribution.LowerBound.BRK.Fuse

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open ModalDistribution.LowerBound.BR
  (Has Delivered seq_mono rowCorr mkModel mkModel_corrOf mkModel_isLive EchoRule)
open scoped Formula PreHistory

set_option autoImplicit false

/-- The event symbols: four fixed ones, and one for each direct and each recovery
round. -/
inductive ESym where
  | propose | echo | promise | deliver
  | dir (i : Nat)
  | rcv (j : Nat)
  deriving DecidableEq

/-- Two predicate symbols. -/
inductive PSym where
  | live | corr
  deriving DecidableEq

/-- The signature over a type of values. -/
abbrev sig (V : Type) : Signature := ⟨ESym, PSym, V⟩

def syms {V : Type} : Syms (sig V) := ⟨.propose, .echo, .promise, .deliver, .dir, .rcv⟩

theorem distinct {V : Type} : Distinct (syms (V := V)) where
  propose_echo := by simp [syms]
  propose_promise := by simp [syms]
  echo_promise := by simp [syms]
  dir_inj := fun _ _ h => ESym.dir.inj h
  rec_inj := fun _ _ h => ESym.rcv.inj h
  dir_rec := fun i j => by simp [syms]
  dir_deliver := fun i => by simp [syms]
  rec_deliver := fun j => by simp [syms]

/-- The vocabulary of the framework, for `b + 1` direct rounds. -/
abbrev ψ {V : Type} (b : Nat) : ProtocolSignature (sig V) :=
  (syms.base b).toBase PSym.live PSym.corr

variable {V P : Type} [Nonempty P] (π : Params (sig V) P)

/-! ## The environment -/

omit [Nonempty P] in
/-- The correlation relation of the fuse topology has one common row. -/
theorem rowCorr_fuse : rowCorr π.fuseOk = π.κ := rfl

omit [Nonempty P] in
theorem seq_empty (p : P) :
    isSequential (Event := (sig V).EventType) p (PreHistory.mk []) :=
  fun _ _ ht => absurd ht (fun h' => (nomatch h'))

omit [Nonempty P] in
/-- A view that exposes more shows at least as many fuses exposed. -/
theorem exposed_mono {W W' : PreHistory P (sig V).EventType}
    (h : ∀ p, isSequential (Event := (sig V).EventType) p W' →
      isSequential (Event := (sig V).EventType) p W) : π.exposed W ≤ π.exposed W' := by
  classical
  unfold Params.exposed
  apply List.countP_mono_left
  intro i _ hp
  simp only [decide_eq_true_eq] at hp ⊢
  exact fun hs => hp (h _ hs)

omit [Nonempty P] in
/-- A view that exposes more, and a fuse besides, shows more fuses exposed. -/
theorem exposed_lt' {W W' : PreHistory P (sig V).EventType}
    (h : ∀ p, isSequential (Event := (sig V).EventType) p W' →
      isSequential (Event := (sig V).EventType) p W)
    (hdiff : ∃ i, π.isFuse i ∧ isSequential (Event := (sig V).EventType) (π.f i) W ∧
      ¬ isSequential (Event := (sig V).EventType) (π.f i) W') :
    π.exposed W < π.exposed W' := by
  classical
  unfold Params.exposed
  apply Params.countP_lt_of
  · intro i _ hp
    simp only [decide_eq_true_eq] at hp ⊢
    exact fun hs => hp (h _ hs)
  · obtain ⟨i, hi, hu, hw⟩ := hdiff
    refine ⟨i - 1, List.mem_range.mpr (by have := hi.1; have := hi.2; omega), ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      rw [show i - 1 + 1 = i by have := hi.1; omega]
      exact hw
    · simp only [decide_eq_false_iff_not, Classical.not_not]
      rw [show i - 1 + 1 = i by have := hi.1; omega]
      exact hu

omit [Nonempty P] in
/-- With `b + 2` fuses, a history in which the hub and a fuse are sequential meets
the assumptions, for any quorums that contain the hub for every learner but `L`,
and each fuse for `L` and for its own learner. The rank of a view is the number
of fuses it shows exposed. -/
theorem envK_of {b : Nat} (hD : π.D = b + 2) {Q : V → Set P}
    (hq0 : ∀ l, l ≠ π.g 0 → π.f 0 ∈ Q l)
    (hq1 : ∀ i, π.isFuse i → π.f i ∈ Q (π.g 0) ∧ π.f i ∈ Q (π.g i))
    {H : History P (sig V).EventType} (h : π.EnvOKAt H.val) :
    EnvK b Q π.fuseOk π.exposed H where
  self := by
    intro a
    obtain ⟨h0, k, hk, hks⟩ := h
    by_cases ha : a = π.g 0
    · exact ⟨π.f k, ha ▸ (hq1 k hk).1, hks⟩
    · exact ⟨π.f 0, hq0 a ha, h0⟩
  meetS := by
    intro W a c hW ha hc
    obtain ⟨h0, k, hk, hks⟩ := h
    rcases ha with rfl | ⟨i, hi, rfl, hsi⟩
    · rcases hc with rfl | ⟨j, hj, rfl, hsj⟩
      · exact ⟨π.f k, (hq1 k hk).1, (hq1 k hk).1, hW _ hks⟩
      · exact ⟨π.f j, (hq1 j hj).1, (hq1 j hj).2, hsj⟩
    · rcases hc with rfl | ⟨j, hj, rfl, hsj⟩
      · exact ⟨π.f i, (hq1 i hi).2, (hq1 i hi).1, hsi⟩
      · exact ⟨π.f 0, hq0 _ (π.g_fuse_ne_zero hi), hq0 _ (π.g_fuse_ne_zero hj), hW _ h0⟩
  rowExp := by
    intro W W' l hW hl
    rcases hl with hl | ⟨i, hi, rfl, hs⟩
    · exact Or.inl hl
    · exact Or.inr ⟨i, hi, rfl, hW _ hs⟩
  rkMono := fun hWW => exposed_mono π hWW
  rkRow := by
    intro W W' _ hWW heq l hl
    rcases hl with hl | ⟨i, hi, rfl, hs⟩
    · exact Or.inl hl
    · refine Or.inr ⟨i, hi, rfl, Classical.byContradiction fun hn => ?_⟩
      have := exposed_lt' π hWW ⟨i, hi, hs, hn⟩
      omega
  rkZero := by
    intro W h0 W' l hl
    rcases hl with hl | ⟨i, hi, rfl, _⟩
    · exact Or.inl hl
    · refine Or.inr ⟨i, hi, rfl, Classical.byContradiction fun hn => ?_⟩
      have hlt := exposed_lt' π (W := PreHistory.mk []) (W' := W) (fun p _ => seq_empty p)
        ⟨i, hi, seq_empty _, hn⟩
      omega
  rkBound := by
    obtain ⟨_, k, hk, hks⟩ := h
    have := π.exposed_le_pred ⟨k, hk, hks⟩
    omega

omit [Nonempty P] in
theorem base_hub (l : V) (hl : l ≠ π.g 0) : π.f 0 ∈ π.base l := Or.inl ⟨hl, rfl⟩

omit [Nonempty P] in
theorem base_fuse (i : Nat) (hi : π.isFuse i) :
    π.f i ∈ π.base (π.g 0) ∧ π.f i ∈ π.base (π.g i) :=
  ⟨Or.inr ⟨i, hi, rfl, Or.inl rfl⟩, Or.inr ⟨i, hi, rfl, Or.inr rfl⟩⟩

/-- The standard assumption `EnvOK` gives the assumptions of the rules. -/
theorem envK_of_envOK {b : Nat} (hD : π.D = b + 2) {M : Model (sig V) P}
    (hT : M.learner = π.T) (hκ : corrOf (ψ b) M = π.κ) (hEnv : EnvOK (ψ b) M) :
    EnvK b π.base π.fuseOk π.exposed M.history :=
  envK_of π hD (base_hub π) (base_fuse π)
    (π.envOKAt_of_envOK hT hκ hEnv (PreHistory.happensBeforeEq_refl _))

/-- Conversely, the assumptions of the rules give `EnvOK`. -/
theorem envOK_of_envK {b : Nat} {M : Model (sig V) P} (hT : M.learner = π.T)
    (hκ : corrOf (ψ b) M = π.κ) (hC : EnvK b π.base π.fuseOk π.exposed M.history) :
    EnvOK (ψ b) M := by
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

/-- The rules with `b + 1` direct rounds on the fuse topology. -/
noncomputable def protocol (b : Nat) (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List V) :
    Protocol (sig V) P (ψ b) :=
  brkProtocol syms b π.base π.fuseOk π.exposed PSym.live PSym.corr distinct π.T participants
    hall ls

theorem protocol_correct (b : Nat) (participants : List P) (hall : ∀ p, p ∈ participants)
    (ls : List V) (hls : ∀ l, l ∈ ls) : (protocol π b participants hall ls).Correct :=
  brkProtocol_correct (τ := syms) (b := b) (Q := π.base) (row := π.fuseOk) (rk := π.exposed)
    PSym.live PSym.corr distinct π.T participants hall ls hls (fun _ _ hO m hm => hO m hm)

theorem protocol_hidingCompletion (b : Nat) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List V) :
    (protocol π b participants hall ls).HidingCompletion :=
  brkProtocol_hidingCompletion (τ := syms) (b := b) (Q := π.base) (row := π.fuseOk)
    (rk := π.exposed) PSym.live PSym.corr distinct π.T participants hall ls

/-- The protocol covers every environment the standard assumptions allow on the
topology with `b + 2` fuses, over any participants. -/
theorem protocol_covers {b : Nat} (hD : π.D = b + 2) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List V)
    (M : Model (sig V) P) (hT : M.learner = π.T) (hκ : corrOf (ψ b) M = π.κ)
    (hEnv : EnvOK (ψ b) M) : (protocol π b participants hall ls).env M :=
  ⟨envK_of_envOK π hD hT hκ hEnv, hT, hκ⟩

/-- **The lower bound applies.** A delivery for `L` by its quorum, with an honest
cone and after a proposal, has depth at least `b + 4`. -/
theorem depth_bound {b : Nat} (hD : π.D = b + 2) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List V) (hls : ∀ l, l ∈ ls) :
    ∀ M ∈ (protocol π b participants hall ls).executionsOn π.T π.κ, ∀ d ∈ M.history.val,
      ∀ v : V, (⟪d⟫ ⊨[M] (ψ b).deliver (π.g 0) v) → UsesOnly π.Q d → HonestCone d →
        AfterProposal (ψ b) d → b + 4 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hhon hafter
  have h := fuse_depth_lower_bound_proposal (protocol π b participants hall ls)
    (protocol_correct π b participants hall ls hls) π (by omega)
    (fun N hT hκ hE _ _ => protocol_covers π hD participants hall ls N hT hκ hE)
    (fun N he => envOK_of_envK π he.2.1 he.2.2 he.1) M hM d hd v hdel hQ hhon hafter
  omega

/-! ## A delivery of depth `b + 4` -/

section Witness

variable (b : Nat)

/-- The fuses, as a list. -/
def fuses : List P := (List.range π.D).map (fun i => π.f (i + 1))

omit [Nonempty P] in
theorem mem_fuses {p : P} : p ∈ fuses π ↔ p ∈ π.Q := by
  unfold fuses
  rw [π.mem_Q, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, ⟨by omega, by have := List.mem_range.mp hi; omega⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i - 1, List.mem_range.mpr (by have := hi.1; have := hi.2; omega),
      by rw [show i - 1 + 1 = i by have := hi.1; omega]⟩

/-- The first fuse proposes; then all fuses act in every layer. -/
def actors (k : Nat) : List P := if k = 0 then [π.f 1] else fuses π

/-- Proposal, echoes, the direct votes of rounds `0` to `b`, deliveries. -/
def label : Nat → MaybeEvent (sig V).EventType
  | 0 => .some ((syms.base b).propose (π.g 0))
  | 1 => .some ((syms.base b).echo (π.g 0))
  | i + 2 =>
    if i ≤ b then .some (syms.dir i (π.g 0) (π.g 0))
    else if i = b + 1 then .some ((syms.base b).deliver (π.g 0) (π.g 0)) else .none

abbrev time (n : Nat) : PreHistory P (sig V).EventType := Layers.time (actors π) (label π b) n

abbrev ev (k : Nat) (p : P) : World P (sig V).EventType :=
  Layers.event (actors π) (label π b) k p

/-- `b + 4` layers. -/
def history : History P (sig V).EventType := ⟨time π b (b + 4), Layers.hered _ _ (b + 4)⟩

/-- The model: nobody is marked live. -/
def model : Model (sig V) P := mkModel (ψ b) π.T π.fuseOk (history π b) (fun _ => False)

omit [Nonempty P] in
theorem label_dir {i : Nat} (hi : i ≤ b) :
    label π b (i + 2) = MaybeEvent.some (syms.dir i (π.g 0) (π.g 0)) := by
  simp [label, hi]

omit [Nonempty P] in
theorem label_deliver :
    label π b (b + 3) = MaybeEvent.some ((syms.base b).deliver (π.g 0) (π.g 0)) := by
  have hnb : ¬ (b + 1 ≤ b) := by omega
  show label π b (b + 1 + 2) = _
  simp [label, hnb]

omit [Nonempty P] in
theorem label_cases {k : Nat} {E : (sig V).EventType} (h : label π b k = MaybeEvent.some E) :
    (k = 0 ∧ E = (syms.base b).propose (π.g 0)) ∨ (k = 1 ∧ E = (syms.base b).echo (π.g 0)) ∨
      (∃ i, i ≤ b ∧ k = i + 2 ∧ E = syms.dir i (π.g 0) (π.g 0)) ∨
      (k = b + 3 ∧ E = (syms.base b).deliver (π.g 0) (π.g 0)) := by
  match k, h with
  | 0, h => exact Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩)
  | i + 2, h =>
    by_cases hi : i ≤ b
    · rw [label_dir π b hi] at h
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, (MaybeEvent.some.inj h).symm⟩))
    · by_cases hi' : i = b + 1
      · subst hi'
        rw [show b + 1 + 2 = b + 3 from rfl, label_deliver π b] at h
        exact Or.inr (Or.inr (Or.inr ⟨rfl, (MaybeEvent.some.inj h).symm⟩))
      · simp [label, hi, hi'] at h

attribute [local simp] syms Syms.base Syms.dir Syms.rcv BR.Symbols.propose BR.Symbols.echo
  BR.Symbols.promise BR.Symbols.deliver

omit [Nonempty P] in
theorem echo_inv {k : Nat} {x : V}
    (h : label π b k = MaybeEvent.some ((syms.base b).echo x)) : k = 1 ∧ x = π.g 0 := by
  rcases label_cases π b h with ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨i, _, _, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

omit [Nonempty P] in
theorem dir_inv {k i' : Nat} {l x : V}
    (h : label π b k = MaybeEvent.some (syms.dir i' l x)) :
    k = i' + 2 ∧ i' ≤ b ∧ l = π.g 0 ∧ x = π.g 0 := by
  rcases label_cases π b h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨i, hi, hk, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  obtain ⟨hii, hl, hx⟩ := h'
  have hii' : i' = i := hii
  subst hii'
  exact ⟨hk, hi, hl, hx⟩

omit [Nonempty P] in
theorem deliver_inv {k : Nat} {l x : V}
    (h : label π b k = MaybeEvent.some ((syms.base b).deliver l x)) :
    k = b + 3 ∧ l = π.g 0 ∧ x = π.g 0 := by
  rcases label_cases π b h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨i, _, _, h'⟩ | ⟨hk, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

omit [Nonempty P] in
theorem promise_inv {k : Nat} {x : V}
    (h : label π b k = MaybeEvent.some ((syms.base b).promise x)) : False := by
  rcases label_cases π b h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨i, _, _, h'⟩ | ⟨_, h'⟩ <;> simp at h'

omit [Nonempty P] in
theorem rcv_inv {k j : Nat} {l x : V}
    (h : label π b k = MaybeEvent.some (syms.rcv j l x)) : False := by
  rcases label_cases π b h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨i, _, _, h'⟩ | ⟨_, h'⟩ <;> simp at h'

omit [Nonempty P] in
theorem mem_inv {n : Nat} {t : World P (sig V).EventType} (ht : t ∈ time π b n) :
    ∃ k, k < n ∧ ∃ p, p ∈ actors π k ∧ t = ev π b k p :=
  (Layers.mem_time (actors π) (label π b) t n).mp ht

omit [Nonempty P] in
theorem ev_mem {k n : Nat} {p : P} (hk : k < n) (hp : p ∈ actors π k) :
    ev π b k p ∈ time π b n :=
  Layers.event_mem (actors π) (label π b) hk hp

omit [Nonempty P] in
theorem seq (n : Nat) (p : P) : isSequential (Event := (sig V).EventType) p (time π b n) :=
  Layers.sequential (actors π) (label π b) n p

omit [Nonempty P] in
theorem mem_actors_pos {k : Nat} (hk : 0 < k) {p : P} : p ∈ actors π k ↔ p ∈ π.Q := by
  unfold actors
  rw [ite_eq_right (by omega)]
  exact mem_fuses π

omit [Nonempty P] in
theorem first_fuse : π.f 1 ∈ π.Q := π.mem_Q.mpr ⟨1, ⟨Nat.le_refl 1, π.D_pos⟩, rfl⟩

omit [Nonempty P] in
theorem first_actor (k : Nat) : π.f 1 ∈ actors π k := by
  by_cases hk : k = 0
  · subst hk
    simp [actors]
  · exact (mem_actors_pos π (by omega)).mpr (first_fuse π)

omit [Nonempty P] in
theorem actor_in_Q {k : Nat} {p : P} (hp : p ∈ actors π k) : p ∈ π.Q := by
  by_cases hk : k = 0
  · subst hk
    have : p = π.f 1 := by simpa [actors] using hp
    rw [this]
    exact first_fuse π
  · exact (mem_actors_pos π (by omega)).mp hp

omit [Nonempty P] in
/-- The layers satisfy the rules. -/
theorem rules : Rules syms b π.base π.fuseOk (history π b) where
  echoNE := by
    intro t u x y ht hev hu _ huev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
    obtain ⟨rfl, _⟩ := echo_inv π b hev
    obtain ⟨j, hj, q, _, rfl⟩ := mem_inv π b (n := 1) hu
    have := (echo_inv π b huev).1
    omega
  dirNP := by
    intro t i l x ht hev
    obtain ⟨k, _, p, hp, rfl⟩ := mem_inv π b ht
    obtain ⟨_, _, rfl, rfl⟩ := dir_inv π b hev
    refine ⟨actor_in_Q π hp, ?_⟩
    rintro ⟨y, _, t', ht', _, hev'⟩
    obtain ⟨j, _, q, _, rfl⟩ := mem_inv π b ht'
    exact promise_inv π b hev'
  dir0? := by
    intro t l x ht hev m hm
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
    obtain ⟨rfl, _, rfl, rfl⟩ := dir_inv π b hev
    exact ⟨ev π b 1 m, ev_mem π b (by omega) ((mem_actors_pos π (by omega)).mpr hm), rfl, rfl⟩
  dirS? := by
    intro t i l x ht hev m hm
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
    obtain ⟨rfl, hi, rfl, rfl⟩ := dir_inv π b hev
    exact ⟨ev π b (i + 2) m, ev_mem π b (by omega) ((mem_actors_pos π (by omega)).mpr hm), rfl,
      label_dir π b (by omega)⟩
  promise? := by
    intro t x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
    exact (promise_inv π b hev).elim
  rcvAll := by
    intro t j l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
    exact (rcv_inv π b hev).elim
  rcvS? := by
    intro t j l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
    exact (rcv_inv π b hev).elim
  deliver? := by
    intro t l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
    obtain ⟨rfl, rfl, rfl⟩ := deliver_inv π b hev
    exact Or.inl fun m hm => ⟨ev π b (b + 2) m, ev_mem π b (by omega)
      ((mem_actors_pos π (by omega)).mpr hm), rfl, label_dir π b (Nat.le_refl b)⟩

omit [Nonempty P] in
theorem echoRule : EchoRule (syms.base b) (history π b) := by
  intro t x ht hev
  obtain ⟨k, _, p, _, rfl⟩ := mem_inv π b ht
  obtain ⟨rfl, rfl⟩ := echo_inv π b hev
  exact ⟨ev π b 0 (π.f 1), ev_mem π b (by omega) (first_actor π 0), rfl⟩

omit [Nonempty P] in
theorem envOKAt : π.EnvOKAt (history π b).val :=
  ⟨seq π b _ _, 1, ⟨Nat.le_refl 1, π.D_pos⟩, seq π b _ _⟩

/-- The delivery by the second fuse. -/
abbrev delivery : World P (sig V).EventType := ev π b (b + 3) (π.f 2)

omit [Nonempty P] in
theorem second_fuse (hD : π.D = b + 2) : π.f 2 ∈ π.Q :=
  π.mem_Q.mpr ⟨2, ⟨by omega, by omega⟩, rfl⟩

omit [Nonempty P] in
theorem delivery_mem (hD : π.D = b + 2) : delivery π b ∈ (history π b).val :=
  ev_mem π b (by omega) ((mem_actors_pos π (by omega)).mpr (second_fuse π b hD))

omit [Nonempty P] in
theorem cone_subset (hD : π.D = b + 2) : cone (delivery π b) ⊆ time π b (b + 4) := by
  intro t ht
  rcases mem_cone.mp ht with rfl | ht
  · exact delivery_mem π b hD
  · exact Layers.time_subset (actors π) (label π b) (by omega) t ht

omit [Nonempty P] in
theorem honest_cone (hD : π.D = b + 2) : HonestCone (delivery π b) := by
  intro q t u ht hu htp hup
  exact seq π b (b + 4) q t u (cone_subset π b hD t ht) (cone_subset π b hD u hu) htp hup

omit [Nonempty P] in
theorem uses_only (hD : π.D = b + 2) : UsesOnly π.Q (delivery π b) := by
  refine ⟨second_fuse π b hD, ?_⟩
  intro t ht
  obtain ⟨k, _, q, hq, rfl⟩ := mem_inv π b ht
  exact actor_in_Q π hq

omit [Nonempty P] in
/-- The deliverer is not the proposer: everything it does comes after the
proposal. -/
theorem after_proposal (hD : π.D = b + 2) : AfterProposal (ψ b) (delivery π b) := by
  intro t ht htp
  obtain ⟨k, _, q, hq, rfl⟩ := mem_inv π b (cone_subset π b hD t ht)
  have hq2 : q = π.f 2 := htp
  have hne : π.f 2 ≠ π.f 1 := π.f_ne (by omega) (by omega) (by omega)
  have hk : 0 < k := by
    by_cases hk0 : k = 0
    · subst hk0
      have hq1 : q = π.f 1 := by simpa [actors] using hq
      exact (hne (hq2.symm.trans hq1)).elim
    · omega
  exact ⟨ev π b 0 (π.f 1), ev_mem π b hk (first_actor π 0), π.g 0, rfl⟩

omit [Nonempty P] in
theorem depth_delivery : worldDepth (delivery π b) = b + 4 :=
  Layers.height_time (actors π) (label π b) (fun k => ⟨π.f 1, first_actor π k⟩) (b + 3)

/-- **Depth `b + 4` is attained.** A fair execution of the protocol, within its
environment assumptions, with exactly the quorum of `L` live, in which a
delivery for `L` by its quorum, with an honest cone and after a proposal, has
depth exactly `b + 4`. -/
theorem exact_witness (hD : π.D = b + 2) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List V) :
    ∃ M ∈ (protocol π b participants hall ls).executions,
      (protocol π b participants hall ls).env M ∧
      (protocol π b participants hall ls).fair M ∧
      (∀ p h, IsLive (ψ b) M p h ↔ p ∈ π.Q) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (ψ b).deliver (π.g 0) (π.g 0)) ∧
        UsesOnly π.Q d ∧ HonestCone d ∧ AfterProposal (ψ b) d ∧ worldDepth d = b + 4 := by
  have hM₀ : model π b ∈ (protocol π b participants hall ls).executions :=
    ⟨rules π b, echoRule π b⟩
  have henv₀ : (protocol π b participants hall ls).env (model π b) :=
    ⟨envK_of π hD (base_hub π) (base_fuse π) (envOKAt π b), rfl, mkModel_corrOf _ _ _ _ _⟩
  obtain ⟨M, hM, hfair, henv, _, _, hlive, hsub, _⟩ :=
    (protocol π b participants hall ls).fair_completion (model π b) hM₀ henv₀ π.Q
      (fun p _ => seq π b (b + 4) p)
  exact ⟨M, hM, henv, hfair, hlive, delivery π b, hsub _ (delivery_mem π b hD),
    ofEvent_iff.mpr ⟨label_deliver π b, hsub _ (delivery_mem π b hD)⟩, uses_only π b hD,
    honest_cone π b hD, after_proposal π b hD, depth_delivery π b⟩

end Witness

/-! ## `b + 4` participants, one outside every quorum; `b + 4` values -/

/-- The fuse topology with `b + 2` fuses over `b + 4` participants and `b + 4`
values. The last participant is in no quorum. -/
def params (b : Nat) : Params (sig (Fin (b + 4))) (Fin (b + 4)) where
  f := fun i => ⟨i % (b + 4), Nat.mod_lt _ (by omega)⟩
  g := fun i => ⟨i % (b + 4), Nat.mod_lt _ (by omega)⟩
  D := b + 2
  f_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < b + 4 := by omega
    have hj' : j < b + 4 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  g_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < b + 4 := by omega
    have hj' : j < b + 4 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  D_pos := by omega

/-- The rules as a protocol on that topology, every value a learner. -/
noncomputable def finiteProtocol (b : Nat) : Protocol (sig (Fin (b + 4))) (Fin (b + 4)) (ψ b) :=
  protocol (params b) b (List.finRange (b + 4)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (b + 4))

theorem finiteProtocol_correct (b : Nat) : (finiteProtocol b).Correct :=
  protocol_correct (params b) b _ _ _ (fun l => List.mem_ofFn.mpr ⟨l, rfl⟩)

theorem finiteProtocol_hidingCompletion (b : Nat) : (finiteProtocol b).HidingCompletion :=
  protocol_hidingCompletion (params b) b _ _ _

/-- **Optimal on the fuse topology, for every budget.** With `b + 2` fuses,
`B = b + 1` of which may be exposed, and a participant outside every quorum:

1. The protocol with `B` direct rounds is correct, has the scheduling property,
   covers every environment the standard assumptions allow, and assumes no more
   than they do about quorums of correlated learners.
2. It has a fair execution, with exactly the quorum of `L` live, in which a
   delivery for `L` by its quorum, with an honest cone and after a proposal, has
   depth `b + 4 = B + 3`.
3. In no execution of a correct protocol that covers these environments does
   such a delivery have depth less than `b + 4`. -/
theorem finite_optimal (b : Nat) :
    ((finiteProtocol b).Correct ∧ (finiteProtocol b).HidingCompletion ∧
      (∀ M : Model (sig (Fin (b + 4))) (Fin (b + 4)), M.learner = (params b).T →
        corrOf (ψ b) M = (params b).κ → EnvOK (ψ b) M → (finiteProtocol b).env M) ∧
      ∀ M : Model (sig (Fin (b + 4))) (Fin (b + 4)), (finiteProtocol b).env M →
        EnvOK (ψ b) M) ∧
    (∃ M ∈ (finiteProtocol b).executions, (finiteProtocol b).env M ∧
      (finiteProtocol b).fair M ∧
      (∀ p h, IsLive (ψ b) M p h ↔ p ∈ (params b).Q) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (ψ b).deliver ((params b).g 0) ((params b).g 0)) ∧
        UsesOnly (params b).Q d ∧ HonestCone d ∧ AfterProposal (ψ b) d ∧
        worldDepth d = b + 4) ∧
    (∀ Proto : Protocol (sig (Fin (b + 4))) (Fin (b + 4)) (ψ b), Proto.Correct →
      (∀ M : Model (sig (Fin (b + 4))) (Fin (b + 4)), M.learner = (params b).T →
        corrOf (ψ b) M = (params b).κ → EnvOK (ψ b) M → Coherent (ψ b) M →
        DepthLE (ψ b) M (b + 1) → Proto.env M) →
      (∀ M : Model (sig (Fin (b + 4))) (Fin (b + 4)), Proto.env M → EnvOK (ψ b) M) →
      ∀ M ∈ Proto.executionsOn (params b).T (params b).κ, ∀ d ∈ M.history.val,
        ∀ v : Fin (b + 4), (⟪d⟫ ⊨[M] (ψ b).deliver ((params b).g 0) v) →
          UsesOnly (params b).Q d → HonestCone d → AfterProposal (ψ b) d →
          b + 4 ≤ worldDepth d) := by
  refine ⟨⟨finiteProtocol_correct b, finiteProtocol_hidingCompletion b, ?_, ?_⟩, ?_, ?_⟩
  · exact fun M hT hκ hE => protocol_covers (params b) rfl _ _ _ M hT hκ hE
  · exact fun M he => envOK_of_envK (params b) he.2.1 he.2.2 he.1
  · exact exact_witness (params b) b rfl _ _ _
  · intro Proto hProto henv henv' M hM d hd v hdel hQ hhon hafter
    have h := fuse_depth_lower_bound_proposal Proto hProto (params b)
      (show 2 ≤ b + 2 by omega) (fun N hT hκ hE hC hDp => henv N hT hκ hE hC hDp) henv'
      M hM d hd v hdel hQ hhon hafter
    have h' : b + 2 + 2 ≤ worldDepth d := h
    omega

end ModalDistribution.LowerBound.BRK.Fuse
