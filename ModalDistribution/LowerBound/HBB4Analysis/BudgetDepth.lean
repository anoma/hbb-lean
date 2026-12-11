import ModalDistribution.LowerBound.FuseLowerBound.Depth
import ModalDistribution.LowerBound.HBB4Analysis.HBB4Protocol

/-!
# Exact causal-chain bounds for budgeted HBB4

The event prerequisites alone imply the depth bounds: an echo has depth at
least `2`, a rank-`n` vote has depth at least `n + 3`, and a slow delivery for
learner `l` has depth at least `depthBound l + 4`. No fairness, environment,
honesty or correlation-coherence hypothesis is needed for these inequalities.

The `AfterProposal` condition has a separate cardinality consequence: a
quorum-local cone satisfying it must involve a participant other than the
deliverer. Consequently the proposed fuse-topology witness in §11.5 of
`docs/depth-gap.md` cannot include budget `B = 0`, where `D = B + 1 = 1`
makes the distinguished quorum a singleton.
-/

namespace ModalDistribution.LowerBound.BudgetDepth

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ProtocolSignature S}

/-- An echo observes a proposal, so its causal depth is at least two. -/
theorem echo_depth (h : BackwardRules M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {v : S.Value}
    (he : ⟪w⟫ ⊨[M] σ.echo v) : 2 ≤ worldDepth w := by
  obtain ⟨u, hu, _⟩ := observedAt_iff.mpr (h.echo? hw he)
  have := worldDepth_lt_of_accessible hu
  have := worldDepth_pos u
  omega

/-- A rank-`n` vote has causal depth at least `n + 3`. The strong induction
also covers round-zero transfers from votes of arbitrary rank. -/
theorem vote_depth (h : BackwardRules M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {l v : S.Value} {n : Nat}
    (hv : ⟪w⟫ ⊨[M] σ.vote l v n) : n + 3 ≤ worldDepth w := by
  have go : ∀ k, ∀ w : World P S.EventType, worldDepth w = k →
      w.time ⪯ M.history.val → ∀ l v n,
      (⟪w⟫ ⊨[M] σ.vote l v n) → n + 3 ≤ worldDepth w := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hk hw l v n hv
      cases n with
      | zero =>
        rcases h.vote0? hw hv with he | ⟨s, m, _, ht⟩
        · obtain ⟨u, hu, he⟩ := quorum_witness he
          have := echo_depth h (predecessor_possible hw hu) he
          have := worldDepth_lt_of_accessible hu
          omega
        · obtain ⟨u, hu, hv'⟩ := observedAt_iff.mpr ht
          have := ih _ (hk ▸ worldDepth_lt_of_accessible hu) u rfl
            (predecessor_possible hw hu) s v m hv'
          have := worldDepth_lt_of_accessible hu
          omega
      | succ n =>
        obtain ⟨u, hu, hv'⟩ := quorum_witness (h.voteN? hw hv)
        have := ih _ (hk ▸ worldDepth_lt_of_accessible hu) u rfl
          (predecessor_possible hw hu) l v n hv'
        have := worldDepth_lt_of_accessible hu
        omega
  exact go _ w rfl hw l v n hv

/-- Every slow delivery has depth at least the static decision rank plus four. -/
theorem slow_delivery_depth (h : BackwardRules M σ) {d : World P S.EventType}
    (hd : d.time ⪯ M.history.val) {l v : S.Value}
    (hdel : ⟪d⟫ ⊨[M] σ.deliverSlow l v) :
    σ.depthBound l + 4 ≤ worldDepth d := by
  obtain ⟨u, hu, hv⟩ := quorum_witness (h.deliverSlow? hd hdel)
  have := vote_depth h (predecessor_possible hd hu) hv
  have := worldDepth_lt_of_accessible hu
  omega

/-- The fast path is unavailable when the delivery cone omits a participant. -/
theorem no_fast_delivery_of_usesOnly (h : BackwardRules M σ) {Q : Set P}
    (hQ : ∃ q, q ∉ Q) {d : World P S.EventType}
    (hd : d.time ⪯ M.history.val) (hu : UsesOnly Q d) {l v : S.Value}
    (hdel : ⟪d⟫ ⊨[M] σ.deliverFast l v) : False := by
  exact no_fast_path_of_usesOnly (σ := σ.toBase) hQ hu (h.deliverFast? hd hdel)

/-- The same bound applies to either delivery event when its cone uses a proper
subset of participants. -/
theorem delivery_depth_of_usesOnly (h : BackwardRules M σ) {Q : Set P}
    (hQ : ∃ q, q ∉ Q) {d : World P S.EventType}
    (hd : d.time ⪯ M.history.val) (hu : UsesOnly Q d) {l v : S.Value}
    (hdel : ⟪d⟫ ⊨[M] σ.deliver l v) :
    σ.depthBound l + 4 ≤ worldDepth d := by
  rcases (Sat.or ..).mp hdel with hs | hf
  · exact slow_delivery_depth h hd hs
  · exact (no_fast_delivery_of_usesOnly h hQ hd hu hf).elim

/-- An `AfterProposal` cone using only `Q` needs a member of `Q` other than the
deliverer. A causally minimal cone event cannot be by the deliverer. -/
theorem afterProposal_requires_other_participant {Q : Set P}
    {d : World P S.EventType} (hd : d.time ⪯ M.history.val)
    (hu : UsesOnly Q d) (ha : AfterProposal σ.toBase d) :
    ∃ p ∈ Q, p ≠ d.place := by
  obtain ⟨t, ht, hmin⟩ := exists_causally_minimal
    (fun t : World P S.EventType => t ∈ cone d)
    ⟨d, mem_cone.mpr (Or.inl rfl)⟩
  have htQ : t.place ∈ Q := by
    rcases mem_cone.mp ht with rfl | htd
    · exact hu.1
    · exact hu.2 t htd
  refine ⟨t.place, htQ, ?_⟩
  intro hp
  obtain ⟨s, hst, _⟩ := ha t ht hp
  apply hmin s hst
  rcases mem_cone.mp ht with rfl | htd
  · exact mem_cone.mpr (Or.inr hst)
  · exact mem_cone.mpr (Or.inr (accessible_trans hd hst htd))

/-- No singleton-local delivery can satisfy `AfterProposal`, independently of
the event rules and of the depth budget. -/
theorem no_afterProposal_singleton {q : P} {d : World P S.EventType}
    (hd : d.time ⪯ M.history.val) (hu : UsesOnly (fun p => p = q) d)
    (ha : AfterProposal σ.toBase d) : False := by
  obtain ⟨p, hp, hne⟩ := afterProposal_requires_other_participant hd hu ha
  exact hne (hp.trans hu.1.symm)

/-- On the one-fuse topology (`B = 0`, `D = B + 1`), the proposed honest,
quorum-local `AfterProposal` witness is impossible at every depth. -/
theorem no_afterProposal_one_fuse (π : Params S P) (hD : π.D = 1)
    {d : World P S.EventType} (hd : d.time ⪯ M.history.val)
    (hu : UsesOnly π.Q d) (ha : AfterProposal σ.toBase d) : False := by
  have hsingle : ∀ p ∈ π.Q, p = π.f 1 := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := π.mem_Q.mp hp
    have hi1 : i = 1 := by
      have := hi.1
      have := hi.2
      omega
    simpa only [hi1] using hpi
  apply no_afterProposal_singleton hd ⟨hsingle d.place hu.1,
    fun t ht => hsingle t.place (hu.2 t ht)⟩ ha

/-! ## A finite round execution on the fuse topology -/

namespace Rounds

/-- Distinct protocol event symbols for the exact-depth witness. -/
inductive EventSymbol where
  | propose | echo | vote (rank : Nat) | deliverSlow | deliverFast
  deriving DecidableEq

inductive PredSymbol where
  | live | correlation
  deriving DecidableEq

@[implicit_reducible] def signature (V : Type) : Signature := ⟨EventSymbol, PredSymbol, V⟩

def symbols {V : Type} (B : Nat) : ProtocolSignature (signature V) where
  liveSymb := .live
  correlationSymb := .correlation
  proposeSymb := .propose
  echoSymb := .echo
  voteSymb := .vote
  deliverSlowSymb := .deliverSlow
  deliverFastSymb := .deliverFast
  depthBound := fun _ => B

variable {V : Type} (π : Params (signature V) P) (B : Nat)

/-- Only the first fuse proposes; every fuse participates in every later round. -/
def actors (k : Nat) : List P :=
  if k = 0 then [π.f 1] else (List.range π.D).map (fun i => π.f (i + 1))

omit [Nonempty P] in
theorem mem_actors_zero {p : P} : p ∈ actors π 0 ↔ p = π.f 1 := by
  simp [actors]

omit [Nonempty P] in
theorem mem_actors_pos {k : Nat} (hk : 0 < k) {p : P} :
    p ∈ actors π k ↔ p ∈ π.Q := by
  unfold actors
  rw [ite_eq_right (by omega)]
  constructor
  · intro hp
    obtain ⟨i, hi, hip⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    exact π.mem_Q.mpr ⟨i + 1, ⟨by omega, by omega⟩, hip.symm⟩
  · intro hp
    obtain ⟨i, hi, hpi⟩ := π.mem_Q.mp hp
    apply List.mem_map.mpr
    refine ⟨i - 1, List.mem_range.mpr (by have := hi.1; have := hi.2; omega), ?_⟩
    have he : i - 1 + 1 = i := by have := hi.1; omega
    rw [he]
    exact hpi.symm

omit [Nonempty P] in
theorem actor_in_Q {k : Nat} {p : P} (hp : p ∈ actors π k) : p ∈ π.Q := by
  by_cases hk : k = 0
  · subst k
    rw [mem_actors_zero] at hp
    exact π.mem_Q.mpr ⟨1, ⟨Nat.le_refl _, π.D_pos⟩, hp⟩
  · exact (mem_actors_pos π (by omega)).mp hp

omit [Nonempty P] in
theorem first_actor (k : Nat) : π.f 1 ∈ actors π k := by
  by_cases hk : k = 0
  · subst k; exact (mem_actors_zero π).mpr rfl
  · exact (mem_actors_pos π (by omega)).mpr
      (π.mem_Q.mpr ⟨1, ⟨Nat.le_refl _, π.D_pos⟩, rfl⟩)

def label : Nat → MaybeEvent (signature V).EventType
  | 0 => .some ⟨.propose, [π.g 0]⟩
  | 1 => .some ⟨.echo, [π.g 0]⟩
  | k + 2 => if k ≤ B then .some ⟨.vote k, [π.g 0, π.g 0]⟩
      else if k = B + 1 then .some ⟨.deliverSlow, [π.g 0, π.g 0]⟩ else †

def entries : Nat → List (World P (signature V).EventType)
  | 0 => []
  | k + 1 => (actors π k).map (fun p => (p, label π B k, .mk (entries k))) ++ entries k

def time (k : Nat) : PreHistory P (signature V).EventType := .mk (entries π B k)

def event (k : Nat) (p : P) : World P (signature V).EventType :=
  (p, label π B k, time π B k)

omit [Nonempty P] in
theorem mem_time (t : World P (signature V).EventType) (n : Nat) :
    t ∈ time π B n ↔ ∃ k, k < n ∧ ∃ p ∈ actors π k, t = event π B k p := by
  induction n with
  | zero =>
    constructor
    · intro ht; cases ht
    · rintro ⟨k, hk, _⟩; omega
  | succ n ih =>
    have hs : t ∈ time π B (n + 1) ↔
        (∃ p ∈ actors π n, t = event π B n p) ∨ t ∈ time π B n := by
      change t ∈ (actors π n).map (fun p => (p, label π B n, .mk (entries π B n))) ++
        entries π B n ↔ _
      rw [List.mem_append]
      constructor
      · rintro (ht | ht)
        · obtain ⟨p, hp, he⟩ := List.mem_map.mp ht
          exact Or.inl ⟨p, hp, he.symm⟩
        · exact Or.inr ht
      · rintro (⟨p, hp, he⟩ | ht)
        · exact Or.inl (List.mem_map.mpr ⟨p, hp, he.symm⟩)
        · exact Or.inr ht
    rw [hs, ih]
    constructor
    · rintro (⟨p, hp, he⟩ | ⟨k, hk, p, hp, he⟩)
      · exact ⟨n, by omega, p, hp, he⟩
      · exact ⟨k, by omega, p, hp, he⟩
    · rintro ⟨k, hk, p, hp, he⟩
      by_cases hn : k = n
      · subst k; exact Or.inl ⟨p, hp, he⟩
      · exact Or.inr ⟨k, by omega, p, hp, he⟩

omit [Nonempty P] in
theorem event_mem {k n : Nat} {p : P} (hk : k < n) (hp : p ∈ actors π k) :
    event π B k p ∈ time π B n := (mem_time π B _ n).mpr ⟨k, hk, p, hp, rfl⟩

omit [Nonempty P] in
theorem time_subset {k n : Nat} (h : k ≤ n) : time π B k ⊆ time π B n := by
  intro t ht
  obtain ⟨j, hj, p, hp, rfl⟩ := (mem_time π B t k).mp ht
  exact event_mem π B (by omega) hp

omit [Nonempty P] in
theorem hered (n : Nat) : isHereditarilyTransitive (time π B n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [isHereditarilyTransitive_unfold]
    constructor
    · rintro h ⟨p, e, ht⟩
      obtain ⟨k, hk, q, _, he⟩ := (mem_time π B (p, e, h) n).mp ht
      have hh : h = time π B k := congrArg World.time he
      rw [hh]
      exact time_subset π B (by omega)
    · rintro h ⟨p, e, ht⟩
      obtain ⟨k, hk, q, _, he⟩ := (mem_time π B (p, e, h) n).mp ht
      have hh : h = time π B k := congrArg World.time he
      rw [hh]
      exact ih k hk

omit [Nonempty P] in
theorem sequential (n : Nat) (p : P) :
    isSequential (Event := (signature V).EventType) p (time π B n) := by
  intro t u ht hu htp hup
  obtain ⟨i, _, q, hq, rfl⟩ := (mem_time π B t n).mp ht
  obtain ⟨j, _, r, hr, rfl⟩ := (mem_time π B u n).mp hu
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact Or.inl (event_mem π B hij hq)
  · subst j
    have hqr : q = r := htp.trans hup.symm
    subst r
    exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (event_mem π B hij hr))

omit [Nonempty P] in
theorem height_time (n : Nat) : PreHistory.height (time π B n) = n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Nat.le_antisymm
    · apply PreHistory.height_mk_le
      intro t ht
      obtain ⟨k, hk, p, _, rfl⟩ := (mem_time π B t n).mp ht
      change PreHistory.height (time π B k) ≤ n
      rw [ih k hk]
      omega
    · cases n with
      | zero => exact worldDepth_pos (S := signature V) (π.f 1, †, time π B 0)
      | succ k =>
        have hh := PreHistory.height_lt_of_happensBefore
          (show time π B k ≺− time π B (k + 1) from
            ⟨π.f 1, label π B k, event_mem π B (Nat.lt_succ_self k) (first_actor π k)⟩)
        rw [ih k (Nat.lt_succ_self k)] at hh
        omega

def history : History P (signature V).EventType := ⟨time π B (B + 4), hered π B _⟩

def rawModel : Model (signature V) P := π.mkModel (symbols B).toBase (history π B) (fun _ => False)

/-- All fuses execute the rounds, while no participant is designated live. This
is a completed model of the theory; no fair-completion hypothesis is used. -/
def model : Model (signature V) P := HBB4.stripLive (symbols B) (rawModel π B)

theorem model_topology : (model π B).learner = π.T := rfl

theorem model_correlation : corrOf (symbols B).toBase (model π B) = π.κ := by
  exact (HBB4.stripLive_corrOf (rawModel π B)).trans (π.mkModel_corrOf _ _)

theorem possible_sequential {h : PreHistory P (signature V).EventType}
    (hh : h ⪯ (model π B).history.val) (p : P) :
    isSequential (Event := (signature V).EventType) p h := by
  rcases (PreHistory.happensBeforeEq_iff _ _).mp hh with hh | hh
  · exact History.sequentiality_of_predecessor (H := (model π B).history) hh
      (sequential π B (B + 4) p)
  · rw [hh]
    exact sequential π B (B + 4) p

theorem envOK : EnvOK (symbols B).toBase (model π B) := by
  apply π.envOK_of (model_topology π B) (model_correlation π B)
  intro h hh
  exact ⟨possible_sequential π B hh _, 1, ⟨Nat.le_refl _, π.D_pos⟩,
    possible_sequential π B hh _⟩

theorem environment (hD : π.D = B + 1) : HBB4.Env (symbols B) (model π B) := by
  apply HBB4.env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) (model π B)
    (envOK π B) (π.coherent (model_correlation π B))
  intro l
  have h := π.depthLE_of_envOK (model_topology π B) (model_correlation π B) (envOK π B) l
  rw [hD] at h
  simpa using h

omit [Nonempty P] in
theorem label_cases {k : Nat} {E : (signature V).EventType}
    (h : label π B k = .some E) :
    (k = 0 ∧ E = ⟨.propose, [π.g 0]⟩) ∨ (k = 1 ∧ E = ⟨.echo, [π.g 0]⟩) ∨
    (∃ r, r ≤ B ∧ k = r + 2 ∧ E = ⟨.vote r, [π.g 0, π.g 0]⟩) ∨
    (k = B + 3 ∧ E = ⟨.deliverSlow, [π.g 0, π.g 0]⟩) := by
  match k, h with
  | 0, h => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)
  | r + 2, h =>
    simp only [label] at h
    by_cases hr : r ≤ B
    · rw [ite_eq_left hr] at h
      exact Or.inr (Or.inr (Or.inl ⟨r, hr, rfl, by cases h; rfl⟩))
    · rw [ite_eq_right hr] at h
      by_cases hr' : r = B + 1
      · rw [ite_eq_left hr'] at h
        exact Or.inr (Or.inr (Or.inr ⟨by omega, by cases h; rfl⟩))
      · rw [ite_eq_right hr'] at h
        cases h

theorem event_index {w : World P (signature V).EventType} {E : (signature V).EventType}
    (h : ⟪w⟫ ⊨[model π B] Formula.ofEvent E) :
    ∃ k, k < B + 4 ∧ ∃ p ∈ actors π k,
      w = event π B k p ∧ label π B k = .some E := by
  obtain ⟨he, hm⟩ := HBB4.ofEvent_iff'.mp h
  obtain ⟨k, hk, p, hp, rfl⟩ := (mem_time π B w (B + 4)).mp hm
  exact ⟨k, hk, p, hp, rfl, he⟩

theorem actual {k : Nat} {p : P} (hk : k < B + 4) (hp : p ∈ actors π k)
    {E : (signature V).EventType} (he : label π B k = .some E) :
    ⟪event π B k p⟫ ⊨[model π B] Formula.ofEvent E :=
  HBB4.ofEvent_iff'.mpr ⟨he, event_mem π B hk hp⟩

theorem echo_world {w : World P (signature V).EventType} {v : V}
    (h : ⟪w⟫ ⊨[model π B] (symbols B).echo v) :
    ∃ p, w = event π B 1 p ∧ v = π.g 0 ∧ p ∈ π.Q := by
  obtain ⟨k, _, p, hp, rfl, he⟩ := event_index π B h
  rcases label_cases π B he with ⟨_, hE⟩ | ⟨rfl, hE⟩ | ⟨r, _, _, hE⟩ | ⟨_, hE⟩ <;>
    simp [symbols] at hE
  exact ⟨p, rfl, hE, (mem_actors_pos π (by omega)).mp hp⟩

theorem vote_world {w : World P (signature V).EventType} {l v : V} {n : Nat}
    (h : ⟪w⟫ ⊨[model π B] (symbols B).vote l v n) :
    ∃ p, w = event π B (n + 2) p ∧ l = π.g 0 ∧ v = π.g 0 ∧ n ≤ B ∧ p ∈ π.Q := by
  obtain ⟨k, _, p, hp, rfl, he⟩ := event_index π B h
  rcases label_cases π B he with ⟨_, hE⟩ | ⟨_, hE⟩ | ⟨r, hr, rfl, hE⟩ | ⟨_, hE⟩ <;>
    simp [symbols] at hE
  have hnr : n = r := EventSymbol.vote.inj hE.1
  rcases hE.2 with ⟨rfl, rfl⟩
  subst r
  exact ⟨p, rfl, rfl, rfl, hr, (mem_actors_pos π (by omega)).mp hp⟩

theorem slow_world {w : World P (signature V).EventType} {l v : V}
    (h : ⟪w⟫ ⊨[model π B] (symbols B).deliverSlow l v) :
    ∃ p, w = event π B (B + 3) p ∧ l = π.g 0 ∧ v = π.g 0 ∧ p ∈ π.Q := by
  obtain ⟨k, _, p, hp, rfl, he⟩ := event_index π B h
  rcases label_cases π B he with ⟨_, hE⟩ | ⟨_, hE⟩ | ⟨r, _, _, hE⟩ | ⟨rfl, hE⟩ <;>
    simp [symbols] at hE
  exact ⟨p, rfl, hE.1, hE.2, (mem_actors_pos π (by omega)).mp hp⟩

theorem no_fast {w : World P (signature V).EventType} {l v : V}
    (h : ⟪w⟫ ⊨[model π B] (symbols B).deliverFast l v) : False := by
  obtain ⟨k, _, p, hp, rfl, he⟩ := event_index π B h
  rcases label_cases π B he with ⟨_, hE⟩ | ⟨_, hE⟩ | ⟨r, _, _, hE⟩ | ⟨_, hE⟩ <;>
    simp [symbols] at hE

theorem certificate {k j : Nat} {p : P}
    (hw : (event π B k p).time ⪯ (model π B).history.val)
    (hj : 0 < j) (hjk : j < k) {E : (signature V).EventType}
    (he : label π B j = .some E) :
    ⟪event π B k p⟫ ⊨[model π B] □ᶠ↓[[π.g 0]] (Formula.ofEvent E) := by
  apply (HBB4.cert_iff hw (π.g 0) E).mpr
  refine ⟨π.Q, π.Q_quorum, fun q hq => ?_⟩
  exact ⟨event π B j q, event_mem π B hjk ((mem_actors_pos π hj).mpr hq), rfl, he⟩

theorem backward : BackwardRules (model π B) (symbols B) where
  echo? := by
    intro w hw v hv
    obtain ⟨p, rfl, rfl, _⟩ := echo_world π B hv
    apply (HBB4.observed_iff hw _).mpr
    exact ⟨event π B 0 (π.f 1), event_mem π B (by omega) (first_actor π 0), rfl⟩
  vote0? := by
    intro w hw l v hv
    obtain ⟨p, rfl, rfl, rfl, _, _⟩ := vote_world π B hv
    exact Or.inl (certificate π B hw (j := 1) (by omega) (by omega) rfl)
  voteN? := by
    intro w hw l v n hv
    obtain ⟨p, rfl, rfl, rfl, hn, _⟩ := vote_world π B hv
    exact certificate π B hw (j := n + 2) (by omega) (by omega)
      (by simp [label, symbols, show n ≤ B by omega])
  deliverSlow? := by
    intro w hw l v hv
    obtain ⟨p, rfl, rfl, rfl, _⟩ := slow_world π B hv
    exact certificate π B hw (j := B + 2) (by omega) (by omega) (by simp [label, symbols])
  deliverFast? := by
    intro w hw l v hv
    exact (no_fast π B hv).elim
  echoNE := by
    intro w _ v u hv hu
    obtain ⟨_, _, hv, _⟩ := echo_world π B hv
    obtain ⟨t, _, _, ht⟩ := (Sat.past (model π B) w _).mp hu
    obtain ⟨_, _, hu, _⟩ := echo_world π B ht
    exact hv.trans hu.symm
  voteNE := by
    intro w _ l b v u n hv hu _ hne
    obtain ⟨_, _, _, hv, _, _⟩ := vote_world π B hv
    obtain ⟨t, _, _, ht⟩ := (Sat.past (model π B) w _).mp hu
    obtain ⟨_, _, _, hu, _, _⟩ := vote_world π B ht
    exact (hne (hu.trans hv.symm)).elim

/-- The finite round execution satisfies the complete causally monotone theory.
Its live set is empty, so its forward obligations are vacuous. -/
theorem protocol (hD : π.D = B + 1) : ProtocolCM (model π B) (symbols B) where
  toBackwardRules := backward π B
  toEnvRules := (environment π B hD).1
  toForwardRules := HBB4.stripLive_forward (rawModel π B)
  thyLive := HBB4.stripLive_thyLive (rawModel π B)
  causalMonotone := (environment π B hD).2

/-- The last round contains a slow delivery at the lower-bound depth for every
fuse. -/
theorem slow_actual {p : P} (hp : p ∈ π.Q) :
    ⟪event π B (B + 3) p⟫ ⊨[model π B] (symbols B).deliverSlow (π.g 0) (π.g 0) := by
  apply actual π B (by omega) ((mem_actors_pos π (by omega)).mpr hp)
  show label π B (B + 1 + 2) = _
  simp [label, symbols]

omit [Nonempty P] in
theorem cone_subset {p : P} (hp : p ∈ π.Q) :
    cone (event π B (B + 3) p) ⊆ time π B (B + 4) := by
  intro t ht
  rcases mem_cone.mp ht with rfl | ht
  · exact event_mem π B (by omega) ((mem_actors_pos π (by omega)).mpr hp)
  · exact time_subset π B (by omega) t ht

omit [Nonempty P] in
theorem honest_cone {p : P} (hp : p ∈ π.Q) : HonestCone (event π B (B + 3) p) := by
  intro q t u ht hu htp hup
  exact sequential π B (B + 4) q t u (cone_subset π B hp t ht)
    (cone_subset π B hp u hu) htp hup

omit [Nonempty P] in
theorem uses_only {p : P} (hp : p ∈ π.Q) : UsesOnly π.Q (event π B (B + 3) p) := by
  refine ⟨hp, ?_⟩
  intro t ht
  obtain ⟨k, _, q, hq, rfl⟩ := (mem_time π B t (B + 3)).mp ht
  exact actor_in_Q π hq

omit [Nonempty P] in
/-- Any fuse other than the proposer satisfies `AfterProposal` throughout its
delivery cone. -/
theorem after_proposal {p : P} (hp : p ∈ π.Q) (hne : p ≠ π.f 1) :
    AfterProposal (symbols B).toBase (event π B (B + 3) p) := by
  intro t ht htp
  obtain ⟨k, _, q, hq, rfl⟩ := (mem_time π B t (B + 4)).mp (cone_subset π B hp t ht)
  have hqp : q = p := htp
  have hk : 0 < k := by
    by_cases hk0 : k = 0
    · subst k
      have hq1 := (mem_actors_zero π).mp hq
      exact (hne (hqp.symm.trans hq1)).elim
    · omega
  refine ⟨event π B 0 (π.f 1), event_mem π B hk (first_actor π 0), π.g 0, rfl⟩

omit [Nonempty P] in
/-- The proposer itself fails `AfterProposal`: its initial proposal has empty
past and belongs to its delivery cone. This holds at every budget. -/
theorem proposer_not_after_proposal :
    ¬ AfterProposal (symbols B).toBase (event π B (B + 3) (π.f 1)) := by
  intro ha
  have hmem : event π B 0 (π.f 1) ∈ cone (event π B (B + 3) (π.f 1)) :=
    mem_cone.mpr (Or.inr (event_mem π B (by omega) (first_actor π 0)))
  obtain ⟨s, hs, _⟩ := ha _ hmem rfl
  exact List.not_mem_nil (show s ∈ ([] : List (World P (signature V).EventType)) from hs)

/-- The bound `B + 4` is attained by an honest quorum-local slow delivery after
a proposal, on every fuse topology with `D = B + 1 ≥ 2`. -/
theorem exact_witness (hB : 1 ≤ B) (hD : π.D = B + 1) :
    ∃ M : Model (signature V) P,
      ProtocolCM M (symbols B) ∧ M.learner = π.T ∧ corrOf (symbols B).toBase M = π.κ ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (symbols B).deliverSlow (π.g 0) (π.g 0)) ∧
        UsesOnly π.Q d ∧ HonestCone d ∧ AfterProposal (symbols B).toBase d ∧
        worldDepth d = B + 4 := by
  have h2 : 2 ≤ π.D := by omega
  have hp : π.f 2 ∈ π.Q := π.mem_Q.mpr ⟨2, ⟨by omega, h2⟩, rfl⟩
  have hne : π.f 2 ≠ π.f 1 := π.f_ne h2 π.D_pos (by omega)
  refine ⟨model π B, protocol π B hD, model_topology π B, model_correlation π B,
    event π B (B + 3) (π.f 2),
    event_mem π B (by omega) ((mem_actors_pos π (by omega)).mpr hp),
    slow_actual π B hp, uses_only π B hp, honest_cone π B hp, after_proposal π B hp hne, ?_⟩
  exact height_time π B (B + 3)

/-- Explicit finite participants and finite learner/value sort: `B + 2`
participants (one hub and `B + 1` fuses), and `B + 3` values. -/
def finiteParams (B : Nat) : Params (signature (Fin (B + 3))) (Fin (B + 2)) where
  f := fun i => ⟨i % (B + 2), Nat.mod_lt _ (by omega)⟩
  g := fun i => ⟨i % (B + 3), Nat.mod_lt _ (by omega)⟩
  D := B + 1
  f_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < B + 2 := by omega
    have hj' : j < B + 2 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  g_inj := by
    intro i j hi hj he
    have hv := congrArg Fin.val he
    have hi' : i < B + 3 := by omega
    have hj' : j < B + 3 := by omega
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv
  D_pos := by omega

/-- The exact budgeted bound is attained on a topology whose participant and
value types are both explicitly finite, for every `B ≥ 1`. -/
theorem finite_exact_witness (B : Nat) (hB : 1 ≤ B) :
    ∃ M : Model (signature (Fin (B + 3))) (Fin (B + 2)),
      ProtocolCM M (symbols B) ∧ M.learner = (finiteParams B).T ∧
      corrOf (symbols B).toBase M = (finiteParams B).κ ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (symbols B).deliverSlow ((finiteParams B).g 0) ((finiteParams B).g 0)) ∧
        UsesOnly (finiteParams B).Q d ∧ HonestCone d ∧ AfterProposal (symbols B).toBase d ∧
        worldDepth d = B + 4 :=
  exact_witness (finiteParams B) B hB rfl

end Rounds

end ModalDistribution.LowerBound.BudgetDepth
