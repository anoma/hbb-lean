import ModalDistribution.LowerBound.HBB4Analysis.LocalHiding
import ModalDistribution.LowerBound.FiniteHistories.QuorumRounds

/-!
# Depth four is optimal when no correlation row changes

The class of topologies: three acceptors `x`, `y`, `z` (`Tri`), every learner's
quorums are the sets containing two of them, and all learners are always
correlated. No correlation row ever changes there, so `MaxDepth(L) = 0`
(`maxDepth_zero`), and the last-tuple rules of `LocalFairness.lean` run with
budget zero: propose, echo, vote, deliver, depth four.

* `protocol` is those rules as a `Protocol` on this class, for any finite set of
  participants, any finite set `Λ` of learners and any type of values. It is
  correct for the learners (`protocol_correctOn`), has hiding completion
  (`protocol_hiding`) and covers the environment (`protocol_covers`).
* `exact` gives, for each value and each of the two side quorums `{x, z}` and
  `{y, z}`, a fair execution with exactly that quorum live and a single proposal,
  in which the value is delivered at depth exactly four.
* `lower_bound` is the bound for every protocol: with Agreement, Liveness 2 from
  the learner to itself, hiding completion and the same environment, two
  deliveries of different values, one through each side quorum, cannot both have
  depth below four.
* `tight` puts the two together: the executions of `exact` satisfy the hypotheses
  of `lower_bound`.

The bound is about two values. A protocol may privilege one value and deliver it
at depth three (`Asymmetric.fair_depth_three`); what no protocol can do is deliver
both of two values that fast.
-/

namespace ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-! ## The class -/

/-- When all learners are always correlated, no correlation row changes. -/
theorem maxDepth_zero {M : Model (signature V) P}
    (hκ : corrOf (symbols 0).toBase M = κTop) (l : V) :
    maxDepth M (Correlated M (symbols 0).correlationSymb) l = 0 := by
  apply maxDepth_eq_zero_of_constant
  intro w u
  funext a
  exact propext ⟨fun _ => correlated_of_top hκ u l a, fun _ => correlated_of_top hκ w l a⟩

/-- With constant total correlation, `correlationSeq` is the whole environment. -/
theorem env_of_envOK {M : Model (signature V) P}
    (hE : EnvOK (symbols 0).toBase M) (hκ : corrOf (symbols 0).toBase M = κTop) :
    Env (symbols 0) M := by
  have hc : ∀ w a b, Correlated M (symbols 0).correlationSymb w a b :=
    fun w a b => correlated_of_top hκ w a b
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    have hz := maxDepth_zero hκ l
    change maxDepth M (Correlated M (symbols 0).correlationSymb) l ≤ 0
    omega
  · intro w hw a b h; exact hE hw h
  · intro w _ a b _; exact hc w b a
  · intro w _ a b c _ _; exact hc w a c
  · intro w _ a b _ u _ _; exact hc u a b
  · intro w _ a b _ u _; exact hc u a b

variable (τ : Tri P)

/-- The last-tuple rules with budget zero on the three-acceptor class. -/
def protocol (Λ : Set V) (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners) :
    Protocol (signature V) P (symbols 0).toBase :=
  localProtocol (symbols 0) Λ (distinct_symbols 0) (fun _ => τ.sys) κTop
    (Hiding.top_completion (fun _ => τ.sys) 0 Λ participants hparticipants learners hlearners)

section Admissible

variable (Λ : Set V) (participants : List P) (hparticipants : ∀ p, p ∈ participants)
  (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners)

theorem protocol_correctOn :
    CorrectOn (protocol τ Λ participants hparticipants learners hlearners) Λ :=
  localProtocol_correctOn (symbols 0) Λ (distinct_symbols 0) (fun _ => τ.sys) κTop _

theorem protocol_selfCascade {L : V} (hL : L ∈ Λ) :
    (protocol τ Λ participants hparticipants learners hlearners).SelfCascade L :=
  fun M hM he hf v =>
    (protocol_correctOn τ Λ participants hparticipants learners hlearners).2.2
      M hM he hf L L v hL

theorem protocol_hiding :
    (protocol τ Λ participants hparticipants learners hlearners).HidingCompletion :=
  Hiding.top_hidingCompletion (fun _ => τ.sys) 0 Λ participants hparticipants
    learners hlearners _

theorem protocol_covers (M : Model (signature V) P) (hT : M.learner = fun _ => τ.sys)
    (hE : EnvOK (symbols 0).toBase M) (hκ : corrOf (symbols 0).toBase M = κTop) :
    (protocol τ Λ participants hparticipants learners hlearners).env M :=
  ⟨env_of_envOK hE hκ, hT, hκ⟩

end Admissible

/-! ## The lower bound, for every protocol -/

/-- **Lower bound.** On the three-acceptor class, take any protocol with
Agreement, Liveness 2 from `L` to itself, hiding completion, and an environment
that covers the class. Take a delivery `d₀` of `v₀` for `L` whose cone avoids `y`,
and a delivery `d₁` of a different value `v₁` for `L` whose cone avoids `x`, each
with an honest cone, made by a participant other than the side acceptor, and in
which `z` does not act first. Then one of the two has depth at least four. -/
theorem lower_bound (Proto : Protocol (signature V) P (symbols 0).toBase)
    (hAgree : Proto.Agreement) {L : V} (hCascade : Proto.SelfCascade L)
    (hHide : Proto.HidingCompletion)
    (hcover : ∀ M : Model (signature V) P, M.learner = (fun _ => τ.sys) →
      EnvOK (symbols 0).toBase M → corrOf (symbols 0).toBase M = κTop → Proto.env M)
    {M0 M1 : Model (signature V) P}
    (hM0 : M0 ∈ Proto.executions) (hM1 : M1 ∈ Proto.executions)
    (hT0 : M0.learner = fun _ => τ.sys) (hT1 : M1.learner = fun _ => τ.sys)
    (hκ0 : corrOf (symbols 0).toBase M0 = κTop) (hκ1 : corrOf (symbols 0).toBase M1 = κTop)
    {d0 d1 : World P (signature V).EventType}
    (hd0 : d0 ∈ M0.history.val) (hd1 : d1 ∈ M1.history.val) {v0 v1 : V}
    (hdel0 : ⟪d0⟫ ⊨[M0] (symbols 0).deliverSlow L v0)
    (hdel1 : ⟪d1⟫ ⊨[M1] (symbols 0).deliverSlow L v1)
    (hv : v0 ≠ v1)
    (hHon0 : HonestCone d0) (hHon1 : HonestCone d1)
    (ha0 : ∀ t ∈ cone d0, t.place ≠ τ.y) (ha1 : ∀ t ∈ cone d1, t.place ≠ τ.x)
    (hp0 : d0.place ≠ τ.x) (hp1 : d1.place ≠ τ.y)
    (hz0 : ∀ u ∈ cone d0, u.place = τ.z → 2 ≤ worldDepth u)
    (hz1 : ∀ u ∈ cone d1, u.place = τ.z → 2 ≤ worldDepth u) :
    4 ≤ worldDepth d0 ∨ 4 ≤ worldDepth d1 :=
  one_round_depth_of Proto hAgree hCascade hHide τ hcover hM0 hM1 hT0 hT1 hκ0 hκ1
    hd0 hd1 hdel0 hdel1 hv hHon0 hHon1 ha0 ha1 hp0 hp1 hz0 hz1

/-! ## The execution that attains it -/

section Witness

variable (a : P) (L v : V)

/-- A side quorum: the acceptor `a` and the swing acceptor `z`. -/
def side : Set P := fun p => p = a ∨ p = τ.z

def voters : List P := [a, τ.z]

omit [Nonempty P] in
theorem voters_side (p : P) : p ∈ voters τ a ↔ p ∈ side τ a := by
  change p ∈ [a, τ.z] ↔ (p = a ∨ p = τ.z)
  simp

/-- `a` proposes `v`; `a` and `z` echo it and vote for it. -/
def rounds : History P (signature V).EventType :=
  QuorumRounds.history (voters τ a) a L v 3

/-- The rounds, and then `z` delivers. -/
def history : History P (signature V).EventType :=
  append (rounds τ a L v) τ.z (.some ⟨.deliverSlow, [L, v]⟩)

def delivery : World P (signature V).EventType :=
  (τ.z, .some ⟨.deliverSlow, [L, v]⟩, (rounds τ a L v).val)

def prefixModel : Model (signature V) P :=
  Hiding.model (fun _ => τ.sys) κTop ∅ (history τ a L v)

omit [Nonempty P] in
theorem actors_nonempty (k : Nat) : a ∈ QuorumRounds.actors (voters τ a) a k := by
  by_cases hk : k = 0
  · simp [QuorumRounds.actors, hk]
  · simp [QuorumRounds.actors, hk, voters]

omit [Nonempty P] in
theorem certificate (hQ : side τ a ∈ τ.sys.quorums) :
    HasCert (fun _ => τ.sys : Topology (signature V) P) L (delivery τ a L v)
      ⟨.vote 0, [L, v]⟩ := by
  refine ⟨side τ a, hQ, fun p hp => ?_⟩
  exact ⟨QuorumRounds.event (voters τ a) a L v 2 p,
    Layers.event_mem _ _ (by omega) (by
      change p ∈ QuorumRounds.actors (voters τ a) a 2
      rw [QuorumRounds.actors, ite_eq_right (by omega)]
      exact (voters_side τ a p).mpr hp), rfl, rfl⟩

theorem backward (hQ : side τ a ∈ τ.sys.quorums) :
    BackwardRules (prefixModel τ a L v) (symbols 0) := by
  have hb : BackwardRules
      (Hiding.model (fun _ => τ.sys) κTop ∅ (rounds τ a L v)) (symbols 0) :=
    QuorumRounds.backward (voters τ a) a L v (voters_side τ a) hQ 0 _ rfl rfl
  apply backward_of_local
  intro w hw
  rw [show corrOf (symbols 0).toBase (prefixModel τ a L v) = κTop from
    Hiding.model_correlation _ κTop 0 _ _]
  rcases mem_append.mp hw with rfl | hw
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hE; cases hE
    · intro l u hE; cases hE
    · intro l u n hE; cases hE
    · intro l u hE
      have hu : L = l ∧ v = u := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj hE)
        simp at hs
        exact hs
      obtain ⟨rfl, rfl⟩ := hu
      exact certificate τ a L v hQ
    · intro l u hE; cases hE
    · intro u z hE; cases hE
    · intro l b u z n hE; cases hE
  · have hlocal := local_of_backward hb hw
    rw [show corrOf (symbols 0).toBase
      (Hiding.model (fun _ => τ.sys) κTop ∅ (rounds τ a L v)) = κTop from
      Hiding.model_correlation _ κTop 0 _ _] at hlocal
    exact hlocal

omit [Nonempty P] in
theorem sequential (p : P) :
    isSequential (Event := (signature V).EventType) p (history τ a L v).val :=
  append_sequential_iff.mpr (Layers.sequential _ _ 3 p)

omit [Nonempty P] in
theorem depth : worldDepth (delivery τ a L v) = 4 := by
  change PreHistory.height (QuorumRounds.time (voters τ a) a L v 3) = 4
  exact Layers.height_time _ _ (fun k => ⟨a, actors_nonempty τ a k⟩) 3

omit [Nonempty P] in
theorem delivery_mem : delivery τ a L v ∈ (history τ a L v).val := append_mem _ _ _

omit [Nonempty P] in
/-- Only `a` and `z` act in the cone of the delivery. -/
theorem cone_side {t : World P (signature V).EventType}
    (ht : t ∈ cone (delivery τ a L v)) : t.place = a ∨ t.place = τ.z := by
  rcases mem_cone.mp ht with rfl | ht
  · exact Or.inr rfl
  · obtain ⟨k, _, p, hp, rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    change p = a ∨ p = τ.z
    by_cases hk : k = 0
    · subst k
      left
      simpa [QuorumRounds.actors] using hp
    · exact (voters_side τ a p).mp
        (by simpa only [QuorumRounds.actors, ite_eq_right hk] using hp)

omit [Nonempty P] in
/-- `z` does not act first: its events come after the proposal. -/
theorem swing_depth (haz : a ≠ τ.z) {u : World P (signature V).EventType}
    (hu : u ∈ cone (delivery τ a L v)) (hz : u.place = τ.z) : 2 ≤ worldDepth u := by
  rcases mem_cone.mp hu with rfl | hu
  · rw [depth]; omega
  · obtain ⟨k, _, p, hp, rfl⟩ := (Layers.mem_time _ _ _ _).mp hu
    have hpz : p = τ.z := hz
    have hk : k ≠ 0 := by
      intro hk
      subst hk
      have hpa : p = a := by simpa [QuorumRounds.actors] using hp
      exact haz (hpa.symm.trans hpz)
    have hh : worldDepth (Layers.event (QuorumRounds.actors (voters τ a) a)
        (QuorumRounds.label L v) k p) = k + 1 :=
      Layers.height_time _ _ (fun j => ⟨a, actors_nonempty τ a j⟩) k
    rw [hh]
    omega

omit [Nonempty P] in
theorem honest : HonestCone (delivery τ a L v) := by
  intro p
  apply isSequential_of_events_in (H' := (history τ a L v).val) ?_ (sequential τ a L v p)
  intro t ht _
  rcases mem_cone.mp ht with rfl | ht
  · exact delivery_mem τ a L v
  · exact (history τ a L v).time_subset (delivery_mem τ a L v) t ht

omit [Nonempty P] in
/-- The only proposal in the prefix is of `v`. -/
theorem proposals {t : World P (signature V).EventType}
    (ht : t ∈ (history τ a L v).val) {u : V}
    (he : t.event = .some ⟨.propose, [u]⟩) : u = v := by
  rcases mem_append.mp ht with rfl | ht
  · cases he
  · obtain ⟨k, _, p, _, rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    match k with
    | 0 =>
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj he) |>.symm
      simp at hs; exact hs
    | 1 | k + 2 => simp [Layers.event, QuorumRounds.label] at he

variable (Λ : Set V) (participants : List P) (hparticipants : ∀ p, p ∈ participants)
  (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners)

/-- **The rules deliver at depth exactly four.** For a side quorum `{a, z}` there
is a fair execution with exactly that quorum live, in which `v` is the only value
proposed and `z` delivers it for `L` at depth four, through that quorum alone. -/
theorem exact (haz : a ≠ τ.z) (hQ : side τ a ∈ τ.sys.quorums) :
    ∃ M ∈ (protocol τ Λ participants hparticipants learners hlearners).executions,
      (protocol τ Λ participants hparticipants learners hlearners).env M ∧
      (protocol τ Λ participants hparticipants learners hlearners).fair M ∧
      M.learner = (fun _ => τ.sys) ∧ corrOf (symbols 0).toBase M = κTop ∧
      (∀ p h, IsLive (symbols 0).toBase M p h ↔ p ∈ side τ a) ∧
      (∀ t ∈ M.history.val, ∀ u : V, t.event = .some ⟨.propose, [u]⟩ → u = v) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverSlow L v) ∧
        worldDepth d = 4 ∧ HonestCone d ∧ d.place = τ.z ∧
        (∀ t ∈ cone d, t.place = a ∨ t.place = τ.z) ∧
        (∀ u ∈ cone d, u.place = τ.z → 2 ≤ worldDepth u) := by
  let Proto := protocol τ Λ participants hparticipants learners hlearners
  let M₀ := prefixModel τ a L v
  have hκ₀ : corrOf (symbols 0).toBase M₀ = κTop := Hiding.model_correlation _ κTop 0 _ _
  have hb : M₀ ∈ Proto.executions := backward τ a L v hQ
  have henv : Proto.env M₀ :=
    ⟨env_of_envOK (τ.envOK_of rfl (sequential τ a L v τ.x) (sequential τ a L v τ.y)
      (sequential τ a L v τ.z)) hκ₀, rfl, hκ₀⟩
  obtain ⟨M, hM, hfair, he, hT, hκ, hlive, hsub, hnew⟩ :=
    Proto.fair_completion M₀ hb henv (side τ a) (fun p _ => sequential τ a L v p)
  have hd : delivery τ a L v ∈ M.history.val := hsub _ (delivery_mem τ a L v)
  refine ⟨M, hM, he, hfair, hT, hκ.trans hκ₀, hlive, ?_, delivery τ a L v, hd,
    ofEvent_iff.mpr ⟨rfl, hd⟩, depth τ a L v, honest τ a L v, rfl,
    fun t ht => cone_side τ a L v ht, fun u hu hz => swing_depth τ a L v haz hu hz⟩
  intro t ht u hE
  by_cases h0 : t ∈ M₀.history.val
  · exact proposals τ a L v h0 hE
  · exact ((hnew t ht h0).2 u hE).elim

end Witness

/-! ## Optimality -/

/-- **Depth four is attained and cannot be improved for two values.** For two
different values there are fair single-proposal executions of the last-tuple
rules, one through `{x, z}` and one through `{y, z}`, that deliver at depth
exactly four and satisfy every hypothesis of `lower_bound`. By `lower_bound`, no
protocol with Agreement, Liveness 2 for `L`, hiding completion and the same
environment has two such deliveries both of depth below four. -/
theorem tight (hxy : τ.x ≠ τ.y) (Λ : Set V)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners)
    (L v0 v1 : V) :
    ∃ M0 ∈ (protocol τ Λ participants hparticipants learners hlearners).executions,
    ∃ M1 ∈ (protocol τ Λ participants hparticipants learners hlearners).executions,
      (protocol τ Λ participants hparticipants learners hlearners).fair M0 ∧
      (protocol τ Λ participants hparticipants learners hlearners).fair M1 ∧
      M0.learner = (fun _ => τ.sys) ∧ M1.learner = (fun _ => τ.sys) ∧
      corrOf (symbols 0).toBase M0 = κTop ∧ corrOf (symbols 0).toBase M1 = κTop ∧
      ∃ d0 ∈ M0.history.val, ∃ d1 ∈ M1.history.val,
        (⟪d0⟫ ⊨[M0] (symbols 0).deliverSlow L v0) ∧
        (⟪d1⟫ ⊨[M1] (symbols 0).deliverSlow L v1) ∧
        worldDepth d0 = 4 ∧ worldDepth d1 = 4 ∧
        HonestCone d0 ∧ HonestCone d1 ∧
        (∀ t ∈ cone d0, t.place ≠ τ.y) ∧ (∀ t ∈ cone d1, t.place ≠ τ.x) ∧
        d0.place ≠ τ.x ∧ d1.place ≠ τ.y ∧
        (∀ u ∈ cone d0, u.place = τ.z → 2 ≤ worldDepth u) ∧
        (∀ u ∈ cone d1, u.place = τ.z → 2 ≤ worldDepth u) := by
  obtain ⟨M0, hM0, _, hf0, hT0, hκ0, _, _, d0, hd0, hdel0, hdep0, hhon0, hpl0, hcone0, hz0⟩ :=
    exact τ τ.x L v0 Λ participants hparticipants learners hlearners
      (fun h => τ.hxz h.symm) (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
  obtain ⟨M1, hM1, _, hf1, hT1, hκ1, _, _, d1, hd1, hdel1, hdep1, hhon1, hpl1, hcone1, hz1⟩ :=
    exact τ τ.y L v1 Λ participants hparticipants learners hlearners
      (fun h => τ.hyz h.symm) (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
  refine ⟨M0, hM0, M1, hM1, hf0, hf1, hT0, hT1, hκ0, hκ1, d0, hd0, d1, hd1, hdel0, hdel1,
    hdep0, hdep1, hhon0, hhon1, ?_, ?_, ?_, ?_, hz0, hz1⟩
  · intro t ht h
    rcases hcone0 t ht with hx | hz
    · exact hxy (hx.symm.trans h)
    · exact τ.hyz (hz.symm.trans h)
  · intro t ht h
    rcases hcone1 t ht with hy | hz
    · exact hxy (h.symm.trans hy)
    · exact τ.hxz (hz.symm.trans h)
  · rw [hpl0]; exact τ.hxz
  · rw [hpl1]; exact τ.hyz

end ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors
