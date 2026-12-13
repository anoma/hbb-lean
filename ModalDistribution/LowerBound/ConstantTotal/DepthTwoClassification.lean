import ModalDistribution.LowerBound.ConstantTotal.DepthTwoGraph
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthZero
import ModalDistribution.LowerBound.TopologyOptimum.PairTokenFastOptimum

/-! # The semantic depth-two boundary for a uniform quorum system

For constant total correlation, budget zero, at least two payload values, and
one quorum system used by all learners, a protocol attaining every target
within depth two must have either a compulsory forced participant or exactly
two participants and only the universal quorum. This statement preserves
superset quorums and every designated delivery author. Initial auxiliary
tuples remain unrestricted throughout the lower-bound argument.
-/

namespace ModalDistribution.LowerBound.DepthTwoClassification

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev T (L : Semifilter P) : Topology (signature V) P := fun _ => L
abbrev Environment (L : Semifilter P) := Zero.Environment (T (V := V) L) κTop

def Hub (L : Semifilter P) : Prop :=
  ∃ p, (∀ Q ∈ L.quorums, p ∈ Q) ∧
    ∃ U ∈ L.quorums, ∃ W ∈ L.quorums, ∀ x ∈ U, x ∈ W → x = p

def Pair (L : Semifilter P) : Prop :=
  ∃ p q : P, p ≠ q ∧ (∀ x, x = p ∨ x = q) ∧
    ∀ Q ∈ L.quorums, ∀ x, x ∈ Q

def AuthorPair (L : Semifilter P) (p q : P) : Prop :=
  p ≠ q ∧ ∀ R ∈ L.quorums,
    ∃ U ∈ L.quorums, ∃ W ∈ L.quorums,
      ∀ x ∈ U, x ∈ W → x ∈ R ∧ (x = p ∨ x = q)

omit [Nonempty P] in
theorem authorPair_symm {L : Semifilter P} {p q : P} (pair : AuthorPair L p q) :
    AuthorPair L q p := by
  refine ⟨Ne.symm pair.1, ?_⟩
  intro R hr
  obtain ⟨U, hu, W, hw, within⟩ := pair.2 R hr
  exact ⟨U, hu, W, hw, fun x xu xw =>
    ⟨(within x xu xw).1, (within x xu xw).2.symm⟩⟩

omit [Nonempty P] in
theorem authorPair_covers {L : Semifilter P} {p q : P} (pair : AuthorPair L p q)
    {R : Set P} (quorum : R ∈ L.quorums) : p ∈ R ∨ q ∈ R := by
  obtain ⟨U, hu, W, hw, within⟩ := pair.2 R quorum
  obtain ⟨x, xu, xw⟩ := L.pairwiseInter hu hw
  obtain ⟨xr, rfl | rfl⟩ := within x xu xw
  · exact Or.inl xr
  · exact Or.inr xr

theorem standard_of_hits {L : Semifilter P} {S : Set P}
    (hits : ∀ U ∈ L.quorums, ∀ W ∈ L.quorums, ∃ p, p ∈ S ∧ p ∈ U ∧ p ∈ W)
    {M : Model (signature V) P} (topology : M.learner = T L)
    (correlation : corrOf (symbols 0).toBase M = κTop)
    (sequential : ∀ p ∈ S, isSequential p M.history.val) : Environment L M := by
  have envOK : EnvOK (symbols 0).toBase M := by
    intro w hw a b _
    apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
    intro U hu W hw'
    rw [topology] at hu hw'
    obtain ⟨p, ps, pu, pw⟩ := hits U hu W hw'
    exact ⟨p, ⟨pu, pw⟩, isSequential_of_possible hw (sequential p ps)⟩
  exact ⟨HBB4.Local.ThreeAcceptors.env_of_envOK envOK correlation, topology, correlation⟩

/-- A shallow execution supplies the exact combinatorial recovery condition.
The proof works without first choosing a finite table of candidate profiles. -/
theorem authorPair_of_delivery
    (L : Semifilter P) (Proto : Protocol (signature V) P (symbols 0).toBase)
    (correct : Proto.Correct) (environment : Proto.env = Environment (V := V) L)
    {a v u : V} (different : v ≠ u)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T L) (correlation : corrOf (symbols 0).toBase M = κTop)
    {s d : World P (signature V).EventType}
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose, [z]⟩ → w = s)
    (member : d ∈ M.history.val) (delivery : ⟪d⟫ ⊨[M] (symbols 0).toBase.deliver a v)
    (honest : HonestCone d) (after : AfterProposal (symbols 0).toBase d)
    (depth : worldDepth d ≤ 2) : AuthorPair L s.place d.place := by
  classical
  have before : s ≪ d := by
    obtain ⟨t, ht, z, hz⟩ := after d (mem_cone.mpr (Or.inl rfl)) rfl
    exact (unique t (M.history.time_subset member t ht) z hz) ▸ ht
  have distinct : s.place ≠ d.place := by
    intro same
    obtain ⟨t, ht, z, hz⟩ := after s (mem_cone.mpr (Or.inr before)) same
    have ts := unique t (M.history.time_subset
      (M.history.time_subset member s before) t ht) z hz
    have smaller := worldDepth_lt_of_accessible ht
    rw [ts] at smaller
    exact (Nat.lt_irrefl _ smaller).elim
  refine ⟨distinct, ?_⟩
  intro R hr
  apply Classical.byContradiction
  intro missing
  let S : Set P := fun p => ¬ (p ∈ R ∧ (p = s.place ∨ p = d.place))
  have hits : ∀ U ∈ L.quorums, ∀ W ∈ L.quorums,
      ∃ p, p ∈ S ∧ p ∈ U ∧ p ∈ W := by
    intro U hu W hw
    apply Classical.byContradiction
    intro noPoint
    apply missing
    refine ⟨U, hu, W, hw, ?_⟩
    intro p pu pw
    apply Classical.byContradiction
    intro outside
    exact noPoint ⟨p, outside, pu, pw⟩
  have localCorrect : HBB4.Local.CorrectOn Proto Set.univ :=
    ⟨correct.1, fun N hn he hf b z _ => correct.2.1 N hn he hf b z,
      fun N hn he hf b c z _ => correct.2.2 N hn he hf b c z⟩
  have lower := DepthTwoQuorumObstruction.lower_of_profile Proto localCorrect (T L) κTop S
    (fun N nt nc ns => environment ▸ standard_of_hits hits nt nc ns)
    (a := a) (b := a) (v := v) (u := u) trivial different (fun _ _ _ => trivial)
    hr execution topology correlation unique member delivery honest
    (fun p ps pr =>
      ⟨fun eq => ps ⟨pr, Or.inl eq⟩, fun eq => ps ⟨pr, Or.inr eq⟩⟩)
  omega

omit [Nonempty P] in
theorem hub_of_singleton {L : Semifilter P} {p : P}
    (singleton : (fun x => x = p) ∈ L.quorums) : Hub L := by
  refine ⟨p, ?_, _, singleton, _, singleton, fun x xp _ => xp⟩
  intro Q hq
  obtain ⟨x, xp, xq⟩ := L.pairwiseInter singleton hq
  exact xp ▸ xq

omit [Nonempty P] in
theorem wide_of_no_singleton {L : Semifilter P}
    (none : ¬ ∃ p, (fun x => x = p) ∈ L.quorums) :
    ∀ Q ∈ L.quorums, ∀ p, ∃ q ∈ Q, q ≠ p := by
  classical
  intro Q hq p
  apply Classical.byContradiction
  intro missing
  have only : ∀ x ∈ Q, x = p := by
    intro x hx
    apply Classical.byContradiction
    intro different
    exact missing ⟨x, hx, different⟩
  obtain ⟨q, hq'⟩ := Semifilter.quorum_nonempty hq
  have pq : p ∈ Q := only q hq' ▸ hq'
  have same : Q = (fun x => x = p) := by
    funext x
    exact propext ⟨only x, fun eq => eq ▸ pq⟩
  exact none ⟨p, same ▸ hq⟩

theorem authorPair_neighbors
    (L : Semifilter P) (v u : V) (different : v ≠ u)
    (wide : ∀ Q ∈ L.quorums, ∀ p, ∃ q ∈ Q, q ≠ p)
    (real : Realizable (Environment (V := V) L) (Within (T := T L) 2)) :
    ∀ Q ∈ L.quorums, ∀ q, ∃ p ∈ Q, q ≠ p ∧ AuthorPair L q p := by
  classical
  obtain ⟨Proto, correct, _, environment, _, attain⟩ := real
  intro Q hQ q
  obtain ⟨k, hk, differentK⟩ := wide Q hQ q
  let Q' : Set P := fun p => p ∈ Q ∨ p = q
  have quorum : Q' ∈ L.quorums := L.upwardClosed hQ (fun _ hp => Or.inl hp)
  let target : Target (T (V := V) L) :=
    ⟨v, v, Q', quorum, q, Or.inr rfl, k, Or.inl hk, differentK⟩
  obtain ⟨M, execution, env, _, _, _, unique, d, member, delivery, place,
    only, honest, after, depth⟩ := attain target
  obtain ⟨s, _, _, unique⟩ := unique
  have standard : Environment L M := environment ▸ env
  have pair := authorPair_of_delivery L Proto correct environment different execution
    standard.2.1 standard.2.2 unique member delivery honest after depth
  have before : s ≪ d := by
    obtain ⟨w, hw, z, hz⟩ := after d (mem_cone.mpr (Or.inl rfl)) rfl
    exact (unique w (M.history.time_subset member w hw) z hz) ▸ hw
  have sQ : s.place ∈ Q := by
    rcases only.2 s before with inside | equal
    · exact inside
    · exact (pair.1 (equal.trans place.symm)).elim
  refine ⟨s.place, sQ, ?_, ?_⟩
  · exact fun eq => pair.1 (eq.symm.trans place.symm)
  · have swapped := authorPair_symm pair
    rw [show d.place = q from place] at swapped
    exact swapped

noncomputable def graph
    (L : Semifilter P) (v u : V) (different : v ≠ u)
    (wide : ∀ Q ∈ L.quorums, ∀ p, ∃ q ∈ Q, q ≠ p)
    (real : Realizable (Environment (V := V) L) (Within (T := T L) 2)) :
    DepthTwoGraph.Data P where
  quorums := L.quorums
  edge := AuthorPair L
  inhabited := L.nonempty
  intersects := fun _ hu _ hw => L.pairwiseInter hu hw
  symmetric := authorPair_symm
  covers := fun pair _ hr => authorPair_covers pair hr
  dominates := authorPair_neighbors L v u different wide real
  recovery := fun pair => pair.2

omit [Nonempty P] in
theorem triangle_system {L : Semifilter P}
    (wide : ∀ Q ∈ L.quorums, ∀ p, ∃ q ∈ Q, q ≠ p)
    {p q r : P} (_pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (cover : ∀ x, x = p ∨ x = q ∨ x = r)
    (pairPQ : (fun x => x = p ∨ x = q) ∈ L.quorums)
    (pairPR : (fun x => x = p ∨ x = r) ∈ L.quorums)
    (pairQR : (fun x => x = q ∨ x = r) ∈ L.quorums) :
    L = (Tri.mk p q r (Ne.symm pr) (Ne.symm qr)).sys := by
  apply Semifilter.ext
  intro Q
  change Q ∈ L.quorums ↔ (p ∈ Q ∧ q ∈ Q) ∨ (p ∈ Q ∧ r ∈ Q) ∨ (q ∈ Q ∧ r ∈ Q)
  constructor
  · intro hQ
    obtain ⟨x, hx⟩ := Semifilter.quorum_nonempty hQ
    obtain ⟨y, hy, ne⟩ := wide Q hQ x
    rcases cover x with rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inl ⟨hy, hx⟩
    · exact (ne rfl).elim
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr ⟨hy, hx⟩)
    · exact (ne rfl).elim
  · rintro (both | both | both)
    · exact L.upwardClosed pairPQ (fun _ h => h.elim (fun eq => eq ▸ both.1) (fun eq => eq ▸ both.2))
    · exact L.upwardClosed pairPR (fun _ h => h.elim (fun eq => eq ▸ both.1) (fun eq => eq ▸ both.2))
    · exact L.upwardClosed pairQR (fun _ h => h.elim (fun eq => eq ▸ both.1) (fun eq => eq ▸ both.2))

/-- Complete necessary boundary for the original all-target depth-two objective
on one uniform quorum system. The triangle alternative is excluded using the
existing original hiding-completion lower bound. -/
theorem cap_two_boundary
    (L : Semifilter P) (v u : V) (different : v ≠ u)
    (real : Realizable (Environment (V := V) L) (Within (T := T L) 2)) :
    Hub L ∨ Pair L := by
  classical
  by_cases singleton : ∃ p, (fun x => x = p) ∈ L.quorums
  · obtain ⟨p, hp⟩ := singleton
    exact Or.inl (hub_of_singleton hp)
  have wide := wide_of_no_singleton singleton
  let G := graph L v u different wide real
  rcases G.classification with hub | pair | triangle
  · obtain ⟨p, forced, common⟩ := hub
    exact Or.inl ⟨p, common, forced⟩
  · exact Or.inr pair
  · obtain ⟨p, q, r, pq, pr, qr, cover, hpq, hpr, hqr⟩ := triangle
    let τ : Tri P := ⟨p, q, r, Ne.symm pr, Ne.symm qr⟩
    have same : L = τ.sys := triangle_system wide pq pr qr cover hpq hpr hqr
    have impossible := Zero.tri_lower τ pq v v u different 2
      (show Realizable (Zero.Environment (fun _ => τ.sys) κTop)
        (Within (T := fun _ => τ.sys) 2) from same ▸ real)
    omega

/-- The compulsory-hub alternative has one explicit protocol attaining every
target and retaining the original fast contracts. -/
theorem hub_compiler
    (L : Semifilter P) (hub : Hub L) (a : V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment (V := V) L ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto Set.univ ∧
      ∀ x : Target (T (V := V) L),
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 2 x M := by
  obtain ⟨p, common, U, hu, W, hw, only⟩ := hub
  have every : ∀ b Q, Q ∈ ((T (V := V) L) b).quorums → p ∈ Q :=
    fun _ => common
  let Proto := HubFast.protocol (T (V := V) L) κTop p participants allP values
  obtain ⟨correct, hide, fast, network, attain⟩ :=
    HubFast.combined (T (V := V) L) κTop p every participants allP values
  have all : (fun v : V => v ∈ values) = Set.univ := by
    funext v
    exact propext ⟨fun _ => trivial, fun _ => allV v⟩
  have environment : Proto.env = Environment (V := V) L :=
    HubFast.standard_environment_eq (T (V := V) L) p every
      (a := a) (b := a) hu hw only 0 participants allP values
  exact ⟨Proto, HBB4.Local.correct_of_correctOn_univ (all ▸ correct), hide,
    environment, network, all ▸ fast, fun x => attain x (allV x.learner)⟩

theorem hub_realizable
    (L : Semifilter P) (hub : Hub L) (a : V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    Realizable (Environment (V := V) L) (Within (T := T L) 2) := by
  obtain ⟨Proto, correct, hide, environment, network, _, attain⟩ :=
    hub_compiler L hub a participants allP values allV
  exact ⟨Proto, correct, hide, environment, network, attain⟩

theorem pair_realizable
    (L : Semifilter P) (pair : Pair L) (a : V)
    (values : List V) (allV : ∀ v, v ∈ values) :
    Realizable (Environment (V := V) L) (Within (T := T L) 2) := by
  obtain ⟨p, q, different, cover, full⟩ := pair
  letI : Nonempty V := ⟨a⟩
  exact PairToken.Fast.realizable_zero_of_pair (T (V := V) L) p q different cover
    (fun _ => full) values allV

/-- The exceptional two-participant case also retains the original fast
contracts, with the same protocol serving every target. -/
theorem pair_compiler
    (L : Semifilter P) (pair : Pair L) (a : V)
    (values : List V) (allV : ∀ v, v ∈ values) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment (V := V) L ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto Set.univ ∧
      ∀ x : Target (T (V := V) L),
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 2 x M := by
  obtain ⟨p, q, different, cover, full⟩ := pair
  letI : Nonempty V := ⟨a⟩
  exact PairToken.Fast.exists_fast_zero_of_pair (T (V := V) L) p q different cover
    (fun _ => full) values allV

/-- Both alternatives of the exact boundary admit an explicit constructor
with correctness, hiding completion, the original environment and liveness,
and the original fast contracts. -/
theorem boundary_compiler
    (L : Semifilter P) (boundary : Hub L ∨ Pair L) (a : V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment (V := V) L ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto Set.univ ∧
      ∀ x : Target (T (V := V) L),
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 2 x M := by
  rcases boundary with hub | pair
  · exact hub_compiler L hub a participants allP values allV
  · exact pair_compiler L pair a values allV

/-- Exact depth-two feasibility for the original minimax protocol class.
The right-hand side is a finite quorum condition when participants are finite. -/
theorem cap_two_iff
    (L : Semifilter P) (v u : V) (different : v ≠ u)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    Realizable (Environment (V := V) L) (Within (T := T L) 2) ↔ Hub L ∨ Pair L := by
  constructor
  · exact cap_two_boundary L v u different
  · rintro (hub | pair)
    · exact hub_realizable L hub v participants allP values allV
    · exact pair_realizable L pair v values allV

theorem four_realizable
    (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    Realizable (Environment (V := V) L) (Within (T := T L) 4) := by
  let M := PaddedEcho.run (T (V := V) L) κTop ∅ emptyHist
  have admitted : Environment L M := standard_of_hits (S := Set.univ)
    (fun U hu W hw => by
      obtain ⟨p, pu, pw⟩ := L.pairwiseInter hu hw
      exact ⟨p, trivial, pu, pw⟩)
    rfl (PaddedEcho.run_corr ..)
    (by intro p _ z w hz; exact (mem_emptyHist z hz).elim)
  exact Zero.upper (T (V := V) L) κTop
    (HBB4.Local.Hiding.top_envStable (T L) 0) HBB4.Local.Hiding.top_tickInvariant
    participants allP values allV ⟨M, admitted⟩

/-- On a nonempty target family, the classified boundary is exactly `D* = 2`. -/
theorem optimum_two_iff
    (L : Semifilter P) (v u : V) (different : v ≠ u)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (targets : Nonempty (Target (T (V := V) L))) :
    first (Environment (V := V) L) (T L) 4 = some 2 ↔ Hub L ∨ Pair L := by
  obtain ⟨n, eq, _, attained, least⟩ := first_spec (T (V := V) L) κTop
    (Environment L) (fun _ he => he.2) 4 (four_realizable L participants allP values allV)
  constructor
  · intro two
    have same : n = 2 := Option.some.inj (eq.symm.trans two)
    exact (cap_two_iff L v u different participants allP values allV).mp (same ▸ attained)
  · intro classified
    have upper := least 2 ((cap_two_iff L v u different participants allP values allV).mpr classified)
    obtain ⟨x⟩ := targets
    obtain ⟨_, _, _, _, _, witnesses⟩ := attained
    obtain ⟨_, _, _, _, _, _, _, d, _, _, _, _, _, after, depth⟩ := witnesses x
    have lower := Nat.le_trans (TopologyDepth.after_lower after) depth
    have same : n = 2 := by omega
    exact same ▸ eq

namespace Executable

variable [DecidableEq P]

/-- Finite bases for the one uniform quorum system. -/
structure Basis (L : Semifilter P) (bases : List (List P)) : Prop where
  sound : ∀ Q ∈ bases, (fun p => p ∈ Q) ∈ L.quorums
  covers : ∀ Q ∈ L.quorums, ∃ R ∈ bases, ∀ p ∈ R, p ∈ Q

def hubCheck (participants : List P) (bases : List (List P)) : Bool :=
  decide (∃ p ∈ participants, (∀ Q ∈ bases, p ∈ Q) ∧
    ∃ U ∈ bases, ∃ W ∈ bases, ∀ x ∈ U, x ∈ W → x = p)

def pairCheck (participants : List P) (bases : List (List P)) : Bool :=
  decide (∃ p ∈ participants, ∃ q ∈ participants,
    p ≠ q ∧ (∀ x ∈ participants, x = p ∨ x = q) ∧
      ∀ Q ∈ bases, ∀ x ∈ participants, x ∈ Q)

def boundaryCheck (participants : List P) (bases : List (List P)) : Bool :=
  hubCheck participants bases || pairCheck participants bases

omit [Nonempty P] in
theorem hubCheck_spec (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases) :
    hubCheck participants bases = true ↔ Hub L := by
  rw [hubCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, common, U, hu, W, hw, only⟩
    refine ⟨p, ?_, _, basis.sound U hu, _, basis.sound W hw, only⟩
    intro Q hq
    obtain ⟨R, hr, inside⟩ := basis.covers Q hq
    exact inside p (common R hr)
  · rintro ⟨p, common, U, hu, W, hw, only⟩
    obtain ⟨U₀, hu₀, insideU⟩ := basis.covers U hu
    obtain ⟨W₀, hw₀, insideW⟩ := basis.covers W hw
    exact ⟨p, allP p, fun Q hq => common _ (basis.sound Q hq),
      U₀, hu₀, W₀, hw₀, fun x xu xw => only x (insideU x xu) (insideW x xw)⟩

omit [Nonempty P] in
theorem pairCheck_spec (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases) :
    pairCheck participants bases = true ↔ Pair L := by
  rw [pairCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, q, _, different, cover, full⟩
    refine ⟨p, q, different, fun x => cover x (allP x), ?_⟩
    intro Q hq x
    obtain ⟨R, hr, inside⟩ := basis.covers Q hq
    exact inside x (full R hr x (allP x))
  · rintro ⟨p, q, different, cover, full⟩
    exact ⟨p, allP p, q, allP q, different, fun x _ => cover x,
      fun Q hq x _ => full _ (basis.sound Q hq) x⟩

omit [Nonempty P] in
theorem boundaryCheck_spec (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases) :
    boundaryCheck participants bases = true ↔ Hub L ∨ Pair L := by
  simp only [boundaryCheck, Bool.or_eq_true,
    hubCheck_spec L participants allP bases basis, pairCheck_spec L participants allP bases basis]

theorem boundaryCheck_of_realizable (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases)
    (v u : V) (different : v ≠ u)
    (real : Realizable (Environment (V := V) L) (Within (T := T L) 2)) :
    boundaryCheck participants bases = true :=
  (boundaryCheck_spec L participants allP bases basis).mpr
    (cap_two_boundary L v u different real)

/-- A terminating exact decision procedure for depth-two feasibility in this
uniform constant-total subclass. -/
theorem boundaryCheck_iff_realizable (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases)
    (values : List V) (allV : ∀ v, v ∈ values)
    (v u : V) (different : v ≠ u) :
    boundaryCheck participants bases = true ↔
      Realizable (Environment (V := V) L) (Within (T := T L) 2) :=
  (boundaryCheck_spec L participants allP bases basis).trans
    (cap_two_iff L v u different participants allP values allV).symm

theorem boundaryCheck_iff_optimum_two (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases)
    (values : List V) (allV : ∀ v, v ∈ values)
    (v u : V) (different : v ≠ u)
    (targets : Nonempty (Target (T (V := V) L))) :
    boundaryCheck participants bases = true ↔
      first (Environment (V := V) L) (T L) 4 = some 2 :=
  (boundaryCheck_spec L participants allP bases basis).trans
    (optimum_two_iff L v u different participants allP values allV targets).symm

/-- info: [true, false, false] -/
#guard_msgs in
#eval ([[[0, 1], [0, 2]], [[0, 1]], [[0, 1], [0, 2], [1, 2]]] :
    List (List (List (Fin 3)))).map (boundaryCheck [0, 1, 2])

/-- info: true -/
#guard_msgs in
#eval boundaryCheck ([0, 1] : List (Fin 2)) [[0, 1]]

end Executable

end ModalDistribution.LowerBound.DepthTwoClassification
