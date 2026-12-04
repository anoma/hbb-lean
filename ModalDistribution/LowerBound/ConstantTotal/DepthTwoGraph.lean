import ModalDistribution.LowerBound.ConstantTotal.DepthTwoQuorumObstruction

/-! # The finite graph obstruction for depth-two author pairs

This module proves a combinatorial classification. Its hypotheses describe
candidate proposer/deliverer edges: every quorum is a total dominating vertex
cover, and each edge's intersection with each recovery quorum includes an
intersection of two quorums. The conclusions are a compulsory forced vertex,
a universal quorum on two vertices, or the three pair quorums on three vertices.

The module does not assert that these hypotheses characterize arbitrary
exposure-based protocol feasibility. The graph theorem is separate from the
semantic necessary condition in `DepthTwoQuorumObstruction`.
-/

namespace ModalDistribution.LowerBound.DepthTwoGraph

variable {P : Type}

structure Data (P : Type) where
  quorums : Set (Set P)
  edge : P → P → Prop
  inhabited : quorums.Nonempty
  intersects : ∀ U ∈ quorums, ∀ W ∈ quorums, ∃ p, p ∈ U ∧ p ∈ W
  symmetric : ∀ {p q}, edge p q → edge q p
  covers : ∀ {p q}, edge p q → ∀ Q ∈ quorums, p ∈ Q ∨ q ∈ Q
  dominates : ∀ Q ∈ quorums, ∀ p, ∃ q ∈ Q, p ≠ q ∧ edge p q
  recovery : ∀ {p q}, edge p q → ∀ R ∈ quorums,
    ∃ U ∈ quorums, ∃ W ∈ quorums,
      ∀ x ∈ U, x ∈ W → x ∈ R ∧ (x = p ∨ x = q)

namespace Data

variable (G : Data P)

def Forced (p : P) : Prop :=
  ∃ U ∈ G.quorums, ∃ W ∈ G.quorums, ∀ x ∈ U, x ∈ W → x = p

def Hub : Prop := ∃ p, G.Forced p ∧ ∀ Q ∈ G.quorums, p ∈ Q

def Pair : Prop :=
  ∃ p q : P, p ≠ q ∧ (∀ x, x = p ∨ x = q) ∧
    ∀ Q ∈ G.quorums, ∀ x, x ∈ Q

def Triangle : Prop :=
  ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    (∀ x, x = p ∨ x = q ∨ x = r) ∧
    (fun x => x = p ∨ x = q) ∈ G.quorums ∧
    (fun x => x = p ∨ x = r) ∈ G.quorums ∧
    (fun x => x = q ∨ x = r) ∈ G.quorums

/-- A singleton quorum intersection forces its vertex to be adjacent to every
other vertex. No assumption about the sizes of the quorum lists is needed. -/
theorem universal_of_forced {p : P} (forced : G.Forced p) {x : P} (different : x ≠ p) :
    G.edge p x := by
  obtain ⟨U, hu, W, hw, only⟩ := forced
  by_cases xu : x ∈ U
  · obtain ⟨y, yu, _, xy⟩ := G.dominates U hu x
    have yw : y ∈ W := (G.covers xy W hw).resolve_left
      (fun xw => different (only x xu xw))
    exact (only y yu yw) ▸ G.symmetric xy
  · obtain ⟨y, yw, _, xy⟩ := G.dominates W hw x
    have yu : y ∈ U := (G.covers xy U hu).resolve_left xu
    exact (only y yu yw) ▸ G.symmetric xy

/-- If a recovery quorum omits one endpoint, the other endpoint is individually
forced by a pairwise quorum intersection. -/
theorem forced_of_omitted {p q : P} (edge : G.edge p q)
    {R : Set P} (quorum : R ∈ G.quorums) (omits : p ∉ R) : G.Forced q := by
  obtain ⟨U, hu, W, hw, within⟩ := G.recovery edge R quorum
  refine ⟨U, hu, W, hw, ?_⟩
  intro x xu xw
  obtain ⟨xr, xp | xq⟩ := within x xu xw
  · exact (omits (xp ▸ xr)).elim
  · exact xq

theorem all_forced_of_missing {p : P} (forced : G.Forced p)
    {R : Set P} (quorum : R ∈ G.quorums) (omits : p ∉ R) :
    ∀ x, G.Forced x := by
  intro x
  by_cases same : x = p
  · exact same ▸ forced
  · exact G.forced_of_omitted (G.universal_of_forced forced same) quorum omits

theorem universal_quorums_of_none (none : ∀ p, ¬ G.Forced p) :
    ∀ R ∈ G.quorums, ∀ p, p ∈ R := by
  classical
  obtain ⟨Q, hq⟩ := G.inhabited
  intro R hr p
  apply Classical.byContradiction
  intro missing
  obtain ⟨q, _, _, edge⟩ := G.dominates Q hq p
  exact none q (G.forced_of_omitted edge hr missing)

theorem pair_of_none [Nonempty P] (none : ∀ p, ¬ G.Forced p) : G.Pair := by
  classical
  obtain ⟨Q, hq⟩ := G.inhabited
  let p : P := Classical.choice inferInstance
  obtain ⟨q, _, different, edge⟩ := G.dominates Q hq p
  obtain ⟨U, hu, W, hw, within⟩ := G.recovery edge Q hq
  have all := G.universal_quorums_of_none none
  exact ⟨p, q, different, fun x => (within x (all U hu x) (all W hw x)).2, all⟩

/-- If all vertices are forced and one is omitted by a quorum, there are exactly
three vertices, and all three two-vertex sets are quorums. -/
theorem triangle_of_all_forced {p : P} (forced : G.Forced p)
    (allForced : ∀ x, G.Forced x)
    {R : Set P} (quorum : R ∈ G.quorums) (omits : p ∉ R) : G.Triangle := by
  classical
  obtain ⟨U, hu, W, hw, only⟩ := forced
  obtain ⟨z, zu, zw⟩ := G.intersects U hu W hw
  have zp : z = p := only z zu zw
  have pu : p ∈ U := zp ▸ zu
  have pw : p ∈ W := zp ▸ zw
  obtain ⟨q, qu, pq, _⟩ := G.dominates U hu p
  obtain ⟨r, rw, pr, _⟩ := G.dominates W hw p
  have notQW : q ∉ W := fun qw => pq (only q qu qw).symm
  have notRU : r ∉ U := fun ru => pr (only r ru rw).symm
  have qr : q ≠ r := fun eq => notRU (eq ▸ qu)
  have coverParticipants (x : P) : x = p ∨ x = q ∨ x = r := by
    by_cases xq : x = q
    · exact Or.inr (Or.inl xq)
    by_cases xr : x = r
    · exact Or.inr (Or.inr xr)
    have xw : x ∈ W := (G.covers
      (G.universal_of_forced (allForced x) (Ne.symm xq)) W hw).resolve_right notQW
    have xu : x ∈ U := (G.covers
      (G.universal_of_forced (allForced x) (Ne.symm xr)) U hu).resolve_right notRU
    exact Or.inl (only x xu xw)
  have setU : U = (fun x => x = p ∨ x = q) := by
    funext x
    apply propext
    constructor
    · intro xu
      rcases coverParticipants x with xp | xq | xr
      · exact Or.inl xp
      · exact Or.inr xq
      · exact (notRU (xr ▸ xu)).elim
    · rintro (rfl | rfl)
      · exact pu
      · exact qu
  have setW : W = (fun x => x = p ∨ x = r) := by
    funext x
    apply propext
    constructor
    · intro xw
      rcases coverParticipants x with xp | xq | xr
      · exact Or.inl xp
      · exact (notQW (xq ▸ xw)).elim
      · exact Or.inr xr
    · rintro (rfl | rfl)
      · exact pw
      · exact rw
  have qR : q ∈ R :=
    (G.covers (G.universal_of_forced (allForced p) (Ne.symm pq)) R quorum).resolve_left omits
  have rR : r ∈ R :=
    (G.covers (G.universal_of_forced (allForced p) (Ne.symm pr)) R quorum).resolve_left omits
  have setR : R = (fun x => x = q ∨ x = r) := by
    funext x
    apply propext
    constructor
    · intro xr
      rcases coverParticipants x with xp | xq | xeq
      · exact (omits (xp ▸ xr)).elim
      · exact Or.inl xq
      · exact Or.inr xeq
    · rintro (rfl | rfl)
      · exact qR
      · exact rR
  exact ⟨p, q, r, pq, pr, qr, coverParticipants, setU ▸ hu, setW ▸ hw, setR ▸ quorum⟩

/-- Complete classification of graphs satisfying the stated finite author-pair
constraints. This theorem does not assume that `P` is already finite. -/
theorem classification [Nonempty P] : G.Hub ∨ G.Pair ∨ G.Triangle := by
  classical
  by_cases hub : G.Hub
  · exact Or.inl hub
  by_cases anyForced : ∃ p, G.Forced p
  · obtain ⟨p, forced⟩ := anyForced
    have missing : ∃ R ∈ G.quorums, p ∉ R := by
      apply Classical.byContradiction
      intro none
      apply hub
      refine ⟨p, forced, ?_⟩
      intro R hr
      apply Classical.byContradiction
      intro out
      exact none ⟨R, hr, out⟩
    obtain ⟨R, hr, out⟩ := missing
    exact Or.inr (Or.inr (G.triangle_of_all_forced forced
      (G.all_forced_of_missing forced hr out) hr out))
  · exact Or.inr (Or.inl (G.pair_of_none (fun p hp => anyForced ⟨p, hp⟩)))

end Data
end ModalDistribution.LowerBound.DepthTwoGraph
