import ModalDistribution.LowerBound.ConstantTotal.TripleQuorumLower

/-! # The depth-two boundary with one protected learner

The previous depth-two classification was stated with full correctness for
all learners. Its lower boundary already follows from global Agreement and
Happy/Cascade correctness at one protected learner. This module establishes
that precise protected-list version.
-/

namespace ModalDistribution.LowerBound.ProtectedDepthTwoLower

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis (Target Within)
open DepthTwoClassification (T Environment AuthorPair Hub Pair standard_of_hits)
open TripleQuorumLower (DoubleTripleIntersection)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Raising a delivery cap preserves all other original protocol contracts. -/
theorem cap_mono (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners : List V) {small large : Nat} (bound : small ≤ large)
    (realized : SeedProtectedOptimum.RealizableOn T E learners small) :
    SeedProtectedOptimum.RealizableOn T E learners large := by
  obtain ⟨Proto,correct,hide,env,network,targets⟩ := realized
  refine ⟨Proto,correct,hide,env,network,?_⟩
  intro x hx
  obtain ⟨M,run,valid,fair,marks,happy,unique,d,hd,del,place,only,honest,after,depth⟩ := targets x hx
  exact ⟨M,run,valid,fair,marks,happy,unique,d,hd,del,place,only,honest,after,
    Nat.le_trans depth bound⟩

/-- A depth-two delivery supplies the same author-pair recovery condition
when only its learner is protected. -/
theorem author_pair
    (L : Semifilter P) (Proto : Protocol (signature V) P (symbols 0).toBase)
    {learners : Set V} (correct : HBB4.Local.CorrectOn Proto learners)
    (environment : Proto.env = Environment (V := V) L)
    {a v u : V} (goodLearner : a ∈ learners) (different : v ≠ u)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T L) (correlation : corrOf (symbols 0).toBase M = κTop)
    {s d : World P (signature V).EventType}
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose,[z]⟩ → w = s)
    (member : d ∈ M.history.val)
    (delivery : ⟪d⟫ ⊨[M] (symbols 0).toBase.deliver a v)
    (honest : HonestCone d) (after : AfterProposal (symbols 0).toBase d)
    (depth : worldDepth d ≤ 2) : AuthorPair L s.place d.place := by
  classical
  have before : s ≪ d := by
    obtain ⟨t,ht,z,hz⟩ := after d (mem_cone.mpr (Or.inl rfl)) rfl
    exact (unique t (M.history.time_subset member t ht) z hz) ▸ ht
  have distinct : s.place ≠ d.place := by
    intro same
    obtain ⟨t,ht,z,hz⟩ := after s (mem_cone.mpr (Or.inr before)) same
    have ts := unique t (M.history.time_subset
      (M.history.time_subset member s before) t ht) z hz
    have smaller := worldDepth_lt_of_accessible ht
    rw [ts] at smaller
    exact (Nat.lt_irrefl _ smaller).elim
  refine ⟨distinct,?_⟩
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
    refine ⟨U,hu,W,hw,?_⟩
    intro p pu pw
    apply Classical.byContradiction
    intro outside
    exact noPoint ⟨p,outside,pu,pw⟩
  have lower := DepthTwoQuorumObstruction.lower_of_profile Proto correct (T L) κTop S
    (fun N nt nc ns => environment ▸ standard_of_hits hits nt nc ns)
    (a := a) (b := a) (v := v) (u := u) goodLearner different (fun _ _ _ => trivial)
    hr execution topology correlation unique member delivery honest
    (fun p ps pr => ⟨fun eq => ps ⟨pr,Or.inl eq⟩,fun eq => ps ⟨pr,Or.inr eq⟩⟩)
  omega

omit [Nonempty P] in
/-- Double triple intersections force both authors of an AuthorPair into every
quorum. An author outside the quorum would leave at most one common point. -/
theorem pair_compulsory (L : Semifilter P) (triple : DoubleTripleIntersection L)
    {p q : P} (pair : AuthorPair L p q) {R : Set P} (quorum : R ∈ L.quorums) :
    p ∈ R ∧ q ∈ R := by
  obtain ⟨U,hu,W,hw,within⟩ := pair.2 R quorum
  obtain ⟨x,y,ne,hx,hy⟩ := triple U hu W hw R quorum
  have xp := (within x hx.1 hx.2.1).2
  have yp := (within y hy.1 hy.2.1).2
  rcases xp with rfl | rfl <;> rcases yp with rfl | rfl
  · exact (ne rfl).elim
  · exact ⟨hx.2.2,hy.2.2⟩
  · exact ⟨hy.2.2,hx.2.2⟩
  · exact (ne rfl).elim

/-- Exact necessary depth-two boundary for the protected objective. -/
theorem cap_two_boundary (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) {a v u : V} (goodLearner : a ∈ learners) (different : v ≠ u)
    (realized : SeedProtectedOptimum.RealizableOn (T L) (Environment (V := V) L) learners 2) :
    Hub L ∨ Pair L := by
  classical
  rcases TripleQuorumLower.cap_three_boundary L participants allP learners goodLearner different
    (cap_mono (T L) (Environment L) learners (by decide : 2 ≤ 3) realized) with hub | triple
  · exact Or.inl hub
  apply Or.inr
  obtain ⟨Q,hQ⟩ := L.nonempty
  have fullQuorum : Set.univ ∈ L.quorums := L.upwardClosed hQ (fun _ _ => trivial)
  have targetPair : ∀ q : P, ∃ p, AuthorPair L p q := by
    intro q
    obtain ⟨x,y,ne,_,_⟩ := triple Set.univ fullQuorum Set.univ fullQuorum Set.univ fullQuorum
    have other : ∃ p ∈ (Set.univ : Set P), p ≠ q := by
      by_cases eq : x = q
      · exact ⟨y,trivial,fun same => ne (eq.trans same.symm)⟩
      · exact ⟨x,trivial,eq⟩
    let t : Target (T (V := V) L) := ⟨a,v,Set.univ,fullQuorum,q,trivial,other⟩
    obtain ⟨Proto,correct,_,env,_,targets⟩ := realized
    obtain ⟨M,run,valid,_,_,_,⟨s,_,_,unique⟩,d,hd,del,place,_,honest,after,depth⟩ :=
      targets t goodLearner
    have standard : Environment L M := env ▸ valid
    have pair := author_pair L Proto correct env goodLearner different run
      standard.2.1 standard.2.2 unique hd del honest after depth
    rw [place] at pair
    exact ⟨s.place,pair⟩
  have every : ∀ R ∈ L.quorums, ∀ x : P, x ∈ R := by
    intro R hr x
    obtain ⟨p,pair⟩ := targetPair x
    exact (pair_compulsory L triple pair hr).2
  let q : P := Classical.ofNonempty
  obtain ⟨p,pair⟩ := targetPair q
  obtain ⟨U,hu,W,hw,within⟩ := pair.2 Set.univ fullQuorum
  exact ⟨p,q,pair.1,fun x => (within x (every U hu x) (every W hw x)).2,every⟩

/-- info: 'ModalDistribution.LowerBound.ProtectedDepthTwoLower.cap_two_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_two_boundary

end ModalDistribution.LowerBound.ProtectedDepthTwoLower
