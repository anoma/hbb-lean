import ModalDistribution.LowerBound.TopologyOptimum.PairTokenFastProtocol

/-! # Depth two on the full quorum of two participants

Every learner has the whole participant set as its only quorum. The original
standard environment is exactly that at least one participant is sequential,
for every advertised per-learner budget. One protocol serves every protected
learner and every application value at depth two and satisfies the original
fast contracts. Values need not be finite.
-/

namespace ModalDistribution.LowerBound.PairToken.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open TopologyDepth.Synthesis
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [TwoParticipants P]

theorem environment_eq_budget [Nonempty V] (T : Topology (signature V) P)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ p, p ∈ Q) (ls : List V) (B : V → Nat) :
    (protocol T κTop ls).env = HubFast.StandardEnvironmentBudget T κTop B :=
  PairToken.environment_eq_budget T full ls B

theorem good_two (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (ls : List V) (l v : V) (hl : l ∈ ls) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (different : p ≠ q) :
    HubFast.GoodExecution (protocol T κ ls) T κ Q p q l v := by
  let S := singleHist p (.some (⟨.propose,[v]⟩ : Event V))
  let s : W P V := (p,.some ⟨.propose,[v]⟩,.mk [])
  let H := append S q (.some ⟨.deliverSlow,[l,v]⟩)
  let d : W P V := (q,.some ⟨.deliverSlow,[l,v]⟩,S.val)
  have hs : s ∈ S.val := mem_singleHist.mpr rfl
  have hd : d ∈ H.val := append_mem _ _ _
  have seq (k : P) : isSequential k H.val := by
    apply append_sequential_iff.mpr
    intro x y hx hy _ _
    exact Or.inr (Or.inr ((mem_singleHist.mp hx).trans (mem_singleHist.mp hy).symm))
  have opposite : p = other q := (eq_or_other p q).resolve_left different
  have rules : Rules ls H := by
    intro t ht E label
    rcases mem_append.mp ht with rfl | ht
    · refine Or.inr (Or.inr (Or.inl ⟨l,v,rfl,hl,⟨s,hs,rfl⟩,?_,?_⟩))
      · exact ⟨s,hs,opposite,Or.inl ⟨rfl,fun u hu => nomatch hu⟩⟩
      · rintro u ⟨t,ht,token⟩
        obtain rfl : t = s := mem_singleHist.mp ht
        exact (different token.1).elim
    · obtain rfl : t = s := mem_singleHist.mp ht
      exact Or.inl ⟨v,rfl⟩
  let M₀ := PaddedEcho.run T κ ∅ H
  let Proto := protocol T κ ls
  have env : Proto.env M₀ := ⟨rfl,PaddedEcho.run_corr ..,p,seq p⟩
  obtain ⟨M,hM,fair,envM,topology,correlation,live,sub,fresh⟩ :=
    Proto.fair_completion M₀ rules env Q (fun k _ => seq k)
  have hsM := sub s (append_subset _ _ _ s hs)
  have hdM := sub d hd
  have unique {w : W P V} (hw : w ∈ M.history.val) {u : V}
      (label : w.event = .some ⟨.propose,[u]⟩) : w = s ∧ u = v := by
    by_cases old : w ∈ H.val
    · rcases mem_append.mp old with rfl | before
      · cases label
      · obtain rfl : w = s := mem_singleHist.mp before
        exact ⟨rfl,by
          have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj label)).symm
          simp at hs; exact hs⟩
    · exact ((fresh w hw old).2 u label).elim
  have inQ : ∀ t ∈ H.val, t.place ∈ Q := by
    intro t ht
    rcases mem_append.mp ht with rfl | ht
    · exact hq
    · exact (mem_singleHist.mp ht) ▸ hp
  refine ⟨M,hM,envM,fair,topology,correlation.trans env.2.1,live,?_,
    ⟨s,hsM,rfl,rfl,fun w hw u hu => (unique hw hu).1⟩,?_,
    d,hdM,ofEvent_iff.mpr ⟨rfl,hdM⟩,rfl,
    ⟨hq,fun t ht => (mem_singleHist.mp ht) ▸ hp⟩,?_,?_,rfl⟩
  · refine ⟨⟨Q,topology ▸ hQ,fun k hk => (live k _).mpr hk⟩,
      ⟨v,⟨s,hsM,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩,?_⟩,
      d,hdM,(live q _).mpr hq,s,hs,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩
    rintro u ⟨w,hw,hu⟩
    exact (unique hw (ofEvent_iff.mp hu).1).2
  · intro t ht
    by_cases old : t ∈ H.val
    · exact inQ t old
    · exact (fresh t ht old).1
  · intro k
    apply isSequential_of_events_in (H' := H.val) _ (seq k)
    intro t ht _
    rcases mem_cone.mp ht with rfl | before
    · exact hd
    · exact H.time_subset hd t before
  · intro t ht author
    rcases mem_cone.mp ht with rfl | before
    · exact ⟨s,hs,v,rfl⟩
    · obtain rfl : t = s := mem_singleHist.mp before
      exact (different author).elim

theorem within_two (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (ls : List V) (x : Target T) (inLearners : x.learner ∈ ls) :
    ∃ M ∈ (protocol T κ ls).executions,
      (protocol T κ ls).env M ∧ (protocol T κ ls).fair M ∧ Within 2 x M := by
  obtain ⟨p,hp,different⟩ := x.other
  obtain ⟨M,rules,env,fair,_,_,live,happy,⟨s,hs,_,proposal,unique⟩,_,
      d,hd,delivery,author,uses,honest,after,depth⟩ :=
    good_two T κ ls x.learner x.value inLearners x.quorum x.quorum_ok
      p x.deliverer hp x.member different
  exact ⟨M,rules,env,fair,live,happy,⟨s,hs,proposal,unique⟩,
    d,hd,delivery,author,uses,honest,after,Nat.le_of_eq depth⟩

theorem combined_budget [Nonempty V] (T : Topology (signature V) P)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ p, p ∈ Q) (ls : List V) (B : V → Nat) :
    HBB4.Local.CorrectOn (protocol T κTop ls) (fun l => l ∈ ls) ∧
    (protocol T κTop ls).HidingCompletion ∧
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0)
      (protocol T κTop ls) (fun l => l ∈ ls) ∧
    (protocol T κTop ls).env = HubFast.StandardEnvironmentBudget T κTop B ∧
    (∀ M, (protocol T κTop ls).fair M → M ⊨ᵀ ThyLive (base V).liveSymb) ∧
    ∀ x : Target T, x.learner ∈ ls →
      ∃ M ∈ (protocol T κTop ls).executions,
        (protocol T κTop ls).env M ∧ (protocol T κTop ls).fair M ∧ Within 2 x M :=
  ⟨correct T κTop full ls,hidingCompletion T κTop ls,fastGuarantees T κTop full ls,
    environment_eq_budget T full ls B,
    fun _ fair => fair.1,within_two T κTop ls⟩

theorem realizable [Nonempty V] (T : Topology (signature V) P)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ p, p ∈ Q)
    (ls : List V) (allV : ∀ v, v ∈ ls) (B : V → Nat) :
    Realizable (HubFast.StandardEnvironmentBudget T κTop B) (Within (T := T) 2) := by
  obtain ⟨correct,hide,_,env,network,targets⟩ := combined_budget T full ls B
  have all : (fun l : V => l ∈ ls) = (Set.univ : Set V) := by
    funext l
    exact propext ⟨fun _ => trivial,fun _ => allV l⟩
  have correctAll : HBB4.Local.CorrectOn (protocol T κTop ls) Set.univ := all ▸ correct
  refine ⟨protocol T κTop ls,HBB4.Local.correct_of_correctOn_univ correctAll,
    hide,env,network,?_⟩
  intro x
  exact targets x (allV x.learner)

omit [DecidableEq P] [TwoParticipants P] in
theorem realizable_zero_of_pair [Nonempty V] (T : Topology (signature V) P)
    (p q : P) (different : p ≠ q) (covers : ∀ r, r = p ∨ r = q)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ r, r ∈ Q)
    (ls : List V) (allV : ∀ v, v ∈ ls) :
    Realizable (Zero.Environment T κTop) (Within (T := T) 2) := by
  classical
  letI : TwoParticipants P := ⟨p,q,different,covers⟩
  exact realizable T full ls allV (fun _ => 0)

omit [DecidableEq P] [TwoParticipants P] in
theorem exists_fast_zero_of_pair [Nonempty V] (T : Topology (signature V) P)
    (p q : P) (different : p ≠ q) (covers : ∀ r, r = p ∨ r = q)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ r, r ∈ Q)
    (ls : List V) (allV : ∀ v, v ∈ ls) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Zero.Environment T κTop ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto Set.univ ∧
      ∀ x : Target T, ∃ M ∈ Proto.executions,
        Proto.env M ∧ Proto.fair M ∧ Within 2 x M := by
  classical
  letI : TwoParticipants P := ⟨p,q,different,covers⟩
  obtain ⟨correct,hide,fast,env,network,targets⟩ := combined_budget T full ls (fun _ => 0)
  have all : (fun l : V => l ∈ ls) = (Set.univ : Set V) := by
    funext l
    exact propext ⟨fun _ => trivial,fun _ => allV l⟩
  exact ⟨protocol T κTop ls,HBB4.Local.correct_of_correctOn_univ (all ▸ correct),
    hide,env,network,all ▸ fast,fun x => targets x (allV x.learner)⟩

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.combined_budget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combined_budget

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.realizable_zero_of_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable_zero_of_pair

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.exists_fast_zero_of_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fast_zero_of_pair

end ModalDistribution.LowerBound.PairToken.Fast
