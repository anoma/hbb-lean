import ModalDistribution.LowerBound.TopologyOptimum.HubFastWitness

/-! # Exact standard environments and genuine fast runs on the star

The standard environment is unchanged: the topology and correlation are fixed,
and the original HBB4C environment assumptions hold. For constant total
correlation, every advertised nonnegative budget yields the same environment.
-/

namespace ModalDistribution.LowerBound.HubFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def StandardEnvironment (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : Nat) (M : Model (signature V) P) : Prop :=
  HBB4.Env (symbols B) M ∧ M.learner = T ∧ corrOf (base V) M = κ

def StandardEnvironmentBudget (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (M : Model (signature V) P) : Prop :=
  HBB4.Env { symbols 0 with depthBound := B } M ∧ M.learner = T ∧ corrOf (base V) M = κ

theorem standard_environment_eq_budget (T : Topology (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    {a b : V} {U W : Set P} (hU : U ∈ (T a).quorums) (hW : W ∈ (T b).quorums)
    (only : ∀ p, p ∈ U → p ∈ W → p = hub) (B : V → Nat)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V) :
    (protocol T κTop hub ps allP ls).env = StandardEnvironmentBudget T κTop B := by
  funext M
  apply propext
  constructor
  · intro he
    have hE : EnvOK (base V) M :=
      (TopologyDepth.env_equiv T κTop hub every hU hW only (fun _ _ => trivial) he.1 he.2.1).mp he
    have h0 := HBB4.Local.ThreeAcceptors.env_of_envOK hE he.2.1
    refine ⟨HBB4.env_of_budget { symbols 0 with depthBound := B } (B := 0)
      (fun a => Nat.zero_le (B a)) M hE
      ⟨h0.1.correlationSymm,h0.1.correlationTrans,h0.1.correlationPast,h0.2⟩ ?_,he.1,he.2.1⟩
    intro l
    exact Nat.le_of_eq (HBB4.Local.ThreeAcceptors.maxDepth_zero he.2.1 l)
  · intro he
    exact (TopologyDepth.env_equiv T κTop hub every hU hW only (fun _ _ => trivial)
      he.2.1 he.2.2).mpr he.1.1.correlationSeq

theorem standard_environment_eq (T : Topology (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    {a b : V} {U W : Set P} (hU : U ∈ (T a).quorums) (hW : W ∈ (T b).quorums)
    (only : ∀ p, p ∈ U → p ∈ W → p = hub) (B : Nat)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V) :
    (protocol T κTop hub ps allP ls).env = StandardEnvironment T κTop B := by
  funext M
  apply propext
  constructor
  · intro he
    have hE : EnvOK (base V) M :=
      (TopologyDepth.env_equiv T κTop hub every hU hW only (fun _ _ => trivial) he.1 he.2.1).mp he
    have h0 := HBB4.Local.ThreeAcceptors.env_of_envOK hE he.2.1
    refine ⟨HBB4.env_of_budget (symbols B) (B := 0) (fun _ => Nat.zero_le _) M hE
      ⟨h0.1.correlationSymm,h0.1.correlationTrans,h0.1.correlationPast,h0.2⟩ ?_,he.1,he.2.1⟩
    intro l
    exact Nat.le_of_eq (HBB4.Local.ThreeAcceptors.maxDepth_zero he.2.1 l)
  · intro he
    exact (TopologyDepth.env_equiv T κTop hub every hU hW only (fun _ _ => trivial)
      he.2.1 he.2.2).mpr he.1.1.correlationSeq

namespace Star

abbrev Participant := Fin 3

def T : Topology (signature V) Participant := fun _ => {
  quorums := fun Q => 0 ∈ Q ∧ (1 ∈ Q ∨ 2 ∈ Q)
  nonempty := ⟨Set.univ,trivial,Or.inl trivial⟩
  upwardClosed := fun {_ _} h hs => ⟨hs h.1,h.2.elim (fun x => Or.inl (hs x)) (fun x => Or.inr (hs x))⟩
  pairwiseInter := fun {_ _} h k => ⟨0,h.1,k.1⟩ }

abbrev ps : List Participant := List.finRange 3
theorem allP (p : Participant) : p ∈ ps := List.mem_ofFn.mpr ⟨p,rfl⟩

abbrev broadcast (ls : List V) := protocol T κTop 0 ps allP ls

theorem environment_eq_budget [Nonempty V] (ls : List V) (B : V → Nat) :
    (broadcast ls).env = StandardEnvironmentBudget T κTop B := by
  let a : V := Classical.ofNonempty
  apply standard_environment_eq_budget T 0 (fun _ _ h => h.1)
    (a := a) (b := a) (U := fun p => p = 0 ∨ p = 1) (W := fun p => p = 0 ∨ p = 2)
    ⟨Or.inl rfl,Or.inl (Or.inr rfl)⟩ ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩ _ B ps allP ls
  intro p h g
  rcases h with h | h
  · exact h
  · rcases g with g | g
    · exact g
    · exact (by decide : (1 : Participant) ≠ 2) (h.symm.trans g) |>.elim

theorem environment_eq [Nonempty V] (ls : List V) (B : Nat) :
    (broadcast ls).env = StandardEnvironment T κTop B := by
  let a : V := Classical.ofNonempty
  apply standard_environment_eq T 0 (fun _ _ h => h.1)
    (a := a) (b := a) (U := fun p => p = 0 ∨ p = 1) (W := fun p => p = 0 ∨ p = 2)
    ⟨Or.inl rfl,Or.inl (Or.inr rfl)⟩ ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩ _ B ps allP ls
  intro p h g
  rcases h with h | h
  · exact h
  · rcases g with g | g
    · exact g
    · exact (by decide : (1 : Participant) ≠ 2) (h.symm.trans g) |>.elim

theorem exact (ls : List V) (l v : V) (hl : l ∈ ls)
    (Q : Set Participant) (hQ : Q ∈ (T l).quorums) (q : Participant) (hq : q ∈ Q) :
    ∃ p ∈ Q, p ≠ q ∧ GoodExecution (broadcast ls) T κTop Q p q l v := by
  by_cases h : q = 0
  · rcases hQ.2 with h1 | h2
    · exact quorum_two T κTop 0 (fun _ _ h => h.1) ps allP ls l v hl Q hQ q 1 hq h1
        (h ▸ (by decide : (1 : Participant) ≠ 0))
    · exact quorum_two T κTop 0 (fun _ _ h => h.1) ps allP ls l v hl Q hQ q 2 hq h2
        (h ▸ (by decide : (2 : Participant) ≠ 0))
  · exact quorum_two T κTop 0 (fun _ _ h => h.1) ps allP ls l v hl Q hQ q 0 hq hQ.1 (Ne.symm h)

theorem combined [Nonempty V] (ls : List V) (B : Nat) :
    HBB4.Local.CorrectOn (broadcast ls) (fun l => l ∈ ls) ∧
    (broadcast ls).HidingCompletion ∧
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) (broadcast ls) (fun l => l ∈ ls) ∧
    (broadcast ls).env = StandardEnvironment T κTop B ∧
    (∀ M, (broadcast ls).fair M → M ⊨ᵀ ThyLive (base V).liveSymb) ∧
    ∀ x : TopologyDepth.Synthesis.Target T, x.learner ∈ ls →
      ∃ M ∈ (broadcast ls).executions, StandardEnvironment T κTop B M ∧
        (broadcast ls).fair M ∧ TopologyDepth.Synthesis.Within 2 x M := by
  obtain ⟨hc,hh,hf,hn,hgood⟩ := HubFast.combined T κTop 0 (fun _ _ h => h.1) ps allP ls
  refine ⟨hc,hh,hf,environment_eq ls B,hn,?_⟩
  intro x hx
  obtain ⟨M,hm,he,hfair,hx⟩ := hgood x hx
  exact ⟨M,hm,environment_eq ls B ▸ he,hfair,hx⟩

theorem combined_budget [Nonempty V] (ls : List V) (B : V → Nat) :
    HBB4.Local.CorrectOn (broadcast ls) (fun l => l ∈ ls) ∧
    (broadcast ls).HidingCompletion ∧
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) (broadcast ls) (fun l => l ∈ ls) ∧
    (broadcast ls).env = StandardEnvironmentBudget T κTop B ∧
    (∀ M, (broadcast ls).fair M → M ⊨ᵀ ThyLive (base V).liveSymb) ∧
    ∀ x : TopologyDepth.Synthesis.Target T, x.learner ∈ ls →
      ∃ M ∈ (broadcast ls).executions, StandardEnvironmentBudget T κTop B M ∧
        (broadcast ls).fair M ∧ TopologyDepth.Synthesis.Within 2 x M := by
  obtain ⟨hc,hh,hf,hn,hgood⟩ := HubFast.combined T κTop 0 (fun _ _ h => h.1) ps allP ls
  refine ⟨hc,hh,hf,environment_eq_budget ls B,hn,?_⟩
  intro x hx
  obtain ⟨M,hm,he,hfair,hx⟩ := hgood x hx
  exact ⟨M,hm,environment_eq_budget ls B ▸ he,hfair,hx⟩

/-- Fast liveness has actual antecedents and actual deliveries. This is the same
protocol used for the depth-two slow witnesses. -/
theorem actual_fast (ls : List V) (l v : V) (hl : l ∈ ls) :
    ∃ M ∈ (broadcast ls).executions, (broadcast ls).env M ∧ (broadcast ls).fair M ∧
      (∀ p, IsLive (base V) M p M.history.val) ∧ UniqueOccurrence M (symbols 0).propose ∧
      Occurs M ((symbols 0).propose v) ∧
      (∀ a ∈ ls, ∀ p, OccursAt M p ((symbols 0).deliverFast a v)) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverSlow l v) ∧
        HonestCone d ∧ AfterProposal (base V) d ∧ worldDepth d = 2 := by
  obtain ⟨M,hm,he,hf,_,_,live,happy,_,_,d,hd,hD,_,_,hh,ha,depth⟩ :=
    good_two T κTop 0 ps allP ls l v hl Set.univ ⟨trivial,Or.inl trivial⟩
      0 1 trivial trivial (by decide) (Or.inl rfl)
  have hAll : ∀ p, IsLive (base V) M p M.history.val := fun p => (live p _).mpr trivial
  obtain ⟨w,hw,_,s,hs,hS⟩ := happy.2.2
  have proposed : Occurs M ((symbols 0).propose v) := ⟨s,M.history.time_subset hw s hs,hS⟩
  exact ⟨M,hm,he,hf,hAll,happy.2.1,proposed,
    fun a ha p => fast_happy hm hf hAll ha happy.2.1 proposed p,d,hd,hD,hh,ha,depth⟩

theorem realizable [Nonempty V] (ls : List V) (allV : ∀ v, v ∈ ls) (B : Nat) :
    TopologyDepth.Synthesis.Realizable (StandardEnvironment (T (V := V)) κTop B)
      (TopologyDepth.Synthesis.Within (T := T (V := V)) 2) := by
  obtain ⟨hc,hh,_,he,hn,hgood⟩ := combined ls B
  have all : (fun l : V => l ∈ ls) = (Set.univ : Set V) := by
    funext l
    exact propext ⟨fun _ => trivial,fun _ => allV l⟩
  have hc' : HBB4.Local.CorrectOn (broadcast ls) Set.univ := all ▸ hc
  refine ⟨broadcast ls,HBB4.Local.correct_of_correctOn_univ hc',hh,he,hn,?_⟩
  intro x
  obtain ⟨M,hm,he',hf,hx⟩ := hgood x (allV x.learner)
  exact ⟨M,hm,he.symm ▸ he',hf,hx⟩

/-- With all learners protected, this is the original slow-only minimax optimum,
attained by the explicit fast-enabled protocol above. -/
theorem optimum_two [Nonempty V] (ls : List V) (allV : ∀ v, v ∈ ls) (B : Nat) :
    TopologyDepth.Synthesis.first (StandardEnvironment (T (V := V)) κTop B) T 4 = some 2 := by
  let a : V := Classical.ofNonempty
  have upper := realizable ls allV B
  have four : TopologyDepth.Synthesis.Realizable (StandardEnvironment (T (V := V)) κTop B)
      (TopologyDepth.Synthesis.Within (T := T (V := V)) 4) := by
    obtain ⟨Proto,hc,hh,he,hn,hgood⟩ := upper
    refine ⟨Proto,hc,hh,he,hn,?_⟩
    intro x
    obtain ⟨M,hm,he',hf,live,happy,unique,d,hd,hD,hq,ho,hhon,ha,depth⟩ := hgood x
    exact ⟨M,hm,he',hf,live,happy,unique,d,hd,hD,hq,ho,hhon,ha,by omega⟩
  obtain ⟨n,eq,_,yes,minimal⟩ := TopologyDepth.Synthesis.first_spec T κTop
    (StandardEnvironment T κTop B) (fun _ he => he.2) 4 four
  have up := minimal 2 upper
  let x : TopologyDepth.Synthesis.Target (T (V := V)) :=
    ⟨a,a,Set.univ,⟨trivial,Or.inl trivial⟩,1,trivial,⟨0,trivial,by decide⟩⟩
  obtain ⟨_,_,_,_,_,hgood⟩ := yes
  obtain ⟨_,_,_,_,_,_,_,d,_,_,_,_,_,ha,depth⟩ := hgood x
  have low := Nat.le_trans (TopologyDepth.after_lower ha) depth
  have same : n = 2 := by omega
  rwa [same] at eq

/-- info: 'ModalDistribution.LowerBound.HubFast.Star.combined_budget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combined_budget

/-- info: 'ModalDistribution.LowerBound.HubFast.Star.actual_fast' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_fast

/-- info: 'ModalDistribution.LowerBound.HubFast.Star.optimum_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_two

end Star

end ModalDistribution.LowerBound.HubFast
