import ModalDistribution.LowerBound.Clocks.EchoWitness

/-! # A hiding-completable protocol attaining the causal clock threshold -/

namespace ModalDistribution.LowerBound.PaddedEcho.Clock

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open scoped Formula PreHistory
open HidingClockExclusion.Finite (Sig T Q κ symbols)

abbrev participants : List (Fin 4) := List.finRange 4
abbrev values : List (Fin 2) := List.finRange 2

theorem participants_all (p : Fin 4) : p ∈ participants := List.mem_ofFn.mpr ⟨p,rfl⟩
theorem values_all (v : Fin 2) : v ∈ values := List.mem_ofFn.mpr ⟨v,rfl⟩

noncomputable def base (l : Fin 2) : Set (Fin 4) := if l = 1 then fun p => p = 2 else Q

theorem principal (l : Fin 2) (U : Set (Fin 4)) : U ∈ (T l).quorums ↔ base l ⊆ U := by
  classical
  simp only [T,HidingClockExclusion.topology,base]
  split <;> split <;> first | rfl | contradiction

 theorem not_shallow (N : Nat) {H : History (Fin 4) Sig.EventType} (hr : Rules T N H) :
    ¬ HidingClock.Shallow symbols N (0 : Fin 2) H.val := by
  rintro ⟨d,hd,hdepth,v,hE⟩
  exact Nat.not_lt_of_ge (delivery_rule hr hd hE).2 hdepth

 theorem stable (N : Nat) : EnvironmentStable T (κ N) N := by
  intro M hT hκ he H hr hseq Live
  let F := run T (κ N) Live H
  have mainCorr : Correlated M symbols.correlationSymb (finalWorld M (0 : Fin 4))
      (0 : Fin 2) (0 : Fin 2) := by
    change corrOf symbols M _ _ _ _
    rw [hκ]
    exact Or.inl ⟨rfl,rfl⟩
  have hQ0 : Q ∈ (M.learner (0 : Fin 2)).quorums := by
    rw [hT]
    exact (principal 0 Q).mpr (fun _ hp => hp)
  obtain ⟨q,hq,hqs⟩ := (sat_diamond_pair_iff (M := M)
    (w := finalWorld M (0 : Fin 4)) (l := (0 : Fin 2)) (l' := (0 : Fin 2))
    (φ := Formula.seq)).mp (he (PreHistory.happensBeforeEq_refl _) mainCorr) Q hQ0 Q hQ0
  intro w hw a b hab
  have hab' : κ N w.place w.time a b := by
    change corrOf symbols (run T (κ N) Live H) w.place w.time a b at hab
    rwa [run_corr] at hab
  have hsub : w.time ⊆ H.val := PreHistory.subset_of_happensBeforeEq
    (fun _ hh => History.subset_of_happensBefore hh) hw
  change Sat.check F (fun p => isSequential (Event := Sig.EventType) p w.time) [a,b] Set.univ
  intro U hU W hW
  rcases hab' with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hK⟩
  · have hU' := (principal 0 U).mp hU
    have hW' := (principal 0 W).mp hW
    exact ⟨q,⟨⟨trivial,hU' hq.1⟩,hW' hq.1⟩,
      Params.isSequential_mono hsub ((hseq q).mpr hqs)⟩
  · have hn : ¬ HidingClock.Shallow symbols N (0 : Fin 2) w.time := by
      rintro ⟨d,hd,hdepth,v,hE⟩
      exact not_shallow N hr ⟨d,hsub d hd,hdepth,v,hE⟩
    have hh : isHereditarilyTransitive w.time := by
      rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with h | h
      · exact H.hered.desc h
      · rw [h]; exact H.hered
    have hs := (HidingClock.k_iff_sequential_of_not_shallow symbols N (0 : Fin 2)
      (2 : Fin 4) (3 : Fin 4) hh hn).mp hK
    have hU' := (principal 1 U).mp hU
    have hW' := (principal 1 W).mp hW
    exact ⟨(2 : Fin 4),⟨⟨trivial,hU' rfl⟩,hW' rfl⟩,hs⟩

noncomputable def protocol (N : Nat) : Protocol Sig (Fin 4) symbols :=
  PaddedEcho.protocol T (κ N) N (stable N) participants participants_all values values_all

 theorem hiding_completion (N : Nat) : (protocol N).HidingCompletion :=
  PaddedEcho.hiding_completion T (κ N) N (stable N) participants participants_all values values_all

 theorem correct (N : Nat) : (protocol N).Correct := by
  apply PaddedEcho.correct T (κ N) N (stable N) participants participants_all values values_all base principal
  intro M _ _ hκ _ a b hc
  let p : Fin 4 := 0
  have h : κ N p M.history.val a b := by
    have hc' := hc p
    change corrOf symbols M p M.history.val a b at hc'
    exact hκ ▸ hc'
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb,_⟩
  · exact ha.trans hb.symm
  · exact ha.trans hb.symm

 theorem delivery_depth (N : Nat) {M : Model Sig (Fin 4)} (hr : M ∈ (protocol N).executions)
    {d : World (Fin 4) Sig.EventType} (hd : d ∈ M.history.val) {l v : Fin 2}
    (hdel : ⟪d⟫ ⊨[M] symbols.deliver l v) : N ≤ worldDepth d :=
  (delivery_rule hr hd (ofEvent_iff.mp hdel).1).2

 theorem empty_env (N : Nat) : EnvOK symbols (run T (κ N) (∅ : Set (Fin 4)) emptyHist) := by
  apply envOK_of_diagonal
  · intro w _ a b hab
    change corrOf symbols (run T (κ N) ∅ emptyHist) w.place w.time a b at hab
    rw [run_corr] at hab
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb,_⟩
    · exact ha.trans hb.symm
    · exact ha.trans hb.symm
  · intro p s _ hs _ _ _
    exact (mem_emptyHist s hs).elim

 theorem fair_exact (N : Nat) (hN : 3 ≤ N) (v : Fin 2) :
    ∃ M ∈ (protocol N).executions, (protocol N).env M ∧ (protocol N).fair M ∧ HappyCase M (0 : Fin 2) v ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] symbols.deliver (0 : Fin 2) v) ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal symbols d ∧ worldDepth d = N := by
  exact Witness.fair_exact T (κ N) N hN (stable N) participants participants_all values values_all
    (empty_env N) (0 : Fin 4) (1 : Fin 4) (by decide) v (0 : Fin 2)
    ((principal 0 Q).mpr (fun _ hp => hp))

/-- Positive budgets do not bound how large the hiding clock can be. -/
theorem attainable (B N : Nat) (_hB : 1 ≤ B) (hN : 3 ≤ N) :
    ∃ Proto : Protocol Sig (Fin 4) symbols, Proto.Correct ∧ Proto.HidingCompletion ∧
      (∀ M, M.learner = T → corrOf symbols M = κ N → EnvOK symbols M →
        Coherent symbols M → DepthLE symbols M B → Proto.env M) ∧
      (∀ v : Fin 2, ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ HappyCase M (0 : Fin 2) v ∧
        ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] symbols.deliver (0 : Fin 2) v) ∧
          UsesOnly Q d ∧ HonestCone d ∧ AfterProposal symbols d ∧ worldDepth d = N) := by
  exact ⟨protocol N,correct N,hiding_completion N,
    fun _ hT hκ he _ _ => ⟨hT,hκ,he⟩,fair_exact N hN⟩

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Clock.correct'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Clock.hiding_completion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_completion

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Clock.fair_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_exact

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Clock.attainable'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attainable

end ModalDistribution.LowerBound.PaddedEcho.Clock
