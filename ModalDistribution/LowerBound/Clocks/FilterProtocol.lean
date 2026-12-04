import ModalDistribution.LowerBound.Clocks.EchoWitness

/-! # Attainment of the noncausal environment filter on three participants -/
namespace ModalDistribution.LowerBound.PaddedEcho.Filter
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

abbrev Sig := signature (Fin 2)

def Q : Set (Fin 3) := fun p => p = 0 ∨ p = 1

noncomputable def T : Topology Sig (Fin 3) :=
  HidingClockExclusion.topology Q ⟨0,Or.inl rfl⟩ (1 : Fin 2) (2 : Fin 3)

def κ (N : Nat) : Correlation Sig (Fin 3) := EnvironmentFilter.correlation symbols N

noncomputable def base (l : Fin 2) : Set (Fin 3) := if l = 1 then fun p => p = 2 else Q

theorem principal (l : Fin 2) (U : Set (Fin 3)) : U ∈ (T l).quorums ↔ base l ⊆ U := by
  classical
  simp only [T,HidingClockExclusion.topology,base]
  split <;> split <;> first | rfl | contradiction

 theorem not_shallow (N : Nat) {T' : Topology Sig (Fin 3)} {H : History (Fin 3) Sig.EventType}
    (hr : Rules T' N H) : ¬ EnvironmentFilter.Shallow symbols N H.val := by
  rintro ⟨d,hd,hdepth,l,v,hE⟩
  exact Nat.not_lt_of_ge (delivery_rule hr hd hE).2 hdepth

 theorem diagonal (N : Nat) {M : Model Sig (Fin 3)} (hr : Rules M.learner N M.history)
    (hκ : corrOf symbols M = κ N) (w : World (Fin 3) Sig.EventType)
    (hw : w.time ⪯ M.history.val) (a b : Fin 2)
    (hab : Correlated M symbols.correlationSymb w a b) : a = b := by
  change corrOf symbols M w.place w.time a b at hab
  rw [hκ] at hab
  rcases hab with hab | hs
  · exact hab
  · obtain ⟨d,hd,hdepth,l,v,hE⟩ := hs
    have hsub : w.time ⊆ M.history.val := PreHistory.subset_of_happensBeforeEq
      (fun _ hh => History.subset_of_happensBefore hh) hw
    exact (not_shallow N hr ⟨d,hsub d hd,hdepth,l,v,hE⟩).elim

 theorem stable (N : Nat) : EnvironmentStable T (κ N) N := by
  intro M hT hκ he H hr hseq Live
  let F := run T (κ N) Live H
  intro w hw a b hab
  have hab' := diagonal N hr (run_corr T (κ N) Live H) w hw a b hab
  subst b
  let p : Fin 3 := 0
  have hc : Correlated M symbols.correlationSymb (finalWorld M p) a a := by
    change corrOf symbols M p M.history.val a a
    rw [hκ]
    exact Or.inl rfl
  have hB : base a ∈ (M.learner a).quorums := by
    rw [hT]
    exact (principal a (base a)).mpr (fun _ h => h)
  obtain ⟨q,hq,hqs⟩ := (sat_diamond_pair_iff (M := M) (w := finalWorld M p)
    (l := a) (l' := a) (φ := Formula.seq)).mp
      (he (PreHistory.happensBeforeEq_refl _) hc) (base a) hB (base a) hB
  apply (sat_diamond_pair_iff (M := F) (w := w) (l := a) (l' := a) (φ := Formula.seq)).mpr
  intro U hU W hW
  have hsub : w.time ⊆ H.val := PreHistory.subset_of_happensBeforeEq
    (fun _ hh => History.subset_of_happensBefore hh) hw
  exact ⟨q,⟨(principal a U).mp hU hq.1,(principal a W).mp hW hq.1⟩,
    Params.isSequential_mono hsub ((hseq q).mpr hqs)⟩

abbrev participants : List (Fin 3) := List.finRange 3
abbrev values : List (Fin 2) := List.finRange 2

theorem participants_all (p : Fin 3) : p ∈ participants := List.mem_ofFn.mpr ⟨p,rfl⟩
theorem values_all (v : Fin 2) : v ∈ values := List.mem_ofFn.mpr ⟨v,rfl⟩

noncomputable def protocol (N : Nat) : Protocol Sig (Fin 3) symbols :=
  PaddedEcho.protocol T (κ N) N (stable N) participants participants_all values values_all

 theorem hiding_completion (N : Nat) : (protocol N).HidingCompletion :=
  PaddedEcho.hiding_completion T (κ N) N (stable N) participants participants_all values values_all

 theorem correct (N : Nat) : (protocol N).Correct := by
  apply PaddedEcho.correct T (κ N) N (stable N) participants participants_all values values_all base principal
  intro M hr _ hκ _ a b hc
  exact diagonal N hr hκ (finalWorld M (0 : Fin 3)) (PreHistory.happensBeforeEq_refl _) a b (hc 0)

 theorem empty_env (N : Nat) : EnvOK symbols (run T (κ N) (∅ : Set (Fin 3)) emptyHist) := by
  apply envOK_of_diagonal
  · apply diagonal N
    · intro t ht
      exact (mem_emptyHist t ht).elim
    · exact run_corr T (κ N) ∅ emptyHist
  · intro p s _ hs _ _ _
    exact (mem_emptyHist s hs).elim

 theorem fair_exact (N : Nat) (hN : 3 ≤ N) (v : Fin 2) :
    ∃ M ∈ (protocol N).executions, (protocol N).env M ∧ (protocol N).fair M ∧ HappyCase M (0 : Fin 2) v ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] symbols.deliver (0 : Fin 2) v) ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal symbols d ∧ worldDepth d = N := by
  exact Witness.fair_exact T (κ N) N hN (stable N) participants participants_all values values_all
    (empty_env N) (0 : Fin 3) (1 : Fin 3) (by decide) v (0 : Fin 2)
    ((principal 0 Q).mpr (fun _ hp => hp))

 theorem delivery_depth (N : Nat) {M : Model Sig (Fin 3)} (hr : M ∈ (protocol N).executions)
    {d : World (Fin 3) Sig.EventType} (hd : d ∈ M.history.val) {l v : Fin 2}
    (hdel : ⟪d⟫ ⊨[M] symbols.deliver l v) : N ≤ worldDepth d :=
  (delivery_rule hr hd (ofEvent_iff.mp hdel).1).2

 theorem not_globally_causal (N : Nat) (hN : 2 ≤ N) : ¬ CausallyMonotone symbols (κ N) :=
  EnvironmentFilter.not_causallyMonotone symbols N hN T (a := (0 : Fin 2)) (b := (1 : Fin 2))
    (by change (0 : Fin 2) ≠ 1; decide)

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Filter.correct'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Filter.hiding_completion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_completion

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Filter.fair_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_exact

end ModalDistribution.LowerBound.PaddedEcho.Filter
