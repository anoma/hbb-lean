import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledRecovery

/-! # A proposal-sensitive example with infinitely many possible input values

Every pair of natural-number learners is correlated until a proposal of zero
appears in the observer's past. Afterwards only equal learners correlate.
The protected learners are zero and one, with advertised budgets one and two;
the budget assignment over the full value type has no finite upper bound.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.NaturalExample

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Concrete (GoodCase)
open scoped Formula PreHistory

abbrev P := Fin 2
abbrev S := signature Nat
abbrev σ := (symbols (V := Nat) 0).toBase
abbrev W := World P S.EventType
abbrev Past := PreHistory P S.EventType

def T : Topology S P := fun _ => HidingClockExclusion.principal Set.univ ⟨0,trivial⟩
def marker : MaybeEvent S.EventType := .some ⟨.propose,[(0 : Nat)]⟩
def SeenZero (h : Past) : Prop := ∃ w ∈ h, w.event = marker
def κ : Correlation S P := fun _ h a b => a = b ∨ ¬ SeenZero h
def B (a : Nat) := a+1
abbrev pool : List Nat := [0,1]

private theorem corr {M : Model S P} (hk : corrOf σ M = κ) (w : W) (a b : Nat) :
    Correlated M σ.correlationSymb w a b ↔ a = b ∨ ¬ SeenZero w.time := by
  change corrOf σ M _ _ _ _ ↔ _
  rw [hk]
  rfl

theorem invariant : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ := by
  intro p h
  let f := FrozenRecovery.Concrete.DeliveryInvariant.recode (V := Nat)
  have same : SeenZero (HistoryRelabel.history f h) ↔ SeenZero h := by
    constructor
    · rintro ⟨w,hw,hE⟩
      obtain ⟨u,hu,rfl⟩ := (HistoryRelabel.mem_iff f h w).mp hw
      exact ⟨u,hu,FrozenRecovery.Concrete.DeliveryInvariant.recode_injective
        (show f u.event = f marker from hE)⟩
    · rintro ⟨w,hw,hE⟩
      exact ⟨_,HistoryRelabel.mem_map f hw,congrArg f hE⟩
  funext a b
  exact propext (or_congr Iff.rfl (not_congr same))

theorem tick : Local.Hiding.TickInvariant κ := by
  intro p H ps
  have same : SeenZero (ObservationClosure.layer H ps).val ↔ SeenZero H.val := by
    constructor
    · rintro ⟨w,hw,hE⟩
      rcases ObservationClosure.mem_layer.mp hw with ⟨q,_,rfl⟩ | hold
      · cases hE
      · exact ⟨w,hold,hE⟩
    · rintro ⟨w,hw,hE⟩
      exact ⟨w,ObservationClosure.subset_layer H ps w hw,hE⟩
  funext a b
  exact propext (or_congr Iff.rfl (not_congr same))

theorem not_exposure : ¬ FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ := by
  intro exp
  let H := singleHist (0 : P) marker
  let J : History P S.EventType := emptyHist
  have same := exp 0 J.val H.val (fun q => iff_of_true (Ctx.isSequential_empty q)
    (Ctx.isSequential_single q (0 : P) marker))
  have edge : κ 0 J.val (0 : Nat) (1 : Nat) := Or.inr (fun ⟨_,hm,_⟩ => List.not_mem_nil hm)
  rw [same] at edge
  rcases edge with hx | hx
  · contradiction
  · exact hx ⟨_,mem_singleHist.mpr rfl,rfl⟩

private theorem depth {M : Model S P} (hk : corrOf σ M = κ) : DepthLE σ M 1 := by
  intro a
  obtain ⟨ws,_,_,distinct⟩ := maxDepth_attained M (Correlated M σ.correlationSymb) a
  apply Classical.byContradiction
  intro hn
  let n := maxDepth M (Correlated M σ.correlationSymb) a
  let i : Fin (n+1) := ⟨0,by omega⟩
  let j : Fin (n+1) := ⟨1,by dsimp [n]; omega⟩
  let k : Fin (n+1) := ⟨2,by dsimp [n]; omega⟩
  have same (s t : Fin (n+1)) (hh : SeenZero (ws s).time ↔ SeenZero (ws t).time) :
      correlationRow (Correlated M σ.correlationSymb) a (ws s) =
      correlationRow (Correlated M σ.correlationSymb) a (ws t) := by
    funext b
    exact propext ((corr hk _ _ _).trans ((or_congr Iff.rfl (not_congr hh)).trans (corr hk _ _ _).symm))
  have two (A B C : Prop) : (A ↔ B) ∨ (A ↔ C) ∨ (B ↔ C) := by
    by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA,hB,hC]
  rcases two (SeenZero (ws i).time) (SeenZero (ws j).time) (SeenZero (ws k).time) with h | h | h
  · exact distinct i j (by change 0 < 1; decide) (same i j h)
  · exact distinct i k (by change 0 < 2; decide) (same i k h)
  · exact distinct j k (by change 1 < 2; decide) (same j k h)

private theorem environment {M : Model S P} (ht : M.learner = T) (hk : corrOf σ M = κ)
    (seq : ∃ q, isSequential q M.history.val) :
    Env {symbols 0 with depthBound := B} M := by
  obtain ⟨q,hq⟩ := seq
  have mono : ThyHBB4.CausalMonotonicity M σ := by
    intro w hw a b hab u hu
    apply (corr hk _ _ _).mpr
    rcases (corr hk _ _ _).mp hab with ha | hm
    · exact Or.inl ha
    · exact Or.inr (fun ⟨t,ht,he⟩ => hm ⟨t,accessible_trans hw ht hu,he⟩)
  apply env_of_budget { symbols 0 with depthBound := B } (B := 1)
    (fun a => Nat.succ_le_succ (Nat.zero_le a)) M _ _ (depth hk)
  · intro w hw a b _
    apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
    intro U hU R hR
    rw [ht] at hU hR
    exact ⟨q,⟨hU q trivial,hR q trivial⟩,isSequential_of_possible hw hq⟩
  · refine ⟨?_,?_,?_,mono⟩
    · intro w _ a b edge
      exact (corr hk _ _ _).mpr (((corr hk _ _ _).mp edge).imp_left Eq.symm)
    · intro w _ a b c x y
      rcases (corr hk _ _ _).mp x with rfl | hm
      · exact y
      · exact (corr hk _ _ _).mpr (Or.inr hm)
    · intro w hw a b edge u hu _
      exact mono hw edge hu

theorem stable : HeterogeneousRecovery.Concrete.LocalEnvStable T κ B := by
  intro M he hT hk Live H _ keep
  have edge := (corr hk (finalWorld M 0) 0 0).mpr (Or.inl rfl)
  have hq : Set.univ ∈ (M.learner (0 : Nat)).quorums := by rw [hT]; exact fun _ _ => trivial
  obtain ⟨q,_,seq⟩ := (sat_diamond_pair_iff M (finalWorld M 0) (0 : Nat) (0 : Nat) Formula.seq).mp
    (he.1.correlationSeq (PreHistory.happensBeforeEq_refl _) edge) _ hq _ hq
  exact environment rfl (PaddedEcho.run_corr ..) ⟨q,keep q seq⟩

theorem seed : ∃ M, Run.Environment B T κ 0 M := by
  let M := PaddedEcho.run T κ ∅ emptyHist
  exact ⟨M,environment rfl (PaddedEcho.run_corr ..) ⟨0,Ctx.isSequential_empty _⟩,
    rfl,PaddedEcho.run_corr ..⟩

/-- One invariant, genuinely label-sensitive instance exercises all-natural
inputs, finite targets, different budgets, the exact raw environment, hiding,
full communication and the original fast-path interface simultaneously. -/
theorem all_inputs :
    ∃ Proto : Protocol S P σ, Local.CorrectOn Proto (FrozenRecovery.Pooled.pool pool) ∧
      FastGuarantees Proto (FrozenRecovery.Pooled.pool pool) ∧ Proto.HidingCompletion ∧
      Proto.env = Run.Environment B T κ 0 ∧ (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ v : Nat, GoodCase (r := 0) Proto T κ Set.univ 1 0 v ∧
        GoodCase (r := 1) Proto T κ Set.univ 1 1 v := by
  obtain ⟨proto,hc,hf,hh,he,hl,hgood⟩ := Run.exists_protocol_of_deliveryInvariant
    T κ B (List.finRange 2) (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩) pool invariant stable tick seed
  exact ⟨proto,hc,hf,hh,he,hl,fun v =>
    ⟨hgood 0 (by decide) v Set.univ (fun _ _ => trivial) 0 1 trivial trivial (by decide),
      hgood 1 (by decide) v Set.univ (fun _ _ => trivial) 0 1 trivial trivial (by decide)⟩⟩

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.NaturalExample.all_inputs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_inputs

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.NaturalExample
