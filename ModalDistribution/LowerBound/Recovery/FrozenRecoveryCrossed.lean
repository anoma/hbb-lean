import ModalDistribution.LowerBound.Recovery.FrozenRecoveryEnvironment

/-! # Depth four with a strictly changing correlation row on the repaired crossed fuses -/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Crossed

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open CrossedFuseHiding.Participant
open CrossedFuseStable (P Learner T κ Q)
open CrossedFuseStable.Learner
open scoped Formula PreHistory

private abbrev H := History P (signature Learner).EventType
private abbrev W := World P (signature Learner).EventType
private abbrev voters : List P := [x,y]
private abbrev main (v : Learner) := Witness.history voters x y c v 0
private abbrev prop (v : Learner) := Witness.proposal voters x c v

private def n₀ : W := (f1,†,.mk [])
private def n₁ (v : Learner) : W := (f1,†,(singleHist x (.some ⟨.propose,[v]⟩)).val)
private def start (v : Learner) : H := unionHist (main v)
  (unionHist (singleHist f1 †) (append (singleHist x (.some ⟨.propose,[v]⟩)) f1 †))

private theorem prop_mem (v : Learner) : prop v ∈ (main v).val :=
  append_subset _ _ _ _ (Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]))

private theorem mem_start {v : Learner} {w : W} :
    w ∈ (start v).val ↔ w ∈ (main v).val ∨ w = n₀ ∨ w = n₁ v := by
  change w ∈ (unionHist _ (unionHist _ (append _ _ _))).val ↔ _
  rw [mem_unionHist,mem_unionHist,mem_singleHist,mem_append,mem_singleHist]
  refine ⟨?_,?_⟩
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (h ▸ prop_mem v)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

private theorem has_fork {v : Learner} {h : PreHistory P (signature Learner).EventType}
    (ha : n₀ ∈ h) (hb : n₁ v ∈ h) : ¬ isSequential f1 h := by
  intro seq
  rcases seq _ _ ha hb rfl rfl with h | h | h
  · have bad : f1 = x := congrArg World.place (mem_singleHist.mp h)
    contradiction
  · exact List.not_mem_nil h
  · have bad := congrArg (fun w : W => w.time.toList.length) h
    exact (by decide : (0 : Nat) ≠ 1) bad

/-- With precisely the central quorum live, a unique proposal world and one
realized change of its central row, frozen-row recovery delivers at four.
The all-sequential-participant echo condition never holds at any possible
observer in this execution. -/
theorem exact_one_change (v : Learner) :
    ∃ M ∈ fastProtocol.executions, fastProtocol.env M ∧ fastProtocol.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h ↔ p ∈ Q) ∧ PaddedEcho.HappyCase M c v ∧
      ThyHBB4.maxDepth M (Correlated M (symbols 0).correlationSymb) c = 1 ∧
      (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      (∀ (w : W), w.time ⪯ M.history.val → ∀ u, ¬ (⟪w⟫ ⊨[M] (symbols 0).seqEchoes u)) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverSlow c v) ∧ d.place = y ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols 0).toBase d ∧ worldDepth d = 4 := by
  let M₀ := PaddedEcho.run T κ ∅ (start v)
  let s := prop v
  let d := Witness.delivery voters x y c v 0
  have hk := PaddedEcho.run_corr T κ (∅ : Set P) (start v)
  have hQ : Q ∈ (T c).quorums := fun _ h => h
  have hps (p : P) : p ∈ voters ↔ p ∈ Q := Iff.rfl
  have hex : M₀ ∈ fastProtocol.executions := by
    intro w hw
    rcases mem_start.mp hw with ho | rfl | rfl
    · change Allowed (finiteCode values allV) T (corrOf (symbols 0).toBase M₀) 0 w
      rw [show corrOf (symbols 0).toBase M₀ = κ from hk]
      exact HeterogeneousRecovery.Concrete.allowed voters x y c v 0 ((finiteCode values allV).uniform 0)
        (Nat.le_refl 0) hps hQ ho
    · exact Or.inl rfl
    · exact Or.inl rfl
  have keep (p : P) (hn : p ≠ f1) : isSequential p M₀.history.val := by
    apply isSequential_of_events_in (H' := (main v).val) ?_ (Witness.sequential voters x y c v 0 p)
    intro w hw hwp
    rcases mem_start.mp hw with ho | rfl | rfl
    · exact ho
    · exact (hn hwp.symm).elim
    · exact (hn hwp.symm).elim
  have ha : CrossedFuseStable.Allowed M₀.history.val := ⟨keep _ (by decide),keep _ (by decide),
    keep _ (by decide),keep _ (by decide),Or.inr (keep _ (by decide))⟩
  have he : fastProtocol.env M₀ := ⟨env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) M₀
    (CrossedFuseStable.env_of_allowed rfl hk ha) (CrossedFuseStable.coherent hk)
    (CrossedFuseStable.depth_one hk ha),rfl,hk⟩
  obtain ⟨M,hM,hfair,henv,hT,hκ',hLive,hsub,hnew⟩ :=
    fastProtocol.fair_completion M₀ hex he Q (by
      intro p hp
      apply keep
      intro heq
      subst p
      exact (by decide : f1 ∉ CrossedFuseStable.base c) hp)
  have hκ := hκ'.trans hk
  have old {w : W} (hw : w ∈ (main v).val) : w ∈ M₀.history.val := mem_start.mpr (Or.inl hw)
  have hs := hsub _ (old (prop_mem v))
  have hd := hsub _ (old (show d ∈ (main v).val from append_mem _ _ _))
  have unique {w : W} (hw : w ∈ M.history.val) {u : Learner}
      (he : w.event = .some ⟨.propose,[u]⟩) : w = s ∧ u = v := by
    by_cases hold : w ∈ M₀.history.val
    · rcases mem_start.mp hold with ho | rfl | rfl
      · exact Witness.proposal_only voters x y c v 0 ho he
      · cases he
      · cases he
    · exact ((hnew w hw hold).2 u he).elim
  have happy : PaddedEcho.HappyCase M c v := by
    refine ⟨⟨Q,?_,fun _ hq => (hLive _ _).mpr hq⟩,
      ⟨v,⟨s,hs,ofEvent_iff.mpr ⟨rfl,hs⟩⟩,?_⟩,?_⟩
    · rwa [hT]
    · rintro u ⟨w,hw,he⟩
      exact (unique hw (ofEvent_iff.mp he).1).2
    · let e := QuorumRounds.event voters x c v 1 x
      have he₀ : e ∈ (main v).val := append_subset _ _ _ _
        (Layers.event_mem _ _ (by decide) (by simp [QuorumRounds.actors,voters]))
      exact ⟨e,hsub _ (old he₀),(hLive _ _).mpr (by change x ∈ voters; decide),
        s,Layers.event_mem _ _ (by decide) (by simp [QuorumRounds.actors]),ofEvent_iff.mpr ⟨rfl,hs⟩⟩
  have exposed := has_fork (v := v) (hsub _ (mem_start.mpr (Or.inr (Or.inl rfl))))
    (hsub _ (mem_start.mpr (Or.inr (Or.inr rfl))))
  have rowDepth : ThyHBB4.maxDepth M (Correlated M (symbols 0).correlationSymb) c = 1 := by
    have row (w : W) : Correlated M (symbols 0).correlationSymb w c cc1 ↔ isSequential f1 w.time := by
      change corrOf (symbols 0).toBase M _ _ _ _ ↔ _
      rw [hκ]
      simp [CrossedFuseStable.κ,CrossedFuseStable.active]
    have initial := ThyHBB4.endingDepthChain_zero (R := Correlated M (symbols 0).correlationSymb)
      (a := c) (M.time_le_of_mem hs)
    have chain := ThyHBB4.endingDepthChain_append (w := finalWorld M x) initial hs
      (PreHistory.happensBeforeEq_refl _) (by
        intro t ht eq
        rcases ht with ht | rfl
        · exact List.not_mem_nil ht
        · exact exposed ((row _).mp (Eq.mp (congrFun eq cc1) ((row _).mpr (Ctx.isSequential_empty _)))))
    exact Nat.le_antisymm (henv.1.1.depthBound_dominates c) (ThyHBB4.endingDepthChain_le chain)
  obtain ⟨only,hon,after,depth⟩ := Witness.geometry voters x y c v 0 hps
    (by change x ∈ voters; decide) (by change y ∈ voters; decide) (by decide)
  have noF2 : ∀ w ∈ M.history.val, w.place ≠ f2 := by
    intro w hw hplace
    by_cases hold : w ∈ M₀.history.val
    · rcases mem_start.mp hold with orig | rfl | rfl
      · rcases mem_append.mp orig with rfl | orig
        · contradiction
        · exact (by decide : f2 ∉ voters) (hplace ▸ only.2 w orig)
      · contradiction
      · contradiction
    · exact (by decide : f2 ∉ voters) (hplace ▸ (hnew w hw hold).1)
  have unavailable (w : W) (hw : w.time ⪯ M.history.val) (u : Learner)
      (h : ⟪w⟫ ⊨[M] (symbols 0).seqEchoes u) : False := by
    have hs2 : isSequential f2 w.time := by
      intro g _ hg _ hplace _
      exact (noF2 g (HBB4.past_mem hw hg) hplace).elim
    obtain ⟨g,hg,hplace,_⟩ := (HBB4.seqEchoes_iff hw u).mp h f2 hs2
    exact noF2 g (HBB4.past_mem hw hg) hplace
  exact ⟨M,hM,henv,hfair,hLive,happy,rowDepth,⟨s,hs,rfl,fun _ hw _ he => (unique hw he).1⟩,
    unavailable,d,hd,ofEvent_iff.mpr ⟨rfl,hd⟩,rfl,only,hon,after,depth⟩

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Crossed.exact_one_change'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_one_change

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Crossed
