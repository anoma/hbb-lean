import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityThree

/-! # A depth-three target witness with an explicit input-domain premise -/

namespace ModalDistribution.LowerBound.TopologyDepth.EchoThree

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- A proposal, parallel echoes by the target quorum, and the specified
delivery give a depth-three prefix on any quorum. -/
theorem attains_with_input (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (Proto : Protocol (signature V) P (σ V)) (target : Synthesis.Target T)
    (includePrefix : ∀ M : Model (signature V) P, M.learner = T → corrOf (σ V) M = κ →
      PaddedEcho.Rules T 0 M.history → M ∈ Proto.executions)
    (admitPrefix : ∀ M : Model (signature V) P, M.learner = T → corrOf (σ V) M = κ →
      (∀ p, isSequential p M.history.val) →
      (∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → u = target.value) → Proto.env M)
    (ps₀ : List P) (allP : ∀ p, p ∈ ps₀) :
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Synthesis.Within 3 target M := by
  classical
  obtain ⟨p,hp,hne⟩ := target.other
  let ps := ps₀.filter (fun q => decide (q ∈ target.quorum))
  have list (q : P) : q ∈ ps ↔ q ∈ target.quorum := by simp [ps,allP]
  let a := target.learner
  let v := target.value
  let q := target.deliverer
  let S := QuorumRounds.history ps p a v 2
  let K := append S q (.some ⟨.deliverSlow,[a,v]⟩)
  let d : World P (Event V) := (q,.some ⟨.deliverSlow,[a,v]⟩,S.val)
  let prop := QuorumRounds.event ps p a v 0 p
  have actor (k : Nat) : p ∈ QuorumRounds.actors ps p k := by
    by_cases zero : k = 0
    · simp [QuorumRounds.actors,zero]
    · simpa [QuorumRounds.actors,zero] using (list p).mpr hp
  have propS : prop ∈ S.val := Layers.event_mem _ _ (by decide) (actor 0)
  have dK : d ∈ K.val := append_mem _ _ _
  have seq (z : P) : isSequential z K.val :=
    append_sequential_iff.mpr (Layers.sequential _ _ 2 z)
  have permitted : PaddedEcho.Rules T 0 K := by
    intro w hw E hE
    rcases mem_append.mp hw with rfl | hw
    · right; right
      refine ⟨a,v,rfl,⟨target.quorum,target.quorum_ok,?_⟩,Nat.zero_le _⟩
      intro z hz
      refine ⟨QuorumRounds.event ps p a v 1 z,Layers.event_mem _ _ (by decide) ?_,rfl,rfl⟩
      simpa [QuorumRounds.actors] using (list z).mpr hz
    · obtain ⟨k,hk,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
      have shape : k = 0 ∨ k = 1 := by omega
      rcases shape with rfl | rfl
      · exact Or.inl ⟨v,rfl⟩
      · right; left
        refine ⟨v,rfl,⟨prop,Layers.event_mem _ _ (by decide) (actor 0),rfl⟩,?_⟩
        intro w hw _ u hE
        obtain ⟨j,hj,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
        have zero : j = 0 := by omega
        subst j
        cases hE
  let M0 := PaddedEcho.run T κ ∅ K
  have corr : corrOf (σ V) M0 = κ := PaddedEcho.run_corr ..
  have uniquePrefix : ∀ w ∈ K.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → u = target.value := by
    intro w hw u hE
    rcases mem_append.mp hw with rfl | hw
    · cases hE
    · obtain ⟨k,hk,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
      have shape : k = 0 ∨ k = 1 := by omega
      rcases shape with rfl | rfl
      · simpa [Layers.event,QuorumRounds.label,v] using
          (congrArg Signature.Event.args (MaybeEvent.some.inj hE)).symm
      · cases hE
  obtain ⟨M,exec,fair,env,top,_,live,sub,new⟩ :=
    Proto.fair_completion M0 (includePrefix M0 rfl corr permitted) (admitPrefix M0 rfl corr seq uniquePrefix)
      target.quorum (fun z _ => seq z)
  have propM : prop ∈ M.history.val := sub prop (append_subset _ _ _ prop propS)
  have dM : d ∈ M.history.val := sub d dK
  have unique {w : World P (Event V)} (hw : w ∈ M.history.val) {u : V}
      (hE : w.event = .some ⟨.propose,[u]⟩) : w = prop ∧ u = v := by
    by_cases old : w ∈ K.val
    · rcases mem_append.mp old with rfl | hw
      · cases hE
      · obtain ⟨k,hk,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
        have shape : k = 0 ∨ k = 1 := by omega
        rcases shape with rfl | rfl
        · have same : z = p := by simpa [QuorumRounds.actors] using hz
          subst z
          exact ⟨rfl,by
            have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hE)).symm
            simp at hs; exact hs⟩
        · cases hE
    · exact ((new w hw old).2 u hE).elim
  refine ⟨M,exec,env,fair,live,?_,⟨prop,propM,rfl,fun w hw u hE => (unique hw hE).1⟩,
    d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,?_,?_,?_⟩
  · refine ⟨⟨target.quorum,top ▸ target.quorum_ok,fun z hz => (live z _).mpr hz⟩,
      ⟨v,⟨prop,propM,ofEvent_iff.mpr ⟨rfl,propM⟩⟩,?_⟩,
      d,dM,(live q _).mpr target.member,prop,propS,ofEvent_iff.mpr ⟨rfl,propM⟩⟩
    rintro u ⟨w,hw,hE⟩
    exact (unique hw (ofEvent_iff.mp hE).1).2
  · refine ⟨target.member,?_⟩
    intro w hw
    obtain ⟨k,_,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
    by_cases zero : k = 0
    · subst k
      have same : z = p := by simpa [QuorumRounds.actors] using hz
      exact same ▸ hp
    · exact (list z).mp (by simpa [QuorumRounds.actors,zero] using hz)
  · intro z
    apply isSequential_of_events_in (H' := K.val) _ (seq z)
    intro w hw _
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ dK) (K.time_subset dK w)
  · intro w hw hq
    refine ⟨prop,?_,v,rfl⟩
    rcases mem_cone.mp hw with rfl | hw
    · exact propS
    · obtain ⟨k,_,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
      have positive : 0 < k := by
        cases k with
        | zero =>
          have same : z = p := by simpa [QuorumRounds.actors] using hz
          exact (hne (same.symm.trans hq)).elim
        | succ k => omega
      exact Layers.event_mem _ _ positive (actor 0)
  · exact Nat.le_of_eq (Layers.height_time _ _ (fun k => ⟨p,actor k⟩) 2)

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.EchoThree.attains_with_input' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attains_with_input

end ModalDistribution.LowerBound.TopologyDepth.EchoThree
