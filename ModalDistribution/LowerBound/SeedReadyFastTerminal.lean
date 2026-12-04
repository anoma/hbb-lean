import ModalDistribution.LowerBound.SeedReadyFastSaturation
import ModalDistribution.LowerBound.ExposureSeedFiniteTest

/-! # Terminal completions for the seed-protected ready layer

The finite exposure tests force safe echoes when an early decision or a
one-value happy case requires them. A late decision instead supplies a live
ready certificate, which can be propagated without another echo choice.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open ExposureSeedExtension ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def Fair (learners : List V) (M : Model (signature V) P) : Prop :=
  (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
  (∀ b ∈ learners, ∀ v, PaddedEcho.HappyCase M b v →
    ∀ p, IsLive (symbols 0).toBase M p M.history.val →
      OccursAt M p ((symbols 0).toBase.deliver b v)) ∧
  (∀ a b v, b ∈ learners →
    (∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b) →
    (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive (symbols 0).toBase M p M.history.val) →
    Occurs M ((symbols 0).toBase.deliver a v) →
    ∀ p, IsLive (symbols 0).toBase M p M.history.val →
      OccursAt M p ((symbols 0).toBase.deliver b v)) ∧
  (∀ a b v, b ∈ learners →
    (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive (symbols 0).toBase M p M.history.val) →
    Occurs M ((symbols 0).deliverFast a v) →
    ∀ p, IsLive (symbols 0).toBase M p M.history.val →
      OccursAt M p ((symbols 0).toBase.deliver b v)) ∧
  (∀ p, IsLive (symbols 0).toBase M p M.history.val →
    ∀ t ∈ M.history.val, t.place = p → ∀ a ∈ learners, ∀ v,
      (⟪t⟫ ⊨[M] (symbols 0).seqEchoes v) → OccursAt M p ((symbols 0).deliverFast a v)) ∧
  ((∀ p, IsLive (symbols 0).toBase M p M.history.val) →
    UniqueOccurrence M (symbols 0).toBase.propose → ∀ a ∈ learners, ∀ v,
      Occurs M ((symbols 0).toBase.propose v) → ∀ p, OccursAt M p ((symbols 0).deliverFast a v))

theorem safe_change_learner
    {F H : History P (signature V).EventType}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (total : ∀ p h a b, κ p h a b) {a b v : V}
    (safe : Safe F H T κ B a v) : Safe F H T κ B b v := by
  intro d hd c u label
  dsimp only
  intro valid _
  apply safe d hd c u label valid
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d hd))) p
    (unionHist H (coneHist F d hd)).val a c
  rw [PaddedEcho.run_corr]
  exact total ..

variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem terminal_from_sealed
    (F Old Start : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (anchor : V) (tag : Nat)
    (clean : Clean F) (fresh : Fresh F tag) (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (oldRules : Rules F T κ B (fun a => a ∈ learners) anchor tag Old)
    (oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ Old))
    (Live : Set P) (oldSequential : ∀ p ∈ Live, isSequential p Old.val)
    (initial : Good F Old Start T κ B (fun a => a ∈ learners) anchor tag Live values Start)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val)
    (startNew : ∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live)
    (seedSeen : ∀ d ∈ Old.val, d ∈ F.val → ∀ a v : V,
      d.event = .some ⟨.deliverSlow,[a,v]⟩ → (∃ p, p ∈ Live) →
      PaddedEcho.Proposed Start.val v) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor tag N.history ∧ Fair learners N ∧
      Environment B T κ 0 N ∧ N.learner = T ∧ corrOf (symbols 0).toBase N = κ ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      Old.val ⊆ N.history.val ∧
      (∀ p, isSequential p N.history.val ↔ isSequential p Old.val) ∧
      (∀ w ∈ N.history.val, w ∉ Old.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ Old.val → u ∈ Start.val) ∧
      (∀ w ∈ N.history.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ →
        w ∈ Old.val ∨ w ∈ Start.val) := by
  classical
  obtain ⟨H,good,sat⟩ := saturated F Old Start T κ B learners anchor tag Live
    participants allP values initial visible
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have listed (p : P) : p ∈ ps ↔ p ∈ Live := by
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨allP p,h⟩⟩
  let C := ObservationClosure.twice H ps
  let N := PaddedEcho.run T κ Live (unionHist Old C)
  have hC : H.val ⊆ C.val := ObservationClosure.subset_twice H ps
  have cN : C.val ⊆ N.history.val := fun _ hw => mem_unionHist.mpr (Or.inr hw)
  have hN : H.val ⊆ N.history.val := fun _ hw => cN _ (hC _ hw)
  have oldN : Old.val ⊆ N.history.val := fun _ hw => mem_unionHist.mpr (Or.inl hw)
  have own (w : World P (signature V).EventType) (hw : w ∈ Old.val) (live : w.place ∈ ps) :
      w ∈ H.val := good.subset w (visible w hw ((listed w.place).mp live))
  have same (p : P) : isSequential p N.history.val ↔ isSequential p Old.val :=
    (HiddenObservation.union_twice_sequential_iff own).trans (good.sequential p)
  have validN : Environment B T κ 0 N :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable oldValid
      rfl (PaddedEcho.run_corr ..) (fun p => (same p).mpr)
  have rulesN : Rules F T κ B (fun a => a ∈ learners) anchor tag N.history := by
    intro w hw A label
    rcases mem_unionHist.mp hw with old | newer
    · exact oldRules w old A label
    · exact good.rules w (ObservationClosure.twice_atom_original newer label) A label
  have liveVisible : ∀ w ∈ N.history.val, w.place ∈ ps → w ∈ C.val := by
    intro w hw live
    rcases mem_unionHist.mp hw with old | newer
    · exact hC w (own w old live)
    · exact newer
  have liveAtom : ∀ w ∈ N.history.val, w.place ∈ Live → ∀ A,
      w.event = .some A → w ∈ H.val := by
    intro w hw live A label
    exact ObservationClosure.twice_atom_original
      (liveVisible w hw ((listed w.place).mpr live)) label
  have thyLive : Theory.Valid (M := N) (ThyLive (symbols 0).liveSymb) :=
    HiddenObservation.thyLive cN
      (fun w => (PaddedEcho.run_live T κ Live _ w).trans (listed w.place).symm)
      liveVisible (fun p hp => (same p).mpr (oldSequential p ((listed p).mp hp)))
  have marks (p : P) (h : PreHistory P (signature V).EventType) :
      IsLive (symbols 0).toBase N p h ↔ p ∈ Live := PaddedEcho.run_live T κ Live _ (p,†,h)
  have sourceValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist Old H)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable oldValid
      rfl (PaddedEcho.run_corr ..) (fun p => (good.sequential p).mpr)
  have hValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ H) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable sourceValid
      rfl (PaddedEcho.run_corr ..) (fun p =>
        isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inr hw)))
  have hSequential : ∀ p ∈ Live, isSequential p H.val := by
    intro p live
    exact isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inr hw))
      ((good.sequential p).mpr (oldSequential p live))
  have finish {b v : V} (member : b ∈ learners)
      (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live)
      (readies : ∀ p ∈ Live, Present tag H p (.ready v)) :
      ∀ p ∈ Live, OccursAt N p ((symbols 0).toBase.deliver b v) := by
    obtain ⟨Q,hQ,qlive⟩ := quorum
    intro p live
    have eligible : Step F T κ B (fun a => a ∈ learners) anchor tag
        (p,.some ⟨.deliverSlow,[b,v]⟩,H.val) :=
      .slow b v rfl (deep_action good.seals live _) member
        ⟨Q,hQ,fun q hq => readies q (qlive hq)⟩
    obtain ⟨w,hw,author,label⟩ := sat p live (.slow b v) (slow_mem learners values member (allV v)) eligible
    exact ⟨w,hN w hw,author,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩
  have readyEvery {v : V}
      (cert : ∃ b ∈ learners, ∃ Q ∈ (T b).quorums,
        ∀ q ∈ Q, ∃ w ∈ H.val, w.place = q ∧ w.event = .some (echoAtom tag v)) :
      ∀ p ∈ Live, Present tag H p (.ready v) := by
    intro p live
    exact sat p live (.ready v) (ready_mem learners values (allV v))
      (.ready v rfl (deep_action good.seals live _) cert)
  have echoEvery {v : V} (safe : Safe F H T κ B anchor v)
      (proposed : PaddedEcho.Proposed H.val v)
      (only : ∀ w ∈ H.val, ∀ u : V, w.event = .some (echoAtom tag u) → u = v) :
      ∀ p ∈ Live, Present tag H p (.echo v) := by
    intro p live
    exact sat p live (.echo v) (echo_mem learners values (allV v))
      (.echo v rfl proposed H.hered safe
        (fun w hw _ u label => only w hw u label))
  have happyEchoes {b v : V} (member : b ∈ learners)
      (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live)
      (unique : UniqueOccurrence N (symbols 0).toBase.propose)
      (prop : PaddedEcho.Proposed H.val v) :
      ∀ p ∈ Live, Present tag H p (.echo v) := by
    obtain ⟨u,_,one⟩ := unique
    obtain ⟨s,hs,sl⟩ := prop
    have valueV := one v ⟨s,hN s hs,ofEvent_iff.mpr ⟨sl,hN s hs⟩⟩
    have onlyProps : ∀ w ∈ H.val, ∀ t : V, w.event = .some ⟨.propose,[t]⟩ → t = v := by
      intro w hw t label
      exact (one t ⟨w,hN w hw,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩).trans valueV.symm
    have safeB := ExposureSeedFiniteTest.happy_of_checks T κ B exposure stable F participants allP
      values allV learners checks H Live good.seals member hValid hSequential
      quorum onlyProps ⟨s,hs,sl⟩
    exact echoEvery (safe_change_learner total safeB) ⟨s,hs,sl⟩ (by
      intro w hw t label
      obtain ⟨z,hz,lab⟩ := (echo_rule fresh good.rules hw label).1
      exact onlyProps z (H.time_subset hw z hz) t lab)
  have happy : ∀ b ∈ learners, ∀ v, PaddedEcho.HappyCase N b v →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro b member v hh
    obtain ⟨quorum,unique,e,he,le,s,hs,ls⟩ := hh
    obtain ⟨Q,hQ,qlive⟩ := quorum
    have qLive : Q ⊆ Live := fun _ hq => (marks _ _).mp (qlive _ hq)
    have eC := liveVisible e he ((listed e.place).mpr ((marks _ _).mp le))
    have sH : s ∈ H.val := ObservationClosure.twice_atom_original
      (C.time_subset eC s hs) (ofEvent_iff.mp ls).1
    have prop : PaddedEcho.Proposed H.val v := ⟨s,sH,(ofEvent_iff.mp ls).1⟩
    have echoes := happyEchoes member ⟨Q,hQ,qLive⟩ unique prop
    have readies := readyEvery ⟨b,member,Q,hQ,fun q hq => echoes q (qLive hq)⟩
    intro p live
    exact finish member ⟨Q,hQ,qLive⟩ readies p ((marks p _).mp live)
  have cascade : ∀ a b v, b ∈ learners →
      (∀ p, Correlated N (symbols 0).correlationSymb (finalWorld N p) a b) →
      (∃ Q ∈ (N.learner b).quorums, ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val) →
      Occurs N ((symbols 0).toBase.deliver a v) →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro a b v member _ quorum delivery
    obtain ⟨R,hR,rlive⟩ := quorum
    have rLive : R ⊆ Live := fun _ hr => (marks _ _).mp (rlive _ hr)
    obtain ⟨d,hd,label⟩ := delivery
    have lab := (ofEvent_iff.mp label).1
    have readies : ∀ p ∈ Live, Present tag H p (.ready v) := by
      rcases slow_rule rulesN hd lab with early | ⟨_,readyCert⟩
      · have dOld : d ∈ Old.val := by
          rcases mem_unionHist.mp hd with old | newer
          · exact old
          · exact good.early d (ObservationClosure.twice_atom_original newer lab) early a v lab
        obtain ⟨r,hr,_⟩ := (T b).pairwiseInter hR hR
        have propStart := seedSeen d dOld early a v lab ⟨r,rLive hr⟩
        have prop : PaddedEcho.Proposed H.val v := by
          obtain ⟨s,hs,ls⟩ := propStart
          exact ⟨s,good.subset s hs,ls⟩
        have sourceSub : (unionHist H (coneHist F d early)).val ⊆ (unionHist Old H).val := by
          intro w hw
          rcases mem_unionHist.mp hw with old | early
          · exact mem_unionHist.mpr (Or.inr old)
          · rcases mem_coneHist.mp early with rfl | before
            · exact mem_unionHist.mpr (Or.inl dOld)
            · exact mem_unionHist.mpr (Or.inl (Old.time_subset dOld w before))
        have graftValid : Environment B T κ 0
            (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d early))) :=
          ExposureProfileEnvironment.environment_of_sequential_mono exposure stable sourceValid
            rfl (PaddedEcho.run_corr ..)
            (fun p => isSequential_of_events_in (fun _ hw _ => sourceSub _ hw))
        have graftSeq (p : P) (live : p ∈ Live) :
            isSequential p (unionHist H (coneHist F d early)).val :=
          isSequential_of_events_in (fun _ hw _ => sourceSub _ hw)
            ((good.sequential p).mpr (oldSequential p live))
        have graftVisible : ∀ w ∈ (coneHist F d early).val, w.place ∈ Live → w ∈ H.val := by
          intro w hw live
          apply good.subset
          apply visible w _ live
          rcases mem_coneHist.mp hw with rfl | before
          · exact dOld
          · exact Old.time_subset dOld w before
        have safeB := ExposureSeedFiniteTest.cascade_of_checks T κ B exposure stable F participants allP
          values learners checks H Live good.seals early lab member graftValid graftSeq graftVisible
          (fun p => total p _ a b) ⟨R,hR,rLive⟩
        have echoes := echoEvery (safe_change_learner total safeB) prop (by
          intro w hw u label
          exact safe_agrees_with_seed exposure stable participants allP
            (fun s hs => hN s (H.time_subset hw s hs))
            (ExposureProfileEnvironment.environment_of_sequential_mono exposure stable validN
              rfl (PaddedEcho.run_corr ..) (fun _ => id))
            (echo_rule fresh good.rules hw label).2.1
            (fun p => total p N.history.val anchor a) early hd lab)
        exact readyEvery ⟨b,member,R,hR,fun q hq => echoes q (rLive hq)⟩
      · obtain ⟨Q,hQ,cert⟩ := readyCert
        let observer : P := Classical.ofNonempty
        have corr : Correlated N (symbols 0).correlationSymb (finalWorld N observer) a b := by
          change corrOf (symbols 0).toBase N observer N.history.val a b
          rw [PaddedEcho.run_corr]
          exact total ..
        obtain ⟨q,inter,_⟩ := (sat_diamond_pair_iff N (finalWorld N observer) a b Formula.seq).mp
          (validN.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) corr) Q hQ R hR
        obtain ⟨w,hw,author,wl⟩ := cert q inter.1
        have wN := N.history.time_subset hd w hw
        have wH := liveAtom w wN (author ▸ rLive inter.2) _ wl
        obtain ⟨c,hc,S,hS,members⟩ := ready_rule fresh good.rules wH wl
        exact readyEvery ⟨c,hc,S,hS,fun q hq => by
          obtain ⟨z,hz,author,label⟩ := members q hq
          exact ⟨z,H.time_subset wH z hz,author,label⟩⟩
    intro p live
    exact finish member ⟨R,hR,rLive⟩ readies p ((marks p _).mp live)
  have fastCascade : ∀ a b v, b ∈ learners →
      (∃ Q ∈ (N.learner b).quorums, ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val) →
      Occurs N ((symbols 0).deliverFast a v) →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro a b v member quorum delivery
    obtain ⟨R,hR,rlive⟩ := quorum
    have rLive : R ⊆ Live := fun _ hr => (marks _ _).mp (rlive _ hr)
    obtain ⟨d,hd,dl⟩ := delivery
    have cert : ∀ q ∈ R, Present tag H q (.echo v) := by
      intro q hq
      have seq := (same q).mpr (oldSequential q (rLive hq))
      obtain ⟨e,he,author,label⟩ := fast_echo clean rulesN seq hd (ofEvent_iff.mp dl).1
      exact ⟨e,liveAtom e he (author ▸ rLive hq) _ label,author,label⟩
    have readies := readyEvery ⟨b,member,R,hR,cert⟩
    intro p live
    exact finish member ⟨R,hR,rLive⟩ readies p ((marks p _).mp live)
  have fastFinish {a v : V} (member : a ∈ learners) (guard : CanFast H.val v)
      {p : P} (live : p ∈ Live) : OccursAt N p ((symbols 0).deliverFast a v) := by
    obtain ⟨w,hw,author,label⟩ := sat p live (.fast a v)
      (fast_mem learners values member (allV v)) (.fast a v rfl member guard)
    exact ⟨w,hN w hw,author,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩
  have fastForward : ∀ p, IsLive (symbols 0).toBase N p N.history.val →
      ∀ t ∈ N.history.val, t.place = p → ∀ a ∈ learners, ∀ v,
        (⟪t⟫ ⊨[N] (symbols 0).seqEchoes v) → OccursAt N p ((symbols 0).deliverFast a v) := by
    intro p live t ht author a member v guard
    have liveP := (marks p _).mp live
    have tC := liveVisible t ht ((listed t.place).mpr (author ▸ liveP))
    apply fastFinish member _ liveP
    intro q seq
    have seqC : isSequential q C.val := ObservationClosure.sequential_twice_iff.mpr seq
    have seqT : isSequential q t.time := isSequential_of_events_in
      (fun w hw _ => C.time_subset tC w hw) seqC
    obtain ⟨e,he,ep,el⟩ :=
      (HubFast.fast_permission_iff (N.time_le_of_mem ht) v).mpr guard q seqT
    exact ⟨e,ObservationClosure.twice_atom_original (C.time_subset tC e he) el,ep,el⟩
  have fastHappy : (∀ p, IsLive (symbols 0).toBase N p N.history.val) →
      UniqueOccurrence N (symbols 0).toBase.propose → ∀ a ∈ learners, ∀ v,
        Occurs N ((symbols 0).toBase.propose v) → ∀ p, OccursAt N p ((symbols 0).deliverFast a v) := by
    intro allLive unique a member v proposed p
    have everyone (q : P) : q ∈ Live := (marks q _).mp (allLive q)
    obtain ⟨s,hs,sl⟩ := proposed
    have label := (ofEvent_iff.mp sl).1
    have prop : PaddedEcho.Proposed H.val v := ⟨s,liveAtom s hs (everyone s.place) _ label,label⟩
    obtain ⟨Q,hQ⟩ := (T a).nonempty
    have echoes := happyEchoes member ⟨Q,hQ,fun q _ => everyone q⟩ unique prop
    exact fastFinish member (fun q _ => echoes q (everyone q)) (everyone p)
  have oldInC : ∀ w ∈ C.val, w ∈ Old.val → w ∈ Start.val := by
    intro w hw old
    by_cases prior : w ∈ H.val
    · exact good.oldVisible w prior old
    · have authored := (ObservationClosure.twice_new hw prior).1
      exact visible w old ((listed w.place).mp authored)
  refine ⟨N,rulesN,⟨thyLive,happy,cascade,fastCascade,fastForward,fastHappy⟩,validN,rfl,PaddedEcho.run_corr ..,
    marks,oldN,same,?_,?_⟩
  · intro w hw fresh
    have wc : w ∈ C.val := (mem_unionHist.mp hw).resolve_left fresh
    refine ⟨?_,fun u hu old => oldInC u (C.time_subset wc u hu) old⟩
    by_cases prior : w ∈ H.val
    · by_cases start : w ∈ Start.val
      · exact startNew w start fresh
      · exact (good.newOnly w prior start).1
    · exact (listed w.place).mp ((ObservationClosure.twice_new wc prior).1)
  · intro w hw v label
    rcases mem_unionHist.mp hw with old | newer
    · exact Or.inl old
    · have prior := ObservationClosure.twice_atom_original newer label
      by_cases start : w ∈ Start.val
      · exact Or.inr start
      · exact ((good.newOnly w prior start).2 v label).elim

end ModalDistribution.LowerBound.SeedReady.Fast.Completion
