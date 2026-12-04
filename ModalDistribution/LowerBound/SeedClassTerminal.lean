import ModalDistribution.LowerBound.SeedClassRules
import ModalDistribution.LowerBound.SeedClassInitial

/-! # Terminal completions for the seed-protected ready layer

The finite exposure tests force safe echoes when an early decision or a
one-value happy case requires them. A late decision instead supplies a live
ready certificate, which can be propagated without another echo choice.
-/

namespace ModalDistribution.LowerBound.SeedClass.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- The late actions scheduled for the listed classes, learners and values. -/
def actions (tag : Nat) (classes : List Nat) (learners values : List V) :
    List (signature V).EventType :=
  values.flatMap fun v => (classes.flatMap fun c => [echoAtom tag c v,readyAtom tag c v]) ++
    learners.map (fun a => ⟨.deliverSlow,[a,v]⟩)

theorem echo_mem (tag : Nat) (classes : List Nat) (learners values : List V) {c : Nat} {v : V}
    (class_mem : c ∈ classes) (member : v ∈ values) :
    echoAtom tag c v ∈ actions tag classes learners values :=
  List.mem_flatMap.mpr ⟨v,member,List.mem_append.mpr (Or.inl
    (List.mem_flatMap.mpr ⟨c,class_mem,List.mem_cons_self ..⟩))⟩

theorem ready_mem (tag : Nat) (classes : List Nat) (learners values : List V) {c : Nat} {v : V}
    (class_mem : c ∈ classes) (member : v ∈ values) :
    readyAtom tag c v ∈ actions tag classes learners values :=
  List.mem_flatMap.mpr ⟨v,member,List.mem_append.mpr (Or.inl
    (List.mem_flatMap.mpr ⟨c,class_mem,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))⟩

theorem slow_mem (tag : Nat) (classes : List Nat) (learners values : List V) {a v : V}
    (learner : a ∈ learners) (member : v ∈ values) :
    ⟨.deliverSlow,[a,v]⟩ ∈ actions tag classes learners values :=
  List.mem_flatMap.mpr ⟨v,member,List.mem_append.mpr (Or.inr
    (List.mem_map.mpr ⟨a,learner,rfl⟩))⟩

theorem actions_not_proposal (tag : Nat) (classes : List Nat) (learners values : List V) :
    ∀ A ∈ actions tag classes learners values, ∀ v : V, A ≠ ⟨.propose,[v]⟩ := by
  intro A member v same
  subst same
  simp [actions,echoAtom,readyAtom] at member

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
      OccursAt M p ((symbols 0).toBase.deliver b v))

variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem terminal_from_sealed
    (F Old Start : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (code : Code V) (tag : Nat)
    (fresh : Fresh F tag) (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRows T κ B code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (oldRules : Rules F T κ B (fun a => a ∈ learners) code tag Old)
    (oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ Old))
    (Live : Set P) (oldSequential : ∀ p ∈ Live, isSequential p Old.val)
    (initial : Good (Step F T κ B (fun a => a ∈ learners) code tag) F Old Start Live values Start)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val)
    (startNew : ∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live)
    (seedSeen : ∀ d ∈ Old.val, d ∈ F.val → ∀ a v : V,
      d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      (∃ b ∈ learners, code.Related a b) → (∃ p, p ∈ Live) →
      PaddedEcho.Proposed Start.val v) :
    ∃ H ps, Terminal (Step F T κ B (fun a => a ∈ learners) code tag) F Old Start H T κ B Live ps ∧
      Fair learners (terminal T κ Live Old H ps) := by
  classical
  obtain ⟨H,good,sat⟩ := saturated (Step F T κ B (fun a => a ∈ learners) code tag) F Old Start
    Live participants allP values (actions tag code.classes learners values)
    (actions_not_proposal tag code.classes learners values) initial visible
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have listed (p : P) : p ∈ ps ↔ p ∈ Live := by
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨allP p,h⟩⟩
  have frame : Terminal (Step F T κ B (fun a => a ∈ learners) code tag) F Old Start H T κ B Live ps :=
    terminal_facts listed exposure stable oldRules oldValid oldSequential good visible startNew
  let C := ObservationClosure.twice H ps
  let N := terminal T κ Live Old H ps
  have hN := frame.saturated
  have finish {b v : V} {c : Nat} (member : b ∈ learners)
      (key : code.key b = some c)
      (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live)
      (readies : ∀ p ∈ Live, Present H p (readyAtom tag c v)) :
      ∀ p ∈ Live, OccursAt N p ((symbols 0).toBase.deliver b v) := by
    obtain ⟨Q,hQ,qlive⟩ := quorum
    intro p live
    have eligible : Step F T κ B (fun a => a ∈ learners) code tag
        (p,.some ⟨.deliverSlow,[b,v]⟩,H.val) :=
      .slow b v rfl (deep_action good.seals live _) member
        (Or.inr ⟨c,key,Q,hQ,fun q hq => readies q (qlive hq)⟩)
    obtain ⟨w,hw,author,label⟩ := sat p live _
      (slow_mem tag code.classes learners values member (allV v)) eligible
    exact ⟨w,hN w hw,author,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩
  have inactiveFinish {b v : V} (member : b ∈ learners)
      (key : code.key b = none) (proposed : PaddedEcho.Proposed H.val v) :
      ∀ p ∈ Live, OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro p live
    have eligible : Step F T κ B (fun a => a ∈ learners) code tag
        (p,.some ⟨.deliverSlow,[b,v]⟩,H.val) :=
      .slow b v rfl (deep_action good.seals live _) member (Or.inl ⟨key,proposed⟩)
    obtain ⟨w,hw,author,label⟩ := sat p live _
      (slow_mem tag code.classes learners values member (allV v)) eligible
    exact ⟨w,hN w hw,author,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩
  have readyEvery {c : Nat} {v : V}
      (cert : ∃ b ∈ learners, code.key b = some c ∧ ∃ Q ∈ (T b).quorums,
        ∀ q ∈ Q, ∃ w ∈ H.val, w.place = q ∧ w.event = .some (echoAtom tag c v)) :
      ∀ p ∈ Live, Present H p (readyAtom tag c v) := by
    have class_mem : c ∈ code.classes := by
      obtain ⟨b,_,key,_⟩ := cert
      exact code.cover b c key
    intro p live
    exact sat p live _ (ready_mem tag code.classes learners values class_mem (allV v))
      (.ready c v rfl (deep_action good.seals live _) cert)
  have echoEvery {c : Nat} {v : V} (class_mem : c ∈ code.classes)
      (safe : Safe F H T κ B (code.anchor c) v)
      (proposed : PaddedEcho.Proposed H.val v)
      (only : ∀ w ∈ H.val, ∀ u : V, w.event = .some (echoAtom tag c u) → u = v) :
      ∀ p ∈ Live, Present H p (echoAtom tag c v) := by
    intro p live
    exact sat p live _ (echo_mem tag code.classes learners values class_mem (allV v))
      (.echo c v rfl (deep_action good.seals live _) class_mem proposed H.hered safe
        (fun w hw _ u label => only w hw u label))
  have happy : ∀ b ∈ learners, ∀ v, PaddedEcho.HappyCase N b v →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro b member v hh
    obtain ⟨quorum,unique,e,he,le,s,hs,ls⟩ := hh
    obtain ⟨Q,hQ,qlive⟩ := quorum
    have qLive : Q ⊆ Live := fun _ hq => (frame.marks _ _).mp (qlive _ hq)
    have eC := frame.liveVisible e he ((frame.marks _ _).mp le)
    have sH : s ∈ H.val := ObservationClosure.twice_atom_original
      (C.time_subset eC s hs) (ofEvent_iff.mp ls).1
    have prop : PaddedEcho.Proposed H.val v := ⟨s,sH,(ofEvent_iff.mp ls).1⟩
    obtain ⟨u,_,one⟩ := unique
    have valueV := one v ⟨s,hN s sH,ofEvent_iff.mpr ⟨(ofEvent_iff.mp ls).1,hN s sH⟩⟩
    have onlyProps : ∀ w ∈ H.val, ∀ t : V, w.event = .some ⟨.propose,[t]⟩ → t = v := by
      intro w hw t label
      exact (one t ⟨w,hN w hw,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩).trans valueV.symm
    cases key : code.key b with
    | none =>
        intro p live
        exact inactiveFinish member key prop p ((frame.marks p _).mp live)
    | some c =>
        have class_mem := code.cover b c key
        have safeB := ExposureSeedFiniteTest.happy_of_checks T κ B exposure stable F participants allP
          values allV learners checks H Live good.seals member frame.saturatedValid frame.saturatedSequential
          ⟨Q,hQ,qLive⟩ onlyProps prop
        have echoes := echoEvery class_mem
          (safe_change_learner rows ⟨c,key,code.anchor_key c class_mem⟩ safeB) prop (by
            intro w hw t label
            obtain ⟨s,hs,lab⟩ := (echo_rule fresh good.rules hw label).2.1
            exact onlyProps s (H.time_subset hw s hs) t lab)
        have readies := readyEvery ⟨b,member,key,Q,hQ,fun q hq => echoes q (qLive hq)⟩
        intro p live
        exact finish member key ⟨Q,hQ,qLive⟩ readies p ((frame.marks p _).mp live)
  have cascade : ∀ a b v, b ∈ learners →
      (∀ p, Correlated N (symbols 0).correlationSymb (finalWorld N p) a b) →
      (∃ Q ∈ (N.learner b).quorums, ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val) →
      Occurs N ((symbols 0).toBase.deliver a v) →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro a b v member corrN quorum delivery
    have related : code.Related a b := by
      let observer : P := Classical.ofNonempty
      apply (rows N frame.valid observer a b).mp
      have edge := corrN observer
      change corrOf (symbols 0).toBase N observer N.history.val a b at edge
      rwa [frame.valid.2.2] at edge
    obtain ⟨c,keyA,keyB⟩ := related
    have class_mem := code.cover b c keyB
    obtain ⟨R,hR,rlive⟩ := quorum
    have rLive : R ⊆ Live := fun _ hr => (frame.marks _ _).mp (rlive _ hr)
    obtain ⟨d,hd,label⟩ := delivery
    have lab := (ofEvent_iff.mp label).1
    have readies : ∀ p ∈ Live, Present H p (readyAtom tag c v) := by
      rcases slow_rule frame.rules hd lab with early | ⟨_,slowPrem⟩
      · obtain ⟨dOld,safeB⟩ := frame.early_safe good visible oldSequential exposure stable
          participants allP learners checks hd early lab member (fun _ graftValid p => (rows _ graftValid p a b).mpr ⟨c,keyA,keyB⟩)
          ⟨R,hR,rLive⟩
        obtain ⟨r,hr,_⟩ := (T b).pairwiseInter hR hR
        have prop : PaddedEcho.Proposed H.val v := by
          obtain ⟨s,hs,ls⟩ := seedSeen d dOld early a v lab ⟨b,member,c,keyA,keyB⟩ ⟨r,rLive hr⟩
          exact ⟨s,good.subset s hs,ls⟩
        have echoes := echoEvery class_mem
          (safe_change_learner rows ⟨c,keyB,code.anchor_key c class_mem⟩ safeB) prop (by
          intro w hw u label
          exact safe_agrees_with_seed exposure stable participants allP
            (fun s hs => hN s (H.time_subset hw s hs))
            (ExposureProfileEnvironment.environment_of_sequential_mono exposure stable frame.valid
              rfl (PaddedEcho.run_corr ..) (fun _ => id))
            (echo_rule fresh good.rules hw label).2.2.1
            (fun p => (rows N frame.valid p (code.anchor c) a).mpr
              ⟨c,code.anchor_key c class_mem,keyA⟩) early hd lab)
        exact readyEvery ⟨b,member,keyB,R,hR,fun q hq => echoes q (rLive hq)⟩
      · have readyCert : HBB4.HasCert T a d (readyAtom tag c v) := by
          rcases slowPrem with ⟨none,_⟩ | ⟨k,keyK,cert⟩
          · rw [keyA] at none
            cases none
          · have eq : c = k := Option.some.inj (keyA.symm.trans keyK)
            subst k
            exact cert
        obtain ⟨Q,hQ,cert⟩ := readyCert
        let observer : P := Classical.ofNonempty
        have corr := corrN observer
        obtain ⟨q,inter,_⟩ := (sat_diamond_pair_iff N (finalWorld N observer) a b Formula.seq).mp
          (frame.valid.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) corr) Q hQ R hR
        obtain ⟨w,hw,author,wl⟩ := cert q inter.1
        have wN := N.history.time_subset hd w hw
        have wH := frame.liveAtom w wN (author ▸ rLive inter.2) _ wl
        obtain ⟨l,hl,keyL,S,hS,members⟩ := ready_rule fresh good.rules wH wl
        exact readyEvery ⟨l,hl,keyL,S,hS,fun q hq => by
          obtain ⟨z,hz,author,label⟩ := members q hq
          exact ⟨z,H.time_subset wH z hz,author,label⟩⟩
    intro p live
    exact finish member keyB ⟨R,hR,rLive⟩ readies p ((frame.marks p _).mp live)
  exact ⟨H,ps,frame,frame.thyLive,happy,cascade⟩

end ModalDistribution.LowerBound.SeedClass.Completion
