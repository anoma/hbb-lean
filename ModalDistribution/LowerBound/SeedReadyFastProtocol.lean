import ModalDistribution.LowerBound.SeedReadyFastTerminal
import ModalDistribution.LowerBound.SeedReadyParameters
import ModalDistribution.LowerBound.GuardedLearnerFastValuePool

/-! # A concrete extension protocol for finite seeds and total correlation

The rule set is the explicit echo/ready layer from `SeedReadyFastRules`. Its
environment is the original heterogeneous-budget environment. Finite exposure
checks, early/early agreement, and seed input provenance imply ordinary and
hiding completion, the original restricted `ThyLive`, and `Local.CorrectOn`.

Completion is proved over a finite payload pool that covers the old proposal
payloads and the learner names. Completion never introduces an argument outside
that pool. A null seal deeper than the finite seed family excludes every new
seed tuple at a live sequential author, so seed tuples mentioning other values
stay unused. A covering list of all values is one such pool.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open GuardedLearnerFast.ValuePool (ArgumentsIn)
open Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

namespace Completion

omit [Nonempty P] in
/-- Completion starts add only null seals and proposals of pool values. -/
theorem start_arguments {Old Start : History P (signature V).EventType} {values : List V}
    (oldArgs : ArgumentsIn Old values)
    (new : ∀ w ∈ Start.val, w ∉ Old.val →
      w.event = † ∨ ∃ v ∈ values, w.event = .some ⟨.propose,[v]⟩) :
    ArgumentsIn Start values := by
  intro w hw E label z hz
  by_cases old : w ∈ Old.val
  · exact oldArgs w old E label z hz
  · rcases new w hw old with null | ⟨v,member,prop⟩
    · cases null.symm.trans label
    · have same := MaybeEvent.some.inj (prop.symm.trans label)
      have eq : z = v := by simpa [← same] using hz
      exact eq ▸ member

omit [Nonempty P] in
/-- Every finite-family seed tuple in a completed run was present before the
live authors' deep seals. No decidability or finiteness of V is used. -/
theorem seed_old_or_start
    (F Old Start N : History P (signature V).EventType) (Live : Set P)
    (seals : DeepSeals F.val.toList Start Live)
    (startSub : Start.val ⊆ N.val)
    (newOnly : ∀ w ∈ N.val, w ∉ Old.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p N.val)
    {w : World P (signature V).EventType} (member : w ∈ N.val) (seed : w ∈ F.val) :
    w ∈ Old.val ∨ w ∈ Start.val := by
  classical
  by_cases old : w ∈ Old.val
  · exact Or.inl old
  apply Or.inr
  have live := newOnly w member old
  obtain ⟨s,ss,sp,deep⟩ := seals w.place live
  rcases sequential w.place live w s member (startSub s ss) rfl sp with before | after | same
  · exact Start.time_subset ss w before
  · have lower := worldDepth_lt_of_accessible after
    have upper := deep w (mem_toList.mpr seed)
    omega
  · exact same ▸ ss

/-- All actual event arguments stay in a finite pool. The seed family may
mention additional values; deep sealing keeps those extra seed tuples out
of the completion. -/
theorem arguments_of_completed
    (F Old Start : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (learners values : List V) (anchor : V) (tag : Nat)
    (fresh : Fresh F tag) (total : ∀ p h a b, κ p h a b)
    (names : ∀ a ∈ learners, a ∈ values)
    (oldArgs : ArgumentsIn Old values) (startArgs : ArgumentsIn Start values)
    (Live : Set P) (seals : DeepSeals F.val.toList Start Live)
    {N : Model (signature V) P}
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor tag N.history)
    (valid : Environment B T κ 0 N)
    (startSub : Start.val ⊆ N.history.val)
    (newOnly : ∀ w ∈ N.history.val, w ∉ Old.val → w.place ∈ Live)
    (sequential : ∀ p ∈ Live, isSequential p N.history.val)
    (proposals : ∀ w ∈ N.history.val, ∀ v : V,
      w.event = .some ⟨.propose,[v]⟩ → w ∈ Old.val ∨ w ∈ Start.val) :
    ArgumentsIn N.history values := by
  have propMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (label : w.event = .some ⟨.propose,[v]⟩) :
      v ∈ values := by
    rcases proposals w member v label with old | start
    · exact oldArgs w old _ label v (by simp)
    · exact startArgs w start _ label v (by simp)
  have echoMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (label : w.event = .some (echoAtom tag v)) : v ∈ values := by
    obtain ⟨s,hs,sl⟩ := (echo_rule fresh rules member label).1
    exact propMember (N.history.time_subset member s hs) sl
  have readyMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (label : w.event = .some (readyAtom tag v)) : v ∈ values := by
    obtain ⟨a,_,Q,hQ,cert⟩ := ready_rule fresh rules member label
    obtain ⟨q,hq⟩ := Semifilter.quorum_nonempty hQ
    obtain ⟨e,he,_,el⟩ := cert q hq
    exact echoMember (N.history.time_subset member e he) el
  have fastMember {w : World P (signature V).EventType} {v : V}
      (member : w ∈ N.history.val) (guard : CanFast w.time v) : v ∈ values := by
    obtain ⟨Q,hQ⟩ := (T anchor).nonempty
    let observer : P := Classical.ofNonempty
    have edge : Correlated N (symbols 0).correlationSymb (finalWorld N observer) anchor anchor := by
      change corrOf (symbols 0).toBase N observer N.history.val anchor anchor
      rw [valid.2.2]
      exact total ..
    have qN : Q ∈ (N.learner anchor).quorums := by rw [valid.2.1]; exact hQ
    obtain ⟨q,_,seq⟩ := (sat_diamond_pair_iff N (finalWorld N observer) anchor anchor Formula.seq).mp
      (valid.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) edge) Q qN Q qN
    have seqPast : isSequential q w.time := isSequential_of_events_in
      (fun t ht _ => N.history.time_subset member t ht) seq
    obtain ⟨e,he,_,el⟩ := guard q seqPast
    exact echoMember (N.history.time_subset member e he) el
  intro w hw E label z hz
  cases rules w hw E label with
  | seed seed =>
    rcases seed_old_or_start F Old Start N.history Live seals startSub newOnly sequential hw seed with old | start
    · exact oldArgs w old E label z hz
    · exact startArgs w start E label z hz
  | proposal v prop =>
    have same := MaybeEvent.some.inj (prop.symm.trans label)
    have member : z = v := by simpa [← same] using hz
    exact member ▸ propMember hw prop
  | echo v lab proposed _ _ _ =>
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = v := by simpa [← same,echoAtom] using hz
    exact member ▸ echoMember hw lab
  | ready v lab _ _ =>
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = v := by simpa [← same,readyAtom] using hz
    exact member ▸ readyMember hw lab
  | slow a v lab _ good cert =>
    obtain ⟨Q,hQ,acks⟩ := cert
    obtain ⟨q,hq⟩ := Semifilter.quorum_nonempty hQ
    obtain ⟨e,he,_,el⟩ := acks q hq
    have value := readyMember (N.history.time_subset hw e he) el
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = a ∨ z = v := by simpa [← same] using hz
    exact member.elim (fun eq => eq ▸ names a good) (fun eq => eq ▸ value)
  | fast a v lab good guard =>
    have value := fastMember hw guard
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    have member : z = a ∨ z = v := by simpa [← same] using hz
    exact member.elim (fun eq => eq ▸ names a good) (fun eq => eq ▸ value)
  | startup lab _ =>
    have same := MaybeEvent.some.inj (lab.symm.trans label)
    simp [← same,startupAtom] at hz

end Completion

variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

namespace ValuePool

theorem complete
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (names : ∀ a ∈ learners, a ∈ values)
    (oldArgs : ArgumentsIn M.history values)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      (∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩) ∧ ArgumentsIn N.history values := by
  have inputsOld : ∀ w ∈ M.history.val, ∀ v : V,
      w.event = .some ⟨.propose,[v]⟩ → v ∈ values :=
    fun w hw v label => oldArgs w hw _ label v (by simp)
  obtain ⟨Start,good,visible,new,sub⟩ := SeedClass.Completion.ordinary_initial
    (Step F T κ B (fun a => a ∈ learners) anchor (freshTag F)) F M.history participants allP
    values inputsOld rules Live
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨H,ps,saturated,frame,fair⟩ :=
    terminal_from_sealed F M.history Start T κ B participants allP values learners
      anchor (freshTag F) clean (freshTag_spec clean) exposure stable total checks rules oldValid Live
      sequential good visible (fun w hw old => (new w hw old).1) (by
        intro d hd df a v label _
        obtain ⟨s,hs,proposal⟩ := seedInput d df a v label
        exact ⟨s,sub s (M.history.time_subset hd s hs),proposal⟩)
  have args := arguments_of_completed F M.history Start T κ B learners values
    anchor (freshTag F) (freshTag_spec clean) total names oldArgs
    (start_arguments oldArgs (fun w hw old => Or.inl (new w hw old).2))
    Live good.seals frame.rules frame.valid
    (fun w hw => frame.saturated w (saturated.subset w hw)) (fun w hw fresh => (frame.control w hw fresh).1)
    (fun p hp => (frame.sequential p).mpr (sequential p hp)) frame.proposals
  refine ⟨_,frame.rules,fair,frame.valid,valid.2.1.symm,frame.valid.2.2.trans valid.2.2.symm,
    frame.marks,frame.old,?_,args⟩
  intro w hw fresh
  refine ⟨(frame.control w hw fresh).1,?_⟩
  intro v label
  rcases frame.proposals w hw v label with old | start
  · exact fresh old
  · cases (new w start fresh).2.symm.trans label

theorem complete_hidden
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F) (seedInput : SeedInput F)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (names : ∀ a ∈ learners, a ∈ values)
    (oldArgs : ArgumentsIn M.history values)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (sequential : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ w ∈ M.history.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ M.history.val, w.place ∈ Live → w ∈ Vis) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      (∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis) ∧ ArgumentsIn N.history values := by
  have inputsOld : ∀ w ∈ M.history.val, ∀ v : V,
      w.event = .some ⟨.propose,[v]⟩ → v ∈ values :=
    fun w hw v label => oldArgs w hw _ label v (by simp)
  obtain ⟨Start,good,own,new,oldVisible,proposed⟩ := SeedClass.Completion.hidden_initial
    (Step F T κ B (fun a => a ∈ learners) anchor (freshTag F)) (fun _ v label => .proposal v label)
    F M.history participants allP values inputsOld rules Live Vis down visible
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨H,ps,saturated,frame,fair⟩ :=
    terminal_from_sealed F M.history Start T κ B participants allP values learners
      anchor (freshTag F) clean (freshTag_spec clean) exposure stable total checks rules oldValid Live
      sequential good own (fun w hw old => (new w hw old).1) (by
        intro d hd df a v label live
        obtain ⟨s,sd,sl⟩ := seedInput d df a v label
        exact proposed live v (inputsOld s (M.history.time_subset hd s sd) v sl))
  have args := arguments_of_completed F M.history Start T κ B learners values
    anchor (freshTag F) (freshTag_spec clean) total names oldArgs
    (start_arguments oldArgs (fun w hw old => (new w hw old).2))
    Live good.seals frame.rules frame.valid
    (fun w hw => frame.saturated w (saturated.subset w hw)) (fun w hw fresh => (frame.control w hw fresh).1)
    (fun p hp => (frame.sequential p).mpr (sequential p hp)) frame.proposals
  refine ⟨_,frame.rules,fair,frame.valid,valid.2.1.symm,frame.valid.2.2.trans valid.2.2.symm,
    frame.marks,frame.old,?_,args⟩
  intro w hw fresh
  exact ⟨(frame.control w hw fresh).1,
    fun u hu old => oldVisible u ((frame.control w hw fresh).2 u hu old) old⟩

end ValuePool

theorem complete
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩ := by
  obtain ⟨N,run,fair,env,top,corr,marks,sub,control,_⟩ :=
    ValuePool.complete F T κ B participants allP values learners anchor exposure stable total
      checks clean seedInput M rules valid (fun a _ => allV a) (fun _ _ _ _ v _ => allV v)
      Live sequential
  exact ⟨N,run,fair,env,top,corr,marks,sub,control⟩

theorem complete_hidden
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F) (seedInput : SeedInput F)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (sequential : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ w ∈ M.history.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ M.history.val, w.place ∈ Live → w ∈ Vis) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  obtain ⟨N,run,fair,env,top,corr,marks,sub,control,_⟩ :=
    ValuePool.complete_hidden F T κ B participants allP values learners anchor exposure stable
      total checks clean seedInput M rules valid (fun a _ => allV a) (fun _ _ _ _ v _ => allV v)
      Live Vis sequential down visible
  exact ⟨N,run,fair,env,top,corr,marks,sub,control⟩

def protocol
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) : Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history
  env := Environment B T κ 0
  fair := Fair learners
  fair_sequential := by
    intro M fair p live
    exact thyLive_liveSeq fair.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) live
  fair_observes := by
    intro M fair p live w hw A label liveW
    have knowledge := thyLive_knowledgeDiamond fair.1 [] (.ofEvent A) (.event A)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have known : ⟪finalWorld M p⟫ ⊨[M]
        ⤒ᶠ (♢ᶠ↓[[]] ((symbols 0).toBase.live ∧ᶠ .ofEvent A)) := by
      apply (Sat.atEnd ..).mpr
      exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w liveW (ofEvent_iff.mpr ⟨label,hw⟩)⟩
    obtain ⟨e,he,author,seen⟩ := (Sat.sometime ..).mp (knowledge known live)
    exact ⟨e,he,author,observedAt_iff.mpr seen⟩
  local_closure := by
    intro M all w hw A label
    obtain ⟨N,run,_,_,mem⟩ := all w hw A label
    exact run w mem A label
  propose_free := by
    intro M N run _ _ w v label added t ht A lab
    rcases (added t).mp ht with old | rfl
    · exact run t old A lab
    · exact .proposal v label
  fair_completion := complete F T κ B participants allP values allV learners anchor
    exposure stable total checks clean seedInput

theorem protocol_correct
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) (early : SeedAgreement F T κ B) :
    HBB4.Local.CorrectOn
      (protocol F T κ B participants allP values allV learners anchor exposure stable total checks clean seedInput)
      (fun a => a ∈ learners) := by
  refine ⟨?_,?_,?_⟩
  · intro M run env _ _ _ _ _ left right
    exact agreement (freshTag_spec clean) early exposure stable participants allP total run env left right
  · intro M _ _ fair b v member quorum unique seen
    exact fair.2.1 b member v ⟨quorum,unique,seen⟩
  · intro M _ _ fair a b v member edge quorum delivery
    exact fair.2.2.1 a b v member edge quorum delivery

theorem protocol_hiding
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) :
    (protocol F T κ B participants allP values allV learners anchor exposure stable total checks clean seedInput).HidingCompletion :=
  complete_hidden F T κ B participants allP values allV learners anchor exposure stable total checks clean
    seedInput

theorem protocol_preserves_seed
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) :
    SeedPermissions
      (protocol F T κ B participants allP values allV learners anchor exposure stable total checks clean seedInput)
      T κ F := by
  intro w hw A _
  exact ⟨PaddedEcho.run T κ ∅ F,fun _ ht _ _ => .seed ht,rfl,PaddedEcho.run_corr ..,hw⟩

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

theorem protocol_fastGuarantees
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F) (seedInput : SeedInput F) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0)
      (protocol F T κ B participants allP values allV learners anchor exposure stable total checks clean seedInput)
      (fun a => a ∈ learners) := by
  constructor
  · intro M rules w hw a v hv
    obtain ⟨label,member⟩ := ofEvent_iff.mp hv
    exact (HubFast.fast_permission_iff hw v).mp (fast_rule clean rules member label).2
  · intro M rules valid a b v u _ _ left right
    exact fast_agreement clean (freshTag_spec clean) exposure stable participants allP total rules valid left right
  · intro M _ _ fair a b v member _ _ quorum delivery p live
    exact fair.2.2.2.1 a b v member quorum delivery p live
  · intro M fair p live t ht author a member v guard
    exact fair.2.2.2.2.1 p live t ht author a member v guard
  · intro M _ fair allLive unique a member v proposed p
    exact fair.2.2.2.2.2 allLive unique a member v proposed p

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_fastGuarantees

end ModalDistribution.LowerBound.SeedReady.Fast
