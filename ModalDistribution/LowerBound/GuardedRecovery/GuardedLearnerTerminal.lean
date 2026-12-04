import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerRows
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerInitialProgress
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerLateCascade
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerCascade
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerCompletionExtras
import ModalDistribution.LowerBound.SeedCompiler.SeedClassFastTerminal
import ModalDistribution.LowerBound.SeedCompiler.SeedClassTerminal
import ModalDistribution.LowerBound.ExposureOptimum.HonestExposureProvenance

/-! # Terminal fairness from a finite per-history value pool

No list enumerating the entire value type is assumed. The finite pool is the
arguments of the old and initial visible histories, together with the finite
protected learner list. The original local rules and guard premises are retained.
The finite anchor history and the supported recovery rows remain parameters.
With public echoes and fast deliveries present and no fast delivery in the
seed, the run also meets the fast obligations.

Finite saturation is performed between canonical null layers. The retained
old history supplies the original global environment; the visible normalized
history supplies every newly scheduled proper action.
-/

namespace ModalDistribution.LowerBound.GuardedLearner.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension FiniteContinuationReachability SeedFamilySafety
open GuardedLearnerFast.ValuePool
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

theorem terminal
    (cfg : Config P V) (A Old Start : Hist P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V)
    (learnerEq : ∀ b, b ∈ cfg.learners ↔ b ∈ learners)
    (fresh : Fresh cfg) (full : ∀ C, C ∈ cfg.rows) (bound : ∀ b ∈ cfg.learners, cfg.rank b ≤ cfg.ceiling)
    (exposure : ExposureBased cfg.correlation)
    (stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget)
    (anchors : Anchors cfg A) (live : List P) (laws : GuardLaws cfg A live)
    (oldRules : Rules cfg Old)
    (oldValid : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ Old))
    (oldSequential : ∀ p ∈ live, isSequential p Old.val)
    (initial : Good cfg A Old Start live Start)
    (nonempty : ∃ w, w ∈ Start.val)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val)
    (startNew : ∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ live)
    (seedSeen : ∀ d ∈ Old.val, cfg.seed.member d → ∀ a v : V,
      d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      (∃ b ∈ cfg.learners, HonestExposureProvenance.EmptyRelated cfg.correlation a b) →
      (∃ p, p ∈ live) → PaddedEcho.Proposed Start.val v) :
    ∃ N : Model (signature V) P,
      Rules cfg N.history ∧ SeedClass.Completion.Fair learners N ∧
      (cfg.fast = true → NoFastSeed cfg → SeedClass.Fast.Completion.Fair learners N) ∧
      Environment cfg.budget cfg.topology cfg.correlation 0 N ∧
      N.learner = cfg.topology ∧ corrOf (symbols 0).toBase N = cfg.correlation ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ live) ∧
      Old.val ⊆ N.history.val ∧
      (∀ p, isSequential p N.history.val ↔ isSequential p Old.val) ∧
      (∀ w ∈ N.history.val, w ∉ Old.val → w.place ∈ live ∧
        ∀ u, u ≪ w → u ∈ Old.val → u ∈ Start.val) ∧
      (∀ w ∈ N.history.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ →
        w ∈ Old.val ∨ w ∈ Start.val) ∧
      ArgumentsIn N.history (arguments Old ++ arguments Start ++ learners) := by
  classical
  let values := arguments Old ++ arguments Start ++ learners
  let classes := rowClasses cfg participants learners
  have namesIn : ∀ a ∈ learners, a ∈ values := by
    intro a member
    simp [values,member]
  have oldArguments : ArgumentsIn Old values := (arguments_cover Old).mono (by
    intro v member
    simp [values,member])
  have startArguments : ArgumentsIn Start values := (arguments_cover Start).mono (by
    intro v member
    simp [values,member])
  obtain ⟨H,good,⟨G,goodG,nonemptyG,rfl⟩,argsH,sat⟩ :=
    saturated_on cfg A Old Start live participants allP learners values classes namesIn
      (fun C _ => full C) anchors
      initial startArguments nonempty visible
  let H := normalized A G live
  let C := ObservationClosure.twice H live
  let Live : Set P := fun p => p ∈ live
  let N := PaddedEcho.run cfg.topology cfg.correlation Live (unionHist Old C)
  have hC : H.val ⊆ C.val := ObservationClosure.subset_twice H live
  have cN : C.val ⊆ N.history.val := fun _ hw => mem_unionHist.mpr (Or.inr hw)
  have hN : H.val ⊆ N.history.val := fun _ hw => cN _ (hC _ hw)
  have oldN : Old.val ⊆ N.history.val := fun _ hw => mem_unionHist.mpr (Or.inl hw)
  have own (w : World P (signature V).EventType) (hw : w ∈ Old.val) (member : w.place ∈ live) :
      w ∈ H.val := good.subset w (visible w hw member)
  have same (p : P) : isSequential p N.history.val ↔ isSequential p Old.val :=
    (HiddenObservation.union_twice_sequential_iff own).trans (good.sequential p)
  have validN : Environment cfg.budget cfg.topology cfg.correlation 0 N :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable oldValid
      rfl (PaddedEcho.run_corr ..) (fun p => (same p).mpr)
  have rulesN : Rules cfg N.history := by
    intro w hw E label
    rcases mem_unionHist.mp hw with old | newer
    · exact oldRules w old E label
    · exact good.rules w (ObservationClosure.twice_atom_original newer label) E label
  have liveVisible : ∀ w ∈ N.history.val, w.place ∈ live → w ∈ C.val := by
    intro w hw member
    rcases mem_unionHist.mp hw with old | newer
    · exact hC w (own w old member)
    · exact newer
  have liveAtom : ∀ w ∈ N.history.val, w.place ∈ live → ∀ E,
      w.event = .some E → w ∈ H.val := by
    intro w hw member E label
    exact ObservationClosure.twice_atom_original (liveVisible w hw member) label
  have seqN : ∀ p ∈ live, isSequential p N.history.val :=
    fun p hp => (same p).mpr (oldSequential p hp)
  have thyLive : Theory.Valid (M := N) (ThyLive (symbols 0).liveSymb) :=
    HiddenObservation.thyLive cN (fun w => PaddedEcho.run_live _ _ Live _ w) liveVisible seqN
  have marks (p : P) (h : PreHistory P (signature V).EventType) :
      IsLive (symbols 0).toBase N p h ↔ p ∈ live := PaddedEcho.run_live _ _ Live _ (p,†,h)
  have argumentsN : ArgumentsIn N.history values := oldArguments.union argsH.twice
  have ctx : Context cfg A G live participants N learners values classes :=
    ⟨fresh,exposure,stable,allP,laws,anchors.1,goodG.initial,nonemptyG,
      rulesN,validN,hN,seqN,liveAtom,sat,fun a member => (learnerEq a).mp member,
      argumentsN,fun p a member => rowClasses_complete cfg exposure participants allP learners H p
        ((learnerEq a).mp member),bound⟩
  have finish {b v : V} (present : ∀ p ∈ live, Present cfg H p (.deliver b v)) :
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro p hp
    obtain ⟨w,hw,author,label⟩ := present p ((marks p _).mp hp)
    exact ⟨w,hN w hw,author,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩
  have happy : ∀ b ∈ learners, ∀ v, PaddedEcho.HappyCase N b v →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro b member v hh
    obtain ⟨quorum,unique,e,he,le,s,hs,ls⟩ := hh
    obtain ⟨Q,hQ,qlive⟩ := quorum
    have qLive : ∀ p ∈ Q, p ∈ live := fun p hq => (marks p _).mp (qlive p hq)
    have eC := liveVisible e he ((marks _ _).mp le)
    have sH : s ∈ H.val := ObservationClosure.twice_atom_original
      (C.time_subset eC s hs) (ofEvent_iff.mp ls).1
    have prop : PaddedEcho.Proposed H.val v := ⟨s,sH,(ofEvent_iff.mp ls).1⟩
    obtain ⟨u,_,one⟩ := unique
    have valueV := one v ⟨s,hN s sH,ofEvent_iff.mpr ⟨(ofEvent_iff.mp ls).1,hN s sH⟩⟩
    have onlyProps : ∀ w ∈ H.val, ∀ t : V, w.event = .some ⟨.propose,[t]⟩ → t = v := by
      intro w hw t label
      exact (one t ⟨w,hN w hw,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩).trans valueV.symm
    exact finish (ctx.happy ((learnerEq b).mpr member) prop onlyProps hQ qLive)
  have cascade : ∀ a b v, b ∈ learners →
      (∀ p, Correlated N (symbols 0).correlationSymb (finalWorld N p) a b) →
      (∃ Q ∈ (N.learner b).quorums, ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val) →
      Occurs N ((symbols 0).toBase.deliver a v) →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro a b v member edge quorum delivery
    have targetMember := (learnerEq b).mpr member
    obtain ⟨Q,hQ,qlive⟩ := quorum
    have qLive : ∀ p ∈ Q, p ∈ live := fun p hq => (marks p _).mp (qlive p hq)
    obtain ⟨d,hd,delivery⟩ := delivery
    have label := (ofEvent_iff.mp delivery).1
    rcases permitted_or_seed cfg rulesN hd (act := .deliver a v) label with seed | permission
    · have dOld : d ∈ Old.val := by
        rcases mem_unionHist.mp hd with old | newer
        · exact old
        · exact good.early d (ObservationClosure.twice_atom_original newer label) seed a v label
      obtain ⟨r,hr,_⟩ := (cfg.topology b).pairwiseInter hQ hQ
      let observer : P := Classical.ofNonempty
      have emptyRelated := HonestExposureProvenance.emptyRelated_of_edge exposure stable participants allP
        validN ((correlated_iff validN.2.2 (finalWorld N observer) a b).mp (edge observer))
      have propStart := seedSeen d dOld seed a v label ⟨b,targetMember,emptyRelated⟩ ⟨r,qLive r hr⟩
      have propH : PaddedEcho.Proposed H.val v := by
        obtain ⟨s,hs,ls⟩ := propStart
        exact ⟨s,good.subset s hs,ls⟩
      exact finish (ctx.seed_cascade seed hd label targetMember edge (Or.inl propH) hQ qLive)
    · exact finish (ctx.late_cascade hd permission.2
        (ctx.value_of_label hd label (List.mem_cons_of_mem _ List.mem_cons_self)) targetMember edge hQ qLive)
  have fastCascade (clean : NoFastSeed cfg) : ∀ a b v, b ∈ learners →
      (∃ Q ∈ (N.learner b).quorums, ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val) →
      Occurs N ((symbols 0).deliverFast a v) →
      ∀ p, IsLive (symbols 0).toBase N p N.history.val →
        OccursAt N p ((symbols 0).toBase.deliver b v) := by
    intro a b v member quorum delivery
    obtain ⟨Q,hQ,qlive⟩ := quorum
    exact finish (ctx.fast_cascade clean ((learnerEq b).mpr member) delivery hQ
      (fun p hp => (marks p _).mp (qlive p hp)))
  have fastForward (fast : cfg.fast = true) : ∀ p, IsLive (symbols 0).toBase N p N.history.val →
      ∀ t ∈ N.history.val, t.place = p → ∀ a ∈ learners, ∀ v,
        (⟪t⟫ ⊨[N] (symbols 0).seqEchoes v) →
          OccursAt N p ((symbols 0).deliverFast a v) := by
    intro p hp t ht author a member v echoes
    have liveP := (marks p _).mp hp
    have tC := liveVisible t ht (author ▸ liveP)
    have sequentialPast (q : P) (sequential : isSequential q H.val) : isSequential q t.time :=
      isSequential_of_events_in (fun e he _ => C.time_subset tC e he)
        (ObservationClosure.sequential_twice_iff.mpr sequential)
    have echoVisible : ∀ e ∈ t.time, ∀ u : V,
        e.event = .some ⟨.echo,[u]⟩ → e ∈ H.val := by
      intro e before u label
      exact ObservationClosure.twice_atom_original (C.time_subset tC e before) label
    obtain ⟨w,hw,place,label⟩ := ctx.fast_forward fast liveP ht sequentialPast echoVisible
      ((learnerEq a).mpr member) echoes
    exact ⟨w,hN w hw,place,ofEvent_iff.mpr ⟨label,hN w hw⟩⟩
  have fastHappy (fast : cfg.fast = true) : (∀ p, IsLive (symbols 0).toBase N p N.history.val) →
      UniqueOccurrence N (symbols 0).toBase.propose → ∀ a ∈ learners, ∀ v,
        Occurs N ((symbols 0).toBase.propose v) → ∀ p,
          OccursAt N p ((symbols 0).deliverFast a v) := by
    intro allLive unique a member v proposed p
    have everyone (q : P) : q ∈ live := (marks q _).mp (allLive q)
    obtain ⟨s,hs,sl⟩ := proposed
    have label := (ofEvent_iff.mp sl).1
    have prop : PaddedEcho.Proposed H.val v :=
      ⟨s,liveAtom s hs (everyone s.place) _ label,label⟩
    obtain ⟨u,_,one⟩ := unique
    have valueV := one v ⟨s,hs,sl⟩
    have onlyProps : ∀ w ∈ H.val, ∀ t : V, w.event = .some ⟨.propose,[t]⟩ → t = v := by
      intro w hw t lab
      exact (one t ⟨w,hN w hw,ofEvent_iff.mpr ⟨lab,hN w hw⟩⟩).trans valueV.symm
    obtain ⟨w,hw,place,fastLabel⟩ :=
      ctx.fast_happy fast ((learnerEq a).mpr member) everyone prop onlyProps p
    exact ⟨w,hN w hw,place,ofEvent_iff.mpr ⟨fastLabel,hN w hw⟩⟩
  have oldInC : ∀ w ∈ C.val, w ∈ Old.val → w ∈ Start.val := by
    intro w hw old
    by_cases prior : w ∈ H.val
    · exact good.oldVisible w prior old
    · exact visible w old (ObservationClosure.twice_new hw prior).1
  refine ⟨N,rulesN,⟨thyLive,happy,cascade⟩,
    fun fast clean => ⟨thyLive,happy,cascade,fastCascade clean,fastForward fast,fastHappy fast⟩,
    validN,rfl,PaddedEcho.run_corr ..,
    marks,oldN,same,?_,?_,argumentsN⟩
  · intro w hw freshW
    have wc : w ∈ C.val := (mem_unionHist.mp hw).resolve_left freshW
    refine ⟨?_,fun u hu old => oldInC u (C.time_subset wc u hu) old⟩
    by_cases prior : w ∈ H.val
    · by_cases start : w ∈ Start.val
      · exact startNew w start freshW
      · exact (good.newOnly w prior start).1
    · exact (ObservationClosure.twice_new wc prior).1
  · intro w hw v label
    rcases mem_unionHist.mp hw with old | newer
    · exact Or.inl old
    · have prior := ObservationClosure.twice_atom_original newer label
      by_cases start : w ∈ Start.val
      · exact Or.inr start
      · exact ((good.newOnly w prior start).2 v label).elim

/-- info: 'ModalDistribution.LowerBound.GuardedLearner.Completion.terminal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminal

end ModalDistribution.LowerBound.GuardedLearner.Completion
