import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedProjection
import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileOrder

/-! # A required hidden seed cascade is safe against every seed

Once the live participants have null seals deeper than a fixed finite seed
family, a hiding completion cannot exclude further seed grafts. Agreement
therefore forces every required cascade value to pass the finite seed-safety
test at the visible prefix. This is a necessary property of an arbitrary
correct protocol, not a claim that the safety test alone defines a protocol.
-/

namespace ModalDistribution.LowerBound.ExposureSeedSafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Each test grafts the exact causal cone of one seed delivery. The budget
function and the original environment are retained unchanged. -/
def Safe (F H : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (a v : V) : Prop :=
  ∀ d (hd : d ∈ F.val) b u, d.event = .some ⟨.deliverSlow,[b,u]⟩ →
    let C := coneHist F d hd
    let M := PaddedEcho.run T κ ∅ (unionHist H C)
    Environment B T κ 0 M →
    (∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b) → v = u

/-- Enlarging a visible history cannot invalidate an already safe value.
The proof uses the original exposure-environment stability assumption. -/
theorem safe_mono
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H J : History P (signature V).EventType} (sub : H.val ⊆ J.val)
    {a v : V} (safe : Safe F H T κ B a v) : Safe F J T κ B a v := by
  intro d hd b u label
  dsimp only
  intro valid edge
  have keep (p : P) :
      isSequential p (unionHist J (coneHist F d hd)).val →
      isSequential p (unionHist H (coneHist F d hd)).val := by
    apply isSequential_of_events_in
    intro w hw _
    exact (mem_unionHist.mp hw).elim
      (fun old => mem_unionHist.mpr (Or.inl (sub w old)))
      (fun early => mem_unionHist.mpr (Or.inr early))
  have env : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d hd))) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable
      valid rfl (PaddedEcho.run_corr ..) keep
  apply safe d hd b u label env
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d hd))) p
    (unionHist H (coneHist F d hd)).val a b
  rw [PaddedEcho.run_corr]
  apply ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
    valid keep p p
  have old := edge p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist J (coneHist F d hd))) p
    (unionHist J (coneHist F d hd)).val a b at old
  rwa [PaddedEcho.run_corr] at old

/-- A safe value agrees with every seed decision already present in a valid
history, whenever the requested learners are correlated in that history. -/
theorem safe_agrees_with_seed
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H J : History P (signature V).EventType}
    (sub : H.val ⊆ J.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ J))
    {a b v u : V} (safe : Safe F H T κ B a v)
    (edge : ∀ p, κ p J.val a b)
    {d : World P (signature V).EventType} (seed : d ∈ F.val) (mem : d ∈ J.val)
    (label : d.event = .some ⟨.deliverSlow,[b,u]⟩) : v = u := by
  have within : (unionHist H (coneHist F d seed)).val ⊆ J.val := by
    intro w hw
    rcases mem_unionHist.mp hw with old | early
    · exact sub w old
    · rcases mem_coneHist.mp early with rfl | before
      · exact mem
      · exact J.time_subset mem w before
  have keep (p : P) : isSequential p J.val →
      isSequential p (unionHist H (coneHist F d seed)).val :=
    isSequential_of_events_in (fun _ hw _ => within _ hw)
  have env : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d seed))) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable
      valid rfl (PaddedEcho.run_corr ..) keep
  apply safe d seed b u label env
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d seed))) p
    (unionHist H (coneHist F d seed)).val a b
  rw [PaddedEcho.run_corr]
  exact ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
    valid keep p p (edge p)

private theorem graft_execution
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    {F H C : History P (signature V).EventType}
    (seed : SeedPermissions Proto T κ F)
    (source : PaddedEcho.run T κ ∅ H ∈ Proto.executions)
    (within : C.val ⊆ F.val) :
    PaddedEcho.run T κ ∅ (unionHist H C) ∈ Proto.executions := by
  apply Proto.local_closure
  intro w hw A label
  rcases mem_unionHist.mp hw with old | early
  · exact ⟨PaddedEcho.run T κ ∅ H,source,rfl,
      (PaddedEcho.run_corr ..).trans (PaddedEcho.run_corr ..).symm,old⟩
  · obtain ⟨M,exec,topology,correlation,mem⟩ := seed w (within w early) A label
    exact ⟨M,exec,topology,correlation.trans (PaddedEcho.run_corr ..).symm,mem⟩

omit [Nonempty P] in
private theorem cone_within {F : History P (signature V).EventType}
    {d : World P (signature V).EventType} (hd : d ∈ F.val) :
    (coneHist F d hd).val ⊆ F.val := by
  intro w hw
  rcases mem_coneHist.mp hw with rfl | before
  · exact hd
  · exact F.time_subset hd w before

/-- Any permitted late delivery after a sealed prefix is safe against the
fixed seed family. The extension itself need not be fair. -/
theorem safe_of_sealed_extension
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (agreement : Proto.Agreement)
    (environment : Proto.env = Environment B T κ 0)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F H J : History P (signature V).EventType)
    (seed : SeedPermissions Proto T κ F)
    (execJ : PaddedEcho.run T κ ∅ J ∈ Proto.executions)
    (Live : Set P) (seals : DeepSeals F.val.toList H Live)
    (hSub : H.val ⊆ J.val)
    (newLive : ∀ w ∈ J.val, w ∉ H.val → w.place ∈ Live)
    (jSeq : ∀ p ∈ Live, isSequential p J.val)
    {b v : V}
    (decision : ∃ out ∈ J.val, out.event = .some ⟨.deliverSlow,[b,v]⟩) :
    Safe F H T κ B b v := by
  obtain ⟨out,outJ,labelOut⟩ := decision
  intro d hd c u label
  dsimp only
  intro envD edgeD
  let D := coneHist F d hd
  let G := PaddedEcho.run T κ ∅ (unionHist J D)
  have dWithin : D.val ⊆ F.val := cone_within hd
  have gExec : G ∈ Proto.executions := graft_execution Proto T κ seed execJ dWithin
  have gEnv : Proto.env G := by
    rw [environment]
    exact (graft_environment_iff exposure stable seals
      (fun w hw => mem_toList.mpr (dWithin w hw)) hSub newLive jSeq ∅).mp envD
  have gEdge : ∀ q, Correlated G (symbols 0).correlationSymb (finalWorld G q) b c := by
    intro q
    change corrOf (symbols 0).toBase G q G.history.val b c
    rw [show corrOf (symbols 0).toBase G = κ from PaddedEcho.run_corr ..]
    have corrEq := graft_correlation_eq (κ := κ) exposure seals
      (fun w hw => mem_toList.mpr (dWithin w hw)) hSub newLive jSeq q
    change κ q (unionHist J D).val b c
    rw [← corrEq]
    have old := edgeD q
    change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H D)) q
      (unionHist H D).val b c at old
    rwa [PaddedEcho.run_corr] at old
  have outG : out ∈ G.history.val := mem_unionHist.mpr (Or.inl outJ)
  have dG : d ∈ G.history.val := mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inl rfl)))
  exact agreement G gExec gEnv b c v u gEdge
    ⟨out,outG,ofEvent_iff.mpr ⟨labelOut,outG⟩⟩
    ⟨d,dG,ofEvent_iff.mpr ⟨label,dG⟩⟩

/-- This conclusion holds for the whole exposure class, including changing
correlation rows. The target learner's safety is derived directly from its
required cascade; safety is not transferred along a correlation edge. -/
theorem safe_of_hidden_seed_cascade
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V)
    (correct : HBB4.Local.CorrectOn Proto learners)
    (hide : Proto.HidingCompletion)
    (environment : Proto.env = Environment B T κ 0)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F H C : History P (signature V).EventType)
    (seed : SeedPermissions Proto T κ F)
    (source : PaddedEcho.run T κ ∅ H ∈ Proto.executions)
    (within : C.val ⊆ F.val) (Live : Set P)
    (seals : DeepSeals F.val.toList H Live)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H C)))
    (liveSequential : ∀ p ∈ Live, isSequential p (unionHist H C).val)
    (visible : ∀ w ∈ C.val, w.place ∈ Live → w ∈ H.val)
    {a b v : V} (member : b ∈ learners)
    (edge : ∀ p, κ p (unionHist H C).val a b)
    (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live)
    (decision : ∃ d ∈ C.val, d.event = .some ⟨.deliverSlow,[a,v]⟩) :
    Safe F H T κ B b v := by
  classical
  let M := PaddedEcho.run T κ ∅ (unionHist H C)
  have execM : M ∈ Proto.executions := graft_execution Proto T κ seed source within
  have envM : Proto.env M := environment ▸ valid
  have visibleAll : ∀ w ∈ M.history.val, w.place ∈ Live → w ∈ H.val := by
    intro w hw hp
    exact (mem_unionHist.mp hw).elim id (fun hc => visible w hc hp)
  obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
    hide M execM envM Live (fun w => w ∈ H.val) liveSequential
      (fun w _ hw u hu => H.time_subset hw u hu) visibleAll
  have topologyN : N.learner = T := topN
  have correlationN : corrOf (symbols 0).toBase N = κ :=
    corrN.trans (PaddedEcho.run_corr ..)
  have seqN (p : P) (hp : p ∈ Live) : isSequential p N.history.val :=
    Proto.fair_sequential N fairN p ((marks p N.history.val).mpr hp)
  have keep (p : P) : isSequential p M.history.val → isSequential p N.history.val := by
    intro seq
    by_cases hp : p ∈ Live
    · exact seqN p hp
    · apply isSequential_of_events_in (H' := M.history.val) _ seq
      intro w hw author
      apply Classical.byContradiction
      intro fresh
      exact hp (author ▸ (control w hw fresh).1)
  have same (p : P) : isSequential p N.history.val ↔ isSequential p M.history.val :=
    ⟨fun seq => isSequential_of_events_in (fun _ hw _ => sub _ hw) seq, keep p⟩
  have edgeN : ∀ p, Correlated N (symbols 0).correlationSymb (finalWorld N p) a b := by
    intro p
    change corrOf (symbols 0).toBase N p N.history.val a b
    rw [correlationN,exposure p N.history.val M.history.val same]
    exact edge p
  obtain ⟨Q,qQ,qLive⟩ := quorum
  have liveQN : ∃ Q ∈ (N.learner b).quorums,
      ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val := by
    refine ⟨Q,topologyN.symm ▸ qQ,?_⟩
    exact fun p hp => (marks p N.history.val).mpr (qLive hp)
  have decisionN : Occurs N ((symbols 0).toBase.deliver a v) := by
    obtain ⟨d,hd,label⟩ := decision
    have mem : d ∈ N.history.val := sub d (mem_unionHist.mpr (Or.inr hd))
    exact ⟨d,mem,ofEvent_iff.mpr ⟨label,mem⟩⟩
  obtain ⟨p,hp,_⟩ := (T b).pairwiseInter qQ qQ
  obtain ⟨out,hout,author,labelOut⟩ :=
    correct.2.2 N execN envN fairN a b v member edgeN liveQN decisionN p
      ((marks p N.history.val).mpr (qLive hp))
  let retain (w : World P (signature V).EventType) := w ∈ H.val ∨ w ∉ M.history.val
  have down : ∀ w ∈ N.history.val, retain w → ∀ u ∈ w.time, retain u := by
    intro w hw retained u hu
    rcases retained with old | fresh
    · exact Or.inl (H.time_subset old u hu)
    · by_cases oldU : u ∈ M.history.val
      · exact Or.inl ((control w hw fresh).2 u hu oldU)
      · exact Or.inr oldU
  let J := filterHist N.history retain down
  have jSub : J.val ⊆ N.history.val := fun _ hw => (mem_filterHist.mp hw).1
  have hSub : H.val ⊆ J.val := by
    intro w hw
    exact mem_filterHist.mpr ⟨sub w (mem_unionHist.mpr (Or.inl hw)),Or.inl hw⟩
  have newLive : ∀ w ∈ J.val, w ∉ H.val → w.place ∈ Live := by
    intro w hw fresh
    obtain ⟨hn,retained⟩ := mem_filterHist.mp hw
    rcases retained with old | old
    · exact (fresh old).elim
    · exact (control w hn old).1
  have jSeq : ∀ p ∈ Live, isSequential p J.val :=
    fun p hp => isSequential_of_events_in (fun _ hw _ => jSub _ hw) (seqN p hp)
  have outJ : out ∈ J.val := by
    apply mem_filterHist.mpr
    refine ⟨hout,?_⟩
    by_cases old : out ∈ M.history.val
    · exact Or.inl (visibleAll out old (author ▸ qLive hp))
    · exact Or.inr old
  have execJ : PaddedEcho.run T κ ∅ J ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw A label
    exact ⟨N,execN,topologyN,correlationN.trans (PaddedEcho.run_corr ..).symm,jSub w hw⟩
  exact safe_of_sealed_extension Proto T κ B correct.1 environment exposure stable
    F H J seed execJ Live seals hSub newLive jSeq
    ⟨out,outJ,(ofEvent_iff.mp labelOut).1⟩

/-- The same finite safety test is forced by a one-value happy case. Ordinary
completion preserves the proposal values, so it cannot avoid this obligation
by adding a second input. -/
theorem safe_of_sealed_happy
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V)
    (correct : HBB4.Local.CorrectOn Proto learners)
    (environment : Proto.env = Environment B T κ 0)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F H : History P (signature V).EventType)
    (seed : SeedPermissions Proto T κ F)
    (source : PaddedEcho.run T κ ∅ H ∈ Proto.executions)
    (Live : Set P) (seals : DeepSeals F.val.toList H Live)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ H))
    (liveSequential : ∀ p ∈ Live, isSequential p H.val)
    {b v : V} (member : b ∈ learners)
    (quorum : ∃ Q ∈ (T b).quorums, Q ⊆ Live)
    (unique : ∀ s ∈ H.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v)
    (seen : ∃ e ∈ H.val, e.place ∈ Live ∧
      ∃ s ∈ e.time, s.event = .some ⟨.propose,[v]⟩) :
    Safe F H T κ B b v := by
  let M := PaddedEcho.run T κ ∅ H
  obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
    Proto.fair_completion M source (environment ▸ valid) Live liveSequential
  have topologyN : N.learner = T := topN
  have correlationN : corrOf (symbols 0).toBase N = κ :=
    corrN.trans (PaddedEcho.run_corr ..)
  obtain ⟨Q,qQ,qLive⟩ := quorum
  have liveQN : ∃ Q ∈ (N.learner b).quorums,
      ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val := by
    refine ⟨Q,topologyN.symm ▸ qQ,?_⟩
    exact fun p hp => (marks p N.history.val).mpr (qLive hp)
  obtain ⟨e,he,liveE,s,hs,label⟩ := seen
  have eN : e ∈ N.history.val := sub e he
  have sN : s ∈ N.history.val := sub s (H.time_subset he s hs)
  have proposalN : Occurs N ((symbols 0).toBase.propose v) :=
    ⟨s,sN,ofEvent_iff.mpr ⟨label,sN⟩⟩
  have uniqueN : UniqueOccurrence N (symbols 0).toBase.propose := by
    refine ⟨v,proposalN,?_⟩
    intro u hu
    obtain ⟨t,ht,hlabel⟩ := hu
    have lab := (ofEvent_iff.mp hlabel).1
    by_cases old : t ∈ H.val
    · exact unique t old u lab
    · exact ((control t ht old).2 u lab).elim
  have seenN : ∃ e ∈ N.history.val,
      (⟪e⟫ ⊨[N] (symbols 0).toBase.live) ∧
      ObservedAt N e ((symbols 0).toBase.propose v) := by
    refine ⟨e,eN,?_,s,hs,ofEvent_iff.mpr ⟨label,sN⟩⟩
    exact (marks e.place e.time).mpr liveE
  obtain ⟨p,hp,_⟩ := (T b).pairwiseInter qQ qQ
  obtain ⟨out,hout,_,labelOut⟩ :=
    correct.2.1 N execN envN fairN b v member liveQN uniqueN seenN p
      ((marks p N.history.val).mpr (qLive hp))
  have runExec : PaddedEcho.run T κ ∅ N.history ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw A label
    exact ⟨N,execN,topologyN,correlationN.trans (PaddedEcho.run_corr ..).symm,hw⟩
  exact safe_of_sealed_extension Proto T κ B correct.1 environment exposure stable
    F H N.history seed runExec Live seals sub
    (fun w hw fresh => (control w hw fresh).1)
    (fun p hp => Proto.fair_sequential N fairN p ((marks p N.history.val).mpr hp))
    ⟨out,hout,(ofEvent_iff.mp labelOut).1⟩

/-- info: 'ModalDistribution.LowerBound.ExposureSeedSafety.safe_of_hidden_seed_cascade' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safe_of_hidden_seed_cascade

end ModalDistribution.LowerBound.ExposureSeedSafety
