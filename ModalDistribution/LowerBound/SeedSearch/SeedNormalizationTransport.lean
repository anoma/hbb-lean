import ModalDistribution.LowerBound.SyntaxTransport.HistoryAutomorphismTransport
import ModalDistribution.LowerBound.SyntaxTransport.EventLabelProtocolTransport
import ModalDistribution.LowerBound.SeedSearch.SeedHistoryFinite
import ModalDistribution.LowerBound.SeedSearch.SeedTargetEnumeration

/-! # Transport of finite seed parameters through the syntax normalization

The two global bijections preserve local permissions and the original
exposure environment. The rebuilt seed history need only have the same
world membership as the image; its outer predecessor list need not equal
the transformed outer list.
-/

namespace ModalDistribution.LowerBound.SeedNormalizationTransport

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HistoryListAutomorphism (ListIso)
open EventLabelAutomorphism (Iso)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection (SeedPermissions)
open SeedHistoryFinite (Covers)
open SeedTargetEnumeration (Key Witness)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable (f : ListIso (World P (signature V).EventType)) (e : Iso V)

abbrev world (w : World P (signature V).EventType) := FiniteSeedSyntax.normalize f e.equiv w

def model (M : Model (signature V) P) : Model (signature V) P :=
  EventLabelAutomorphism.model e (HistoryAutomorphismTransport.model f M)

def protocol (Proto : Protocol (signature V) P (symbols 0).toBase) :
    Protocol (signature V) P (symbols 0).toBase :=
  EventLabelProtocolTransport.protocol e (HistoryAutomorphismTransport.protocol f Proto)

theorem execution (Proto : Protocol (signature V) P (symbols 0).toBase)
    {M : Model (signature V) P} (exec : M ∈ Proto.executions) :
    model f e M ∈ (protocol f e Proto).executions := by
  change HistoryAutomorphismTransport.inverseModel f
    (EventLabelAutomorphism.inverseModel e
      (EventLabelAutomorphism.model e (HistoryAutomorphismTransport.model f M))) ∈ Proto.executions
  rwa [EventLabelAutomorphism.inverse_model,HistoryAutomorphismTransport.inverse_model]

theorem model_mem {M : Model (signature V) P} {w : World P (signature V).EventType}
    (member : w ∈ M.history.val) : world f e w ∈ (model f e M).history.val :=
  EventLabelAutomorphism.mem_map e (HistoryListAutomorphism.mem_map f member)

theorem model_correlation (κ : Correlation (signature V) P) (exposure : ExposureBased κ)
    (M : Model (signature V) P) (fixed : corrOf (symbols 0).toBase M = κ) :
    corrOf (symbols 0).toBase (model f e M) = κ := by
  unfold model
  apply EventLabelProtocolTransport.correlation_of_inverse e κ exposure
  rw [EventLabelAutomorphism.inverse_model]
  apply HistoryAutomorphismTransport.correlation_of_inverse f κ exposure
  rwa [HistoryAutomorphismTransport.inverse_model]

theorem correct (Proto : Protocol (signature V) P (symbols 0).toBase)
    (ok : Proto.Correct) : (protocol f e Proto).Correct :=
  EventLabelProtocolTransport.correct e _ (HistoryAutomorphismTransport.correct f Proto ok)

theorem correctOn (Proto : Protocol (signature V) P (symbols 0).toBase)
    (learners : Set V) (ok : HBB4.Local.CorrectOn Proto learners) :
    HBB4.Local.CorrectOn (protocol f e Proto) learners :=
  EventLabelProtocolTransport.correctOn e _ learners
    (HistoryAutomorphismTransport.correctOn f Proto learners ok)

theorem hiding_completion (Proto : Protocol (signature V) P (symbols 0).toBase)
    (hide : Proto.HidingCompletion) : (protocol f e Proto).HidingCompletion :=
  EventLabelProtocolTransport.hiding_completion e _
    (HistoryAutomorphismTransport.hiding_completion f Proto hide)

theorem environment_eq (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (fixed : Proto.env = Environment B T κ 0) :
    (protocol f e Proto).env = Environment B T κ 0 :=
  EventLabelProtocolTransport.environment_eq e _ T κ B exposure stable
    (HistoryAutomorphismTransport.environment_eq f Proto T κ B exposure stable fixed)

theorem network (Proto : Protocol (signature V) P (symbols 0).toBase)
    (net : ∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) :
    ∀ M, (protocol f e Proto).fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb :=
  EventLabelProtocolTransport.network e _ (HistoryAutomorphismTransport.network f Proto net)

omit [Nonempty P] in
theorem critical_label (w : World P (signature V).EventType)
    (A : (signature V).EventType) (critical : FiniteSeedLabels.Critical (.some A)) :
    (world f e w).event = .some A ↔ w.event = .some A :=
  EventLabelAutomorphism.critical_event_iff e (HistoryListAutomorphism.world f w) A critical

omit [Nonempty P] in
theorem cone_member (d z : World P (signature V).EventType) :
    z ∈ cone (world f e d) ↔ ∃ w ∈ cone d, z = world f e w := by
  change z ∈ cone (EventLabelAutomorphism.world e (HistoryListAutomorphism.world f d)) ↔ _
  rw [EventLabelProtocolTransport.cone_member]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (HistoryAutomorphismTransport.cone_member f d u).mp hu
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨HistoryListAutomorphism.world f w,
      (HistoryAutomorphismTransport.cone_member f d _).mpr ⟨w,hw,rfl⟩,rfl⟩

omit [Nonempty P] in
theorem past_member (d z : World P (signature V).EventType) :
    z ∈ (world f e d).time ↔ ∃ w ∈ d.time, z = world f e w :=
  FiniteSeedSyntax.normalize_mem f e.equiv d z

omit [Nonempty P] in
theorem hereditary (d : World P (signature V).EventType)
    (wf : isHereditarilyTransitive d.time) :
    isHereditarilyTransitive (world f e d).time :=
  HistoryRelabel.hereditary e.equiv.toFun _ (HistoryListAutomorphism.hereditary f d.time wf)

omit [Nonempty P] in
theorem witness {cap : Nat} {k : Key P V} {d : World P (signature V).EventType}
    (h : Witness cap k d) : Witness cap k (world f e d) := by
  obtain ⟨label,author,only,honest,after,depth,s,sd,sl,one⟩ := h
  refine ⟨(critical_label f e d ⟨.deliverSlow,[k.learner,k.value]⟩ trivial).mpr label,author,
    EventLabelProtocolTransport.usesOnly e _ _ (HistoryAutomorphismTransport.usesOnly f _ d only),
    EventLabelProtocolTransport.honest e _ (HistoryAutomorphismTransport.honest f d honest),
    EventLabelProtocolTransport.afterProposal e _
      (HistoryAutomorphismTransport.afterProposal f (symbols 0).toBase d after),
    ?_,world f e s,(past_member f e d _).mpr ⟨s,sd,rfl⟩,
    (critical_label f e s ⟨.propose,[k.value]⟩ trivial).mpr sl,?_⟩
  · change PreHistory.height (world f e d).time ≤ cap
    rwa [FiniteSeedSyntax.normalize_height]
  · intro w hw v wl
    obtain ⟨u,hu,rfl⟩ := (cone_member f e d w).mp hw
    exact congrArg (world f e) (one u hu v ((critical_label f e u ⟨.propose,[v]⟩ trivial).mp wl))

def MemberImage (F G : History P (signature V).EventType) : Prop :=
  ∀ w, w ∈ G.val ↔ ∃ u ∈ F.val, w = world f e u

omit [Nonempty P] in
theorem image_of_covers {seeds : List (World P (signature V).EventType)}
    {F G : History P (signature V).EventType} (old : Covers seeds F)
    (new : Covers (seeds.map (world f e)) G) : MemberImage f e F G := by
  intro w
  rw [new]
  constructor
  · rintro ⟨d,hd,wd⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    obtain ⟨u,hu,rfl⟩ := (cone_member f e s w).mp wd
    exact ⟨u,(old u).mpr ⟨s,hs,hu⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨s,hs,us⟩ := (old u).mp hu
    exact ⟨world f e s,List.mem_map.mpr ⟨s,hs,rfl⟩,
      (cone_member f e s _).mpr ⟨u,us,rfl⟩⟩

omit [Nonempty P] in
theorem seedInput {F G : History P (signature V).EventType}
    (image : MemberImage f e F G) (input : SeedReady.SeedInput F) :
    SeedReady.SeedInput G := by
  intro d hd a v label
  obtain ⟨u,hu,rfl⟩ := (image d).mp hd
  obtain ⟨s,sd,sl⟩ := input u hu a v
    ((critical_label f e u ⟨.deliverSlow,[a,v]⟩ trivial).mp label)
  exact ⟨world f e s,(past_member f e u _).mpr ⟨s,sd,rfl⟩,
    (critical_label f e s ⟨.propose,[v]⟩ trivial).mpr sl⟩

theorem seedPermissions (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) {F G : History P (signature V).EventType}
    (image : MemberImage f e F G) (seed : SeedPermissions Proto T κ F) :
    SeedPermissions (protocol f e Proto) T κ G := by
  intro d hd A label
  obtain ⟨w,hw,rfl⟩ := (image d).mp hd
  cases oldLabel : w.event with
  | none =>
    have no : (world f e w).event = .none := by
      change e.equiv.toFun w.event = .none
      rw [oldLabel,EventLabelAutomorphism.label_null]
    rw [no] at label
    cases label
  | some C =>
    obtain ⟨M,exec,topology,correlation,member⟩ := seed w hw C oldLabel
    exact ⟨model f e M,execution f e Proto exec,topology,
      model_correlation f e κ exposure M correlation,model_mem f e member⟩

omit [Nonempty P] in
theorem seedTarget {F G : History P (signature V).EventType}
    (image : MemberImage f e F G) {T : Topology (signature V) P} {cap : Nat}
    {target : TopologyDepth.Synthesis.Target T} (old : SeedReady.SeedTarget F cap target) :
    SeedReady.SeedTarget G cap target := by
  obtain ⟨d,hd,label,author,only,honest,after,depth,s,sd,sl,one⟩ := old
  refine ⟨world f e d,(image _).mpr ⟨d,hd,rfl⟩,
    (critical_label f e d ⟨.deliverSlow,[target.learner,target.value]⟩ trivial).mpr label,author,
    EventLabelProtocolTransport.usesOnly e _ _ (HistoryAutomorphismTransport.usesOnly f _ d only),
    EventLabelProtocolTransport.honest e _ (HistoryAutomorphismTransport.honest f d honest),
    EventLabelProtocolTransport.afterProposal e _
      (HistoryAutomorphismTransport.afterProposal f (symbols 0).toBase d after),
    ?_,world f e s,(past_member f e d _).mpr ⟨s,sd,rfl⟩,
    (critical_label f e s ⟨.propose,[target.value]⟩ trivial).mpr sl,?_⟩
  · change PreHistory.height (world f e d).time ≤ cap
    rwa [FiniteSeedSyntax.normalize_height]
  · intro w hw v wl
    obtain ⟨u,hu,rfl⟩ := (cone_member f e d w).mp hw
    exact congrArg (world f e) (one u hu v ((critical_label f e u ⟨.propose,[v]⟩ trivial).mp wl))

/-- info: 'ModalDistribution.LowerBound.SeedNormalizationTransport.seedPermissions' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seedPermissions

end ModalDistribution.LowerBound.SeedNormalizationTransport
