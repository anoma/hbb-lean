import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerAgreement
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerGuard
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerProgress

/-! # Guard transfer at a normalized terminal prefix -/

namespace ModalDistribution.LowerBound.GuardedLearner.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (view Matches Seen Own Cert seen_iff own_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension FiniteContinuationReachability SeedFamilySafety
open GuardedLearnerFast.ValuePool
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}

omit [Nonempty P] in
theorem normalized_sequential (A G : Hist P V) (live : List P) (p : P) :
    isSequential p (normalized A G live).val ↔ isSequential p G.val := by
  apply ObservationClosure.sequential_twice_iff.trans
  exact ⟨isSequential_of_events_in (fun w hw _ => (rebase_members A G w).mpr hw),
    isSequential_of_events_in (fun w hw _ => (rebase_members A G w).mp hw)⟩

theorem normalized_correlation (exposure : ExposureBased cfg.correlation)
    (A G : Hist P V) (live : List P) (p : P) :
    cfg.correlation p (normalized A G live).val = cfg.correlation p G.val :=
  exposure p _ _ (normalized_sequential A G live)

omit [Nonempty P] in
theorem initial_from_past {A G : Hist P V} (initial : InitialAnchors A emptyHist G)
    {e : World P (signature V).EventType} (member : e ∈ G.val) :
    InitialAnchors A ⟨e.time,G.time_hered member⟩ G := by
  refine ⟨G.time_subset member,?_⟩
  intro w hw _
  exact initial.2 w hw (fun impossible => mem_emptyHist w impossible)

structure Context (cfg : Config P V) (A G : Hist P V) (live participants : List P)
    (M : Model (signature V) P) (learners values : List V) (classes : List (Set V)) : Prop where
  fresh : Fresh cfg
  exposure : ExposureBased cfg.correlation
  stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget
  allP : ∀ p, p ∈ participants
  laws : GuardLaws cfg A live
  within : ∀ w, cfg.seed.member w → w ∈ A.val
  initial : InitialAnchors A emptyHist G
  nonempty : ∃ w, w ∈ G.val
  rules : Rules cfg M.history
  valid : Environment cfg.budget cfg.topology cfg.correlation 0 M
  subH : (normalized A G live).val ⊆ M.history.val
  sequential : ∀ p ∈ live, isSequential p M.history.val
  liveAtom : ∀ w ∈ M.history.val, w.place ∈ live → ∀ E,
    w.event = .some E → w ∈ (normalized A G live).val
  saturated : SaturatedOn cfg live (normalized A G live) learners values classes
  names : ∀ a ∈ cfg.learners, a ∈ learners
  arguments : ArgumentsIn M.history values
  rows : ∀ p a, a ∈ cfg.learners → cfg.correlation p (normalized A G live).val a ∈ classes
  bound : ∀ b ∈ cfg.learners, cfg.rank b ≤ cfg.ceiling

variable {A G : Hist P V} {live participants : List P} {M : Model (signature V) P}
variable {learners values : List V} {classes : List (Set V)}

theorem Context.subG (ctx : Context cfg A G live participants M learners values classes) : G.val ⊆ M.history.val :=
  fun w hw => ctx.subH w (normalized_subset A G live w hw)

theorem Context.rulesH (ctx : Context cfg A G live participants M learners values classes) :
    Rules cfg (normalized A G live) := rules_sub ctx.rules ctx.subH

theorem Context.validH (ctx : Context cfg A G live participants M learners values classes) :
    Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ (normalized A G live)) :=
  ExposureProfileEnvironment.environment_of_sequential_mono ctx.exposure ctx.stable ctx.valid
    rfl (PaddedEcho.run_corr ..) (fun _ => isSequential_of_events_in (fun w hw _ => ctx.subH w hw))

theorem Context.validG (ctx : Context cfg A G live participants M learners values classes) :
    Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ G) :=
  ExposureProfileEnvironment.environment_of_sequential_mono ctx.exposure ctx.stable ctx.valid
    rfl (PaddedEcho.run_corr ..) (fun _ => isSequential_of_events_in (fun w hw _ => ctx.subG w hw))

theorem Context.seqH (ctx : Context cfg A G live participants M learners values classes) :
    ∀ p ∈ live, isSequential p (normalized A G live).val :=
  fun p hp => isSequential_of_events_in (fun w hw _ => ctx.subH w hw) (ctx.sequential p hp)

theorem Context.seqG (ctx : Context cfg A G live participants M learners values classes) :
    ∀ p ∈ live, isSequential p G.val :=
  fun p hp => isSequential_of_events_in (fun w hw _ => ctx.subG w hw) (ctx.sequential p hp)

theorem Context.rowGlobalToH (ctx : Context cfg A G live participants M learners values classes) {a b : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b) :
    ∀ p, cfg.correlation p (normalized A G live).val a b := by
  intro p
  apply ExposureProfileOrder.correlation_of_sequential_mono ctx.exposure ctx.stable participants ctx.allP
    ctx.valid (fun _ => isSequential_of_events_in (fun w hw _ => ctx.subH w hw)) p p
  have old := edge p
  change corrOf (symbols 0).toBase M p M.history.val a b at old
  rwa [ctx.valid.2.2] at old

theorem Context.rowUniformH (ctx : Context cfg A G live participants M learners values classes)
    {a b : V} {p : P} (edge : cfg.correlation p (normalized A G live).val a b) :
    ∀ q, cfg.correlation q (normalized A G live).val a b := by
  intro q
  have same : cfg.correlation p (normalized A G live).val = cfg.correlation q (normalized A G live).val :=
    ExposureProfileOrder.observer_independent ctx.exposure ctx.stable participants ctx.allP ctx.validH p q
  rw [← same]
  exact edge

theorem Context.rowSymmH (ctx : Context cfg A G live participants M learners values classes)
    {a b : V} {p : P} (edge : cfg.correlation p (normalized A G live).val a b) :
    cfg.correlation p (normalized A G live).val b a := by
  let N := PaddedEcho.run cfg.topology cfg.correlation ∅ (normalized A G live)
  apply (correlated_iff (M := N) (PaddedEcho.run_corr ..) (finalWorld N p) b a).mp
  apply ctx.validH.1.1.correlationSymm (PreHistory.happensBeforeEq_refl _)
  exact (correlated_iff (M := N) (PaddedEcho.run_corr ..) (finalWorld N p) a b).mpr edge

theorem Context.guard_from_observed (ctx : Context cfg A G live participants M learners values classes)
    {e : World P (signature V).EventType}
    (member : e ∈ (normalized A G live).val) {E : (signature V).EventType}
    (label : e.event = .some E) {a b v : V}
    (guarded : cfg.guarded ⟨e.time,(normalized A G live).time_hered member⟩ a v)
    (targetMember : b ∈ cfg.learners)
    (edge : ∀ p, cfg.correlation p (normalized A G live).val a b)
    (quorum : ∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) :
    cfg.guarded (normalized A G live) b v := by
  have prior := normalized_atom_original member label
  have transferred := ctx.laws.extend ⟨e.time,G.time_hered prior⟩ G a v guarded
    (initial_from_past ctx.initial prior) ctx.validG
  apply ctx.laws.cross G a b v transferred ctx.nonempty ctx.seqG targetMember _ quorum
  intro p
  rw [← normalized_correlation ctx.exposure A G live p]
  exact edge p

theorem Context.guard_from_vote (ctx : Context cfg A G live participants M learners values classes)
    {e : World P (signature V).EventType} (member : e ∈ (normalized A G live).val)
    {a b v : V} {n : Nat} (label : e.event = .some ⟨.vote n,[a,v]⟩)
    (targetMember : b ∈ cfg.learners)
    (edge : ∀ p, cfg.correlation p (normalized A G live).val a b)
    (quorum : ∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) :
    cfg.guarded (normalized A G live) b v :=
  ctx.guard_from_observed member label
    (vote_rule cfg ctx.fresh ctx.rulesH member label).2.1 targetMember edge quorum

theorem Context.guard_from_echo (ctx : Context cfg A G live participants M learners values classes)
    {e : World P (signature V).EventType} (member : e ∈ (normalized A G live).val)
    {a b v : V} (label : e.event = .some (echoAtom a v)) (targetMember : b ∈ cfg.learners)
    (edge : ∀ p, cfg.correlation p (normalized A G live).val a b)
    (quorum : ∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) :
    cfg.guarded (normalized A G live) b v :=
  ctx.guard_from_observed member label
    (auxiliary_rule cfg ctx.fresh ctx.rulesH member (act := .echo a v) trivial label).2.2.1 targetMember edge quorum

theorem Context.guard_from_public (ctx : Context cfg A G live participants M learners values classes)
    {e : World P (signature V).EventType} (member : e ∈ (normalized A G live).val)
    (fast : cfg.fast = true) {b v : V} (label : e.event = .some ⟨.echo,[v]⟩)
    (targetMember : b ∈ cfg.learners) :
    cfg.guarded (normalized A G live) b v := by
  have prior := normalized_atom_original member label
  have guarded := (auxiliary_rule cfg ctx.fresh ctx.rulesH member
    (act := .publicEcho v) fast label).2.2.1 b targetMember
  have transferred := ctx.laws.extend ⟨e.time,G.time_hered prior⟩ G b v guarded
    (initial_from_past ctx.initial prior) ctx.validG
  exact ctx.laws.normalize G b v transferred ctx.nonempty

theorem Context.guard_from_root_echo (ctx : Context cfg A G live participants M learners values classes)
    {e : World P (signature V).EventType} (member : e ∈ (normalized A G live).val)
    {a b v : V} (label : EchoLabel cfg a v e) (targetMember : b ∈ cfg.learners)
    (edge : ∀ p, cfg.correlation p (normalized A G live).val a b)
    (quorum : ∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) :
    cfg.guarded (normalized A G live) b v := by
  rcases label with priv | ⟨fast,pub⟩
  · exact ctx.guard_from_echo member priv targetMember edge quorum
  · exact ctx.guard_from_public member fast pub targetMember

theorem Context.seedVisibleG (ctx : Context cfg A G live participants M learners values classes)
    {w : World P (signature V).EventType} (seed : cfg.seed.member w)
    (member : w ∈ M.history.val) (liveAuthor : w.place ∈ live) : w ∈ G.val := by
  let t := ObservationClosure.tick (rebase A G) w.place
  have inside : t ∈ (normalized A G live).val :=
    ObservationClosure.subset_layer _ live _ (ObservationClosure.tick_mem liveAuthor)
  have outside : t ∉ A.val := rebase_fresh A G ctx.nonempty w.place
  rcases ctx.sequential w.place liveAuthor w t member (ctx.subH t inside) rfl rfl with
    before | after | equal
  · exact (rebase_members A G w).mp before
  · exact (outside (A.time_subset (ctx.within w seed) t after)).elim
  · exact (outside (equal ▸ ctx.within w seed)).elim

theorem Context.value_of_label (ctx : Context cfg A G live participants M learners values classes)
    {w : World P (signature V).EventType} (member : w ∈ M.history.val)
    {E : (signature V).EventType} (label : w.event = .some E)
    {v : V} (arg : v ∈ E.args) : v ∈ values :=
  ctx.arguments w member E label v arg

theorem Context.value_of_proposed (ctx : Context cfg A G live participants M learners values classes)
    {v : V} (proposed : PaddedEcho.Proposed (normalized A G live).val v) : v ∈ values := by
  obtain ⟨w,member,label⟩ := proposed
  exact ctx.value_of_label (ctx.subH w member) label List.mem_cons_self

theorem Context.class_member (ctx : Context cfg A G live participants M learners values classes)
    {C : Set V} {b : V} (memberB : b ∈ cfg.learners) (linked : b ∈ C)
    (tag : Progress.VisibleTag cfg (normalized A G live) C) : C ∈ classes := by
  obtain ⟨t,member,a,label⟩ := tag
  let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) (normalized A G live)
  let p : P := Classical.ofNonempty
  have frozen := final_class ctx.fresh ctx.rulesH rfl (PaddedEcho.run_corr ..)
    ctx.validH.1 member label p linked
  have encoded : LearnerEchoRecoverySafety.Row N cfg.symbols (finalWorld N p) b =
      cfg.correlation p (normalized A G live).val b :=
    funext fun c => propext (correlated_iff (PaddedEcho.run_corr ..) (finalWorld N p) b c)
  exact (encoded.symm.trans frozen) ▸ ctx.rows p b memberB

end ModalDistribution.LowerBound.GuardedLearner.Completion
