import ModalDistribution.LowerBound.GuardedLearnerFastValueContext
import ModalDistribution.LowerBound.GuardedLearnerFastPublicSafety

/-! # Public echo progress and historical fast forwarding

Forwarding retains the original `seqEchoes` premise. Final null layers may
add null tuples outside the saturated prefix. They preserve sequentiality,
and every proper echo observed by a live participant remains in that prefix.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (own_iff)
open FiniteFrontierExtension
open GuardedLearnerFast.Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {cfg : Config P V}
variable {A G : Hist P V} {live participants : List P} {M : Model (signature V) P}
variable {learners values : List V} {classes : List (Set V)}

omit [Nonempty P] in
private theorem input_only {H : Hist P V} {v u : V}
    (unique : ∀ w ∈ H.val, ∀ x : V, w.event = .some ⟨.propose,[x]⟩ → x = v)
    {e : World P (signature V).EventType} (member : e ∈ H.val) (input : Input e.time u) : u = v := by
  rcases input with ⟨s,before,label⟩ | ⟨x,y,different,⟨s,before,left⟩,t,prior,right⟩
  · exact unique s (H.time_subset member s before) u label
  · exact (different ((unique s (H.time_subset member s before) x left).trans
      (unique t (H.time_subset member t prior) y right).symm)).elim

theorem Context.public_happy (ctx : Context cfg A G live participants M learners values classes) {v : V}
    (allLive : ∀ p, p ∈ live)
    (proposed : PaddedEcho.Proposed (normalized A G live).val v)
    (unique : ∀ w ∈ (normalized A G live).val, ∀ u : V,
      w.event = .some ⟨.propose,[u]⟩ → u = v) :
    ∀ p, Present cfg (normalized A G live) p (.publicEcho v) := by
  intro p
  apply ctx.saturated p (allLive p) (.publicEcho v) trivial (ctx.value_of_proposed proposed)
  refine ⟨Or.inl proposed,?_,?_,?_⟩
  · intro b member
    obtain ⟨Q,quorum⟩ := (cfg.topology b).nonempty
    exact ctx.laws.happy G ctx.initial ctx.nonempty b member v ctx.validG ctx.seqG
      ⟨Q,quorum,fun q _ => allLive q⟩
      (fun w hw u label => unique w (normalized_subset A G live w hw) u label)
  · intro b u own
    obtain ⟨e,member,_,label⟩ := own_iff.mp own
    exact (input_only unique member
      (auxiliary_rule cfg ctx.fresh ctx.rulesH member (act := .echo b u) trivial label).2.1).symm
  · intro u own
    obtain ⟨e,member,_,label⟩ := own_iff.mp own
    exact (input_only unique member
      (auxiliary_rule cfg ctx.fresh ctx.rulesH member (act := .publicEcho u) trivial label).1).symm

theorem Context.fast_happy (ctx : Context cfg A G live participants M learners values classes) {a v : V}
    (member : a ∈ cfg.learners) (allLive : ∀ p, p ∈ live)
    (proposed : PaddedEcho.Proposed (normalized A G live).val v)
    (unique : ∀ w ∈ (normalized A G live).val, ∀ u : V,
      w.event = .some ⟨.propose,[u]⟩ → u = v) :
    ∀ p, Present cfg (normalized A G live) p (.fast a v) := by
  have echoes := ctx.public_happy allLive proposed unique
  intro p
  apply ctx.saturated p (allLive p) (.fast a v) (ctx.names a member) (ctx.value_of_proposed proposed)
  refine ⟨member,?_⟩
  intro q _
  exact echoes q

theorem Context.fast_forward (ctx : Context cfg A G live participants M learners values classes)
    {p : P} (pLive : p ∈ live) {t : World P (signature V).EventType}
    (member : t ∈ M.history.val)
    (sequentialPast : ∀ q, isSequential q (normalized A G live).val → isSequential q t.time)
    (echoVisible : ∀ e ∈ t.time, ∀ u : V,
      e.event = .some ⟨.echo,[u]⟩ → e ∈ (normalized A G live).val) {a v : V}
    (target : a ∈ cfg.learners) (echoes : ⟪t⟫ ⊨[M] (symbols 0).seqEchoes v) :
    Present cfg (normalized A G live) p (.fast a v) := by
  have value : v ∈ values := by
    obtain ⟨e,before,_,label⟩ :=
      (HBB4.seqEchoes_iff (M.time_le_of_mem member) v).mp echoes p (sequentialPast p (ctx.seqH p pLive))
    exact ctx.value_of_label (M.history.time_subset member e before) label List.mem_cons_self
  apply ctx.saturated p pLive (.fast a v) (ctx.names a target) value
  refine ⟨target,?_⟩
  intro q sequential
  obtain ⟨e,before,place,label⟩ :=
    (HBB4.seqEchoes_iff (M.time_le_of_mem member) v).mp echoes q (sequentialPast q sequential)
  exact ⟨e,echoVisible e before v label,place,label⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion.Context.fast_happy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Context.fast_happy

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion.Context.fast_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Context.fast_forward

end ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion
