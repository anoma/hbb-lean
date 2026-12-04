import ModalDistribution.LowerBound.PayloadCutoff.FiniteSeedAcceptanceTransport
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryDiagram
import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedFreshCopy

/-! # Geometry of factored seed syntax transport

The label bijection applies the critical-fixing auxiliary permutation first
and the payload-slot permutation second. Combined with the predecessor-list
automorphism, it is exactly the world map used by finite acceptance transport.
-/

namespace ModalDistribution.LowerBound.FactoredSeedGeometry

open BudgetDepth.Rounds (signature)
open FiniteSeedAcceptanceTransport (world MemberImage)
open scoped PreHistory

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType
abbrev Label (V : Type) := MaybeEvent (signature V).EventType

def labels (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) : Label V ≃ Label V where
  toFun := (PayloadEventAutomorphism.iso payload).equiv.toFun ∘ e.equiv.toFun
  invFun := e.equiv.invFun ∘ (PayloadEventAutomorphism.iso payload).equiv.invFun
  left_inv := by
    intro label
    change e.equiv.invFun ((PayloadEventAutomorphism.iso payload).equiv.invFun
      ((PayloadEventAutomorphism.iso payload).equiv.toFun (e.equiv.toFun label))) = label
    rw [(PayloadEventAutomorphism.iso payload).equiv.left_inv,e.equiv.left_inv]
  right_inv := by
    intro label
    change (PayloadEventAutomorphism.iso payload).equiv.toFun (e.equiv.toFun
      (e.equiv.invFun ((PayloadEventAutomorphism.iso payload).equiv.invFun label))) = label
    rw [e.equiv.right_inv,(PayloadEventAutomorphism.iso payload).equiv.right_inv]

theorem labels_injective (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) :
    Function.Injective (labels e payload).toFun := by
  intro a b equal
  exact ((labels e payload).left_inv a).symm.trans
    ((congrArg (labels e payload).invFun equal).trans ((labels e payload).left_inv b))

theorem labels_null (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) :
    (labels e payload).toFun † = † := by
  change (PayloadEventAutomorphism.iso payload).equiv.toFun (e.equiv.toFun †) = †
  rw [EventLabelAutomorphism.label_null]
  rfl

theorem world_eq (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) :
    world f e payload w = FiniteSeedSyntax.normalize f (labels e payload) w :=
  HistoryRelabel.world_comp e.equiv.toFun (PayloadEventAutomorphism.iso payload).equiv.toFun
    (HistoryListAutomorphism.world f w)

def forward (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    (h : PreHistory P (signature V).EventType) : PreHistory P (signature V).EventType :=
  HistoryRelabel.history (labels e payload).toFun (HistoryListAutomorphism.forward f h)

theorem forward_eq (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    (h : PreHistory P (signature V).EventType) :
    forward f e payload h =
      SelectiveEventAutomorphism.forward (PayloadEventAutomorphism.iso payload)
        (EventLabelAutomorphism.forward e (HistoryListAutomorphism.forward f h)) :=
  (HistoryRelabel.history_comp e.equiv.toFun (PayloadEventAutomorphism.iso payload).equiv.toFun
    (HistoryListAutomorphism.forward f h)).symm

theorem world_time (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) :
    (world f e payload w).time = forward f e payload w.time := by
  rw [world_eq]
  rfl

theorem world_author (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) :
    (world f e payload w).place = w.place := rfl

theorem world_label (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) :
    (world f e payload w).event = (labels e payload).toFun w.event := rfl

theorem forward_injective (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) :
    Function.Injective (forward f e payload) := by
  intro h k equal
  exact HistoryListAutomorphism.forward_injective f
    (HistoryRelabel.history_injective (labels e payload).toFun (labels_injective e payload) equal)

theorem world_injective (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) :
    Function.Injective (world f e payload) := by
  intro w t equal
  rw [world_eq,world_eq] at equal
  exact HistoryListAutomorphism.world_injective f
    (HistoryRelabel.world_injective (labels e payload).toFun (labels_injective e payload) equal)

theorem predecessorIdentity (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w t : W P V) :
    (world f e payload w).time = (world f e payload t).time ↔ w.time = t.time := by
  rw [world_time,world_time]
  exact ⟨fun equal => forward_injective f e payload equal,congrArg (forward f e payload)⟩

theorem pasts (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w z : W P V) :
    z ∈ (world f e payload w).time ↔ ∃ t ∈ w.time, z = world f e payload t := by
  simp only [world_eq]
  exact FiniteSeedSyntax.normalize_mem f (labels e payload) w z

theorem accessible (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w t : W P V) :
    world f e payload w ≪ world f e payload t ↔ w ≪ t := by
  change world f e payload w ∈ (world f e payload t).time ↔ w ∈ t.time
  rw [pasts]
  constructor
  · rintro ⟨s,prior,equal⟩
    exact world_injective f e payload equal ▸ prior
  · intro prior
    exact ⟨w,prior,rfl⟩

theorem height (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) :
    worldDepth (world f e payload w) = worldDepth w := by
  rw [world_eq]
  exact FiniteSeedSyntax.normalize_height f (labels e payload) w

theorem forward_toList (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    (h : PreHistory P (signature V).EventType) :
    (forward f e payload h).toList =
      (f.equiv.toFun h.toList).map (world f e payload) := by
  change (forward f e payload h).toList =
    (f.equiv.toFun h.toList).map (fun w => world f e payload w)
  simp only [world_eq]
  exact FiniteSeedFreshCopy.history_toList f (labels e payload) h

theorem forward_members (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    (h : PreHistory P (signature V).EventType) (w : W P V) :
    w ∈ forward f e payload h ↔ ∃ t ∈ h, w = world f e payload t := by
  constructor
  · intro member
    obtain ⟨z,prior,rfl⟩ := (HistoryRelabel.mem_iff (labels e payload).toFun
      (HistoryListAutomorphism.forward f h) w).mp member
    obtain ⟨t,before,rfl⟩ := (HistoryListAutomorphism.mem_iff f h z).mp prior
    exact ⟨t,before,(world_eq f e payload t).symm⟩
  · rintro ⟨t,member,rfl⟩
    rw [world_eq]
    exact HistoryRelabel.mem_map (labels e payload).toFun (HistoryListAutomorphism.mem_map f member)

def image (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (F : Hist P V) : Hist P V :=
  HistoryRelabel.map (labels e payload).toFun (HistoryListAutomorphism.map f F)

theorem image_val (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (F : Hist P V) :
    (image f e payload F).val = forward f e payload F.val := rfl

theorem image_members (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (F : Hist P V) :
    MemberImage f e payload F (image f e payload F) := forward_members f e payload F.val

theorem image_comp (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (F : Hist P V) :
    image f e payload F = SelectiveEventAutomorphism.map (PayloadEventAutomorphism.iso payload)
      (FiniteSeedAcceptanceTransport.intermediate f e F) := by
  apply History.ext
  exact forward_eq f e payload F.val

theorem mem_image_world (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (F : Hist P V) (w : W P V) :
    world f e payload w ∈ (image f e payload F).val ↔ w ∈ F.val := by
  rw [image_members]
  exact ⟨fun ⟨t,member,equal⟩ => world_injective f e payload equal ▸ member,
    fun member => ⟨w,member,rfl⟩⟩

theorem proposal_iff (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) (v : V) :
    (world f e payload w).event = .some ⟨.propose,[payload.toFun v]⟩ ↔
      w.event = .some ⟨.propose,[v]⟩ :=
  (PayloadEventAutomorphism.proposal_iff payload (SeedNormalizationTransport.world f e w) v).trans
    (SeedNormalizationTransport.critical_label f e w ⟨.propose,[v]⟩ trivial)

theorem slow_iff (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) (a v : V) :
    (world f e payload w).event = .some ⟨.deliverSlow,[a,payload.toFun v]⟩ ↔
      w.event = .some ⟨.deliverSlow,[a,v]⟩ :=
  (PayloadEventAutomorphism.slow_iff payload (SeedNormalizationTransport.world f e w) a v).trans
    (SeedNormalizationTransport.critical_label f e w ⟨.deliverSlow,[a,v]⟩ trivial)

theorem unary (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    {F G : Hist P V} (members : MemberImage f e payload F G) {v : V}
    (old : FiniteUnaryDiagram.Unary F v) : FiniteUnaryDiagram.Unary G (payload.toFun v) := by
  constructor
  · intro w member u label
    obtain ⟨t,prior,rfl⟩ := (members w).mp member
    have source : t.event = .some ⟨.propose,[payload.invFun u]⟩ :=
      (proposal_iff f e payload t (payload.invFun u)).mp
        (by simpa only [PayloadEventAutomorphism.apply_inverse] using label)
    exact (payload.right_inv u).symm.trans (congrArg payload.toFun (old.1 t prior _ source))
  · intro w member a u label
    obtain ⟨t,prior,rfl⟩ := (members w).mp member
    have source : t.event = .some ⟨.deliverSlow,[a,payload.invFun u]⟩ :=
      (slow_iff f e payload t a (payload.invFun u)).mp
        (by simpa only [PayloadEventAutomorphism.apply_inverse] using label)
    exact (payload.right_inv u).symm.trans (congrArg payload.toFun (old.2 t prior a _ source))

theorem onlyProtectedSlow (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    {F G : Hist P V} (members : MemberImage f e payload F G) (learners : List V)
    (old : FiniteUnaryDiagram.OnlyProtectedSlow F learners) :
    FiniteUnaryDiagram.OnlyProtectedSlow G learners := by
  intro w member a v label
  obtain ⟨t,prior,rfl⟩ := (members w).mp member
  apply old t prior a (payload.invFun v)
  apply (slow_iff f e payload t a (payload.invFun v)).mp
  simpa only [PayloadEventAutomorphism.apply_inverse] using label

theorem critical_payload (payload : V ≃ V) (label : Label V)
    (critical : FiniteSeedLabels.Critical label) :
    FiniteSeedLabels.Critical ((PayloadEventAutomorphism.iso payload).equiv.toFun label) := by
  cases label with
  | none => trivial
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => cases critical
    | cons a rest =>
      cases rest with
      | nil => first | trivial | cases critical
      | cons v tail =>
        cases tail with
        | nil => first | trivial | cases critical
        | cons b tail => cases critical

variable [DecidableEq P] [DecidableEq V]

theorem normalized (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    {F G : Hist P V} (members : MemberImage f e payload F G)
    (old : GuardedLearnerFast.Compiler.NormalizedSeed F)
    (auxiliary : ∀ label ∈ FiniteUnaryDiagram.auxiliary F,
      ∃ n, e.equiv.toFun label = FiniteSeedLabels.reserved n) :
    GuardedLearnerFast.Compiler.NormalizedSeed G := by
  intro w member
  obtain ⟨t,prior,rfl⟩ := (members w).mp member
  rw [world_label]
  rcases old t prior with critical | ⟨n,label⟩
  · apply Or.inl
    change FiniteSeedLabels.Critical
      ((PayloadEventAutomorphism.iso payload).equiv.toFun (e.equiv.toFun t.event))
    rw [e.critical t.event critical]
    exact critical_payload payload t.event critical
  · have aux : FiniteUnaryDiagram.isAuxiliary t.event = true := by rw [label]; rfl
    obtain ⟨m,mapped⟩ := auxiliary t.event (FiniteUnaryDiagram.auxiliary_mem F prior aux)
    refine Or.inr ⟨m,?_⟩
    change (PayloadEventAutomorphism.iso payload).equiv.toFun (e.equiv.toFun t.event) = _
    rw [mapped]
    rfl

/-- info: 'ModalDistribution.LowerBound.FactoredSeedGeometry.normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized

end ModalDistribution.LowerBound.FactoredSeedGeometry
