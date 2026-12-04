import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileOrder
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedProjection
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationReachability
import ModalDistribution.LowerBound.ContinuationKernel.InitialContinuationAnchors

/-! # Causal null projection fixing a retained seed history

Every tuple of the retained hereditary history is fixed literally. Every
other label is erased to null, including labels at initial tuples. Distinct
tuples may become equal. Author and causal precedence are preserved, so each
sequential participant remains sequential. These are one-sided statements;
no exact state equivalence or continuation-kernel reduction is asserted.
-/

namespace ModalDistribution.LowerBound.SeedConeProjection

open scoped PreHistory

variable {P E : Type} [DecidableEq (World P E)]

def world (F : History P E) (w : World P E) : World P E :=
  if w ∈ F.val.toList then w else
    (w.place,†,.mk (w.time.toList.attach.map fun entry => world F entry.val))
termination_by PreHistory.height w.time
decreasing_by
  apply PreHistory.height_lt_of_happensBefore
  exact History.happensBefore_of_mem (mem_toList.mp entry.property)

theorem world_fixed (F : History P E) {w : World P E} (member : w ∈ F.val) : world F w = w := by
  rw [world,if_pos (mem_toList.mpr member)]

theorem world_outside (F : History P E) {w : World P E} (outside : w ∉ F.val) :
    world F w = (w.place,†,.mk (w.time.toList.map (world F))) := by
  rw [world,if_neg (fun member => outside (mem_toList.mp member))]
  simp

theorem world_place (F : History P E) (w : World P E) : (world F w).place = w.place := by
  by_cases member : w ∈ F.val
  · rw [world_fixed F member]
  · rw [world_outside F member]
    rfl

def rawImage (F : History P E) (h : PreHistory P E) : PreHistory P E :=
  .mk (h.toList.map (world F))

theorem rawImage_mem (F : History P E) (h : PreHistory P E) (w : World P E) :
    w ∈ rawImage F h ↔ ∃ t ∈ h, w = world F t := by
  change w ∈ h.toList.map (world F) ↔ _
  rw [List.mem_map]
  exact ⟨fun ⟨t,ht,equal⟩ => ⟨t,mem_toList.mp ht,equal.symm⟩,
    fun ⟨t,ht,equal⟩ => ⟨t,mem_toList.mpr ht,equal.symm⟩⟩

theorem rawImage_fixed (F : History P E) (h : PreHistory P E) (within : h ⊆ F.val) :
    rawImage F h = h := by
  cases h with
  | mk xs =>
    change PreHistory.mk (xs.map (world F)) = PreHistory.mk xs
    congr 1
    calc
      xs.map (world F) = xs.map id := by
        apply List.map_congr_left
        intro w member
        exact world_fixed F (within w member)
      _ = xs := List.map_id _

theorem world_time (F : History P E) (w : World P E) :
    (world F w).time = rawImage F w.time := by
  by_cases member : w ∈ F.val
  · rw [world_fixed F member]
    exact (rawImage_fixed F w.time (F.time_subset member)).symm
  · rw [world_outside F member]
    rfl

theorem accessible (F : History P E) {s t : World P E} (before : s ≪ t) :
    world F s ≪ world F t := by
  change world F s ∈ (world F t).time
  rw [world_time]
  exact (rawImage_mem F t.time _).mpr ⟨s,before,rfl⟩

theorem sequential (F : History P E) {h : PreHistory P E} {p : P}
    (original : isSequential p h) : isSequential p (rawImage F h) := by
  intro s t hs ht sp tp
  obtain ⟨s₀,hs₀,rfl⟩ := (rawImage_mem F h s).mp hs
  obtain ⟨t₀,ht₀,rfl⟩ := (rawImage_mem F h t).mp ht
  rw [world_place] at sp tp
  rcases original s₀ t₀ hs₀ ht₀ sp tp with before | after | equal
  · exact Or.inl (accessible F before)
  · exact Or.inr (Or.inl (accessible F after))
  · exact Or.inr (Or.inr (congrArg (world F) equal))

theorem hereditary (F : History P E) (h : PreHistory P E)
    (formed : isHereditarilyTransitive h) : isHereditarilyTransitive (rawImage F h) := by
  have go : ∀ h : PreHistory P E, isHereditarilyTransitive h →
      isHereditarilyTransitive (rawImage F h) := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih formed
    apply (isHereditarilyTransitive_unfold _).mpr
    constructor
    · rintro k ⟨p,event,member⟩ w hw
      obtain ⟨t,ht,equal⟩ := (rawImage_mem F h (p,event,k)).mp member
      have time : k = rawImage F t.time := (congrArg World.time equal).trans (world_time F t)
      rw [time] at hw
      obtain ⟨s,before,rfl⟩ := (rawImage_mem F t.time w).mp hw
      exact (rawImage_mem F h _).mpr
        ⟨s,formed.trans t.time ⟨t.place,t.event,ht⟩ s before,rfl⟩
    · rintro k ⟨p,event,member⟩
      obtain ⟨t,ht,equal⟩ := (rawImage_mem F h (p,event,k)).mp member
      have time : k = rawImage F t.time := (congrArg World.time equal).trans (world_time F t)
      rw [time]
      exact ih t.time ⟨t.place,t.event,ht⟩ (formed.desc ⟨t.place,t.event,ht⟩)
  exact go h formed

def image (F H : History P E) : History P E := ⟨rawImage F H.val,hereditary F H.val H.hered⟩

theorem image_mem (F H : History P E) (w : World P E) :
    w ∈ (image F H).val ↔ ∃ t ∈ H.val, w = world F t := rawImage_mem F H.val w

theorem image_subset (F : History P E) {H J : History P E} (within : H.val ⊆ J.val) :
    (image F H).val ⊆ (image F J).val := by
  intro w member
  obtain ⟨t,ht,rfl⟩ := (image_mem F H w).mp member
  exact (image_mem F J _).mpr ⟨t,within t ht,rfl⟩

theorem image_nonempty (F : History P E) {H : History P E} (nonempty : ∃ w, w ∈ H.val) :
    ∃ w, w ∈ (image F H).val := by
  obtain ⟨w,member⟩ := nonempty
  exact ⟨world F w,(image_mem F H _).mpr ⟨w,member,rfl⟩⟩

theorem image_fixed (F H : History P E) (within : H.val ⊆ F.val) : image F H = H :=
  History.ext (rawImage_fixed F H.val within)

theorem image_union (F H J : History P E) : image F (unionHist H J) = unionHist (image F H) (image F J) := by
  apply History.ext
  change PreHistory.mk ((H.val.toList ++ J.val.toList).map (world F)) =
    PreHistory.mk (H.val.toList.map (world F) ++ J.val.toList.map (world F))
  rw [List.map_append]

theorem proper_fixed (F H : History P E) {w : World P E} (member : w ∈ (image F H).val)
    {event : E} (label : w.event = .some event) : w ∈ F.val ∧ w ∈ H.val := by
  obtain ⟨t,ht,rfl⟩ := (image_mem F H w).mp member
  by_cases retained : t ∈ F.val
  · rw [world_fixed F retained]
    exact ⟨retained,ht⟩
  · rw [world_outside F retained] at label
    cases label

theorem graft_sequential (F H D : History P E) (within : D.val ⊆ F.val) (p : P)
    (original : isSequential p (unionHist H D).val) :
    isSequential p (unionHist (image F H) D).val := by
  have projected : isSequential p (image F (unionHist H D)).val := sequential F original
  rwa [image_union,image_fixed F D within] at projected

theorem image_initial_anchors (F H A : History P E) (within : F.val ⊆ A.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A.val) :
    FiniteContinuationReachability.InitialAnchors A emptyHist (image F H) := by
  classical
  refine ⟨fun _ member => False.elim (by cases member),?_⟩
  intro w member _
  by_cases nonempty : ∃ u, u ∈ w.time
  · exact Or.inr nonempty
  · apply Or.inl
    have empty : w.time = PreHistory.empty := by
      cases time : w.time with
      | mk xs =>
        cases xs with
        | nil => rfl
        | cons u us =>
          exact (nonempty ⟨u,by rw [time]; exact List.mem_cons_self⟩).elim
    cases label : w.event with
    | some event => exact within w (proper_fixed F H member label).1
    | none =>
      have tuple : w = (w.place,†,PreHistory.empty) := by
        rcases w with ⟨p,event,time⟩
        change event = † at label
        change time = PreHistory.empty at empty
        subst event
        subst time
        rfl
      exact tuple ▸ initialNull w.place

section Signature

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection (SeedPermissions Generated)

variable {V : Type} [Nonempty P] [DecidableEq (World P (signature V).EventType)]

omit [Nonempty P] in
theorem generated (F H : History P (signature V).EventType) : Generated F (image F H) :=
  fun _ member _ label => Or.inl (proper_fixed F H member label).1

theorem execution (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (F H : History P (signature V).EventType) (permissions : SeedPermissions Proto T κ F)
    (Live : Set P) : PaddedEcho.run T κ Live (image F H) ∈ Proto.executions :=
  ExposureSeedProjection.generated_execution Proto T κ F permissions (image F H) (generated F H) Live

omit [Nonempty P] in
theorem proposal_values (F H : History P (signature V).EventType) (values : Set V)
    (allowed : ∀ w ∈ H.val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ values) :
    ∀ w ∈ (image F H).val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ values :=
  fun w member v label => allowed w (proper_fixed F H member label).2 v label

omit [Nonempty P] in
theorem proposal_values_of_seed (F H : History P (signature V).EventType) (values : Set V)
    (allowed : ∀ w ∈ F.val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ values) :
    ∀ w ∈ (image F H).val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ values :=
  fun w member v label => allowed w (proper_fixed F H member label).1 v label

omit [Nonempty P] in
theorem anchored (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (F H : History P (signature V).EventType) :
    FiniteContinuationReachability.InitialAnchors
      (InitialContinuationAnchors.anchors participants values F) emptyHist (image F H) :=
  image_initial_anchors F H _ (InitialContinuationAnchors.seed_subset participants values F)
    (InitialContinuationAnchors.null_initial participants allP values F)

theorem graft_environment {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (F H D : History P (signature V).EventType) (within : D.val ⊆ F.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H D))) :
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist (image F H) D)) :=
  ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
    (PaddedEcho.run_corr ..) (graft_sequential F H D within)

theorem graft_correlation {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (F H D : History P (signature V).EventType) (within : D.val ⊆ F.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H D)))
    (p q : P) {a b : V} (edge : κ p (unionHist H D).val a b) :
    κ q (unionHist (image F H) D).val a b :=
  ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
    valid (graft_sequential F H D within) p q edge

/-- info: 'ModalDistribution.LowerBound.SeedConeProjection.graft_correlation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graft_correlation

end Signature

end ModalDistribution.LowerBound.SeedConeProjection
