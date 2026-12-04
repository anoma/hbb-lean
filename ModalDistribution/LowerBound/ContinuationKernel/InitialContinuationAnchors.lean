import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedProjection

/-! # Finite anchors for every initial free action

For finite participants and payloads, adjoining all initial nulls and proper
proposals to a fixed seed history gives a finite anchor history. Its extra
permissions were already free in every original protocol. It adds no delivery
tuples. A sequential participant that already has an authored world cannot
add another fresh initial world.
-/

namespace ModalDistribution.LowerBound.InitialContinuationAnchors

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type}

def initialList (participants : List P) (values : List V) : List (W P V) :=
  participants.flatMap fun p =>
    (p,†,PreHistory.empty) :: values.map (fun v => (p,.some ⟨.propose,[v]⟩,PreHistory.empty))

theorem mem_initialList (participants : List P) (values : List V) (w : W P V) :
    w ∈ initialList participants values ↔
      ∃ p ∈ participants, w = (p,†,PreHistory.empty) ∨
        ∃ v ∈ values, w = (p,.some ⟨.propose,[v]⟩,PreHistory.empty) := by
  simp only [initialList,List.mem_flatMap,List.mem_cons,List.mem_map]
  constructor
  · rintro ⟨p,member,eq | ⟨v,value,eq⟩⟩
    · exact ⟨p,member,Or.inl eq⟩
    · exact ⟨p,member,Or.inr ⟨v,value,eq.symm⟩⟩
  · rintro ⟨p,member,eq | ⟨v,value,eq⟩⟩
    · exact ⟨p,member,Or.inl eq⟩
    · exact ⟨p,member,Or.inr ⟨v,value,eq.symm⟩⟩

theorem initial_time (participants : List P) (values : List V) {w : W P V}
    (member : w ∈ initialList participants values) : w.time = PreHistory.empty := by
  obtain ⟨p,_,rfl | ⟨v,_,rfl⟩⟩ := (mem_initialList participants values w).mp member <;> rfl

def initial (participants : List P) (values : List V) : H P V :=
  ⟨.mk (initialList participants values),hered_of_closed _
    (by intro w hw u before; rw [initial_time participants values hw] at before; cases before)
    (by intro w hw; rw [initial_time participants values hw]; exact emptyHist.hered)⟩

def anchors (participants : List P) (values : List V) (F : H P V) : H P V :=
  unionHist F (initial participants values)

theorem seed_subset (participants : List P) (values : List V) (F : H P V) :
    F.val ⊆ (anchors participants values F).val :=
  fun _ member => mem_unionHist.mpr (Or.inl member)

theorem initial_nonnull (participants : List P) (values : List V) {w : W P V}
    (member : w ∈ (initial participants values).val) {label : (signature V).EventType}
    (nonnull : w.event = .some label) : ∃ v ∈ values, w.event = .some ⟨.propose,[v]⟩ := by
  obtain ⟨p,_,rfl | ⟨v,value,rfl⟩⟩ := (mem_initialList participants values w).mp member
  · cases nonnull
  · exact ⟨v,value,rfl⟩

variable [Nonempty P]

omit [Nonempty P] in
theorem generated (participants : List P) (values : List V) (F : H P V) :
    Generated F (anchors participants values F) := by
  intro w member label nonnull
  rcases mem_unionHist.mp member with old | extra
  · exact Or.inl old
  · obtain ⟨v,_,proposal⟩ := initial_nonnull participants values extra nonnull
    exact Or.inr ⟨v,proposal⟩

theorem permissions (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (participants : List P) (values : List V) (F : H P V)
    (seed : SeedPermissions Proto T κ F) :
    SeedPermissions Proto T κ (anchors participants values F) := by
  have admitted := generated_execution Proto T κ F seed (anchors participants values F)
    (generated participants values F) ∅
  intro w member _ _
  exact ⟨PaddedEcho.run T κ ∅ (anchors participants values F),admitted,
    rfl,PaddedEcho.run_corr ..,member⟩

omit [Nonempty P] in
theorem null_initial (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (F : H P V) (p : P) :
    (p,†,PreHistory.empty) ∈ (anchors participants values F).val :=
  mem_unionHist.mpr (Or.inr ((mem_initialList participants values _).mpr
    ⟨p,allP p,Or.inl rfl⟩))

omit [Nonempty P] in
theorem proposal_initial (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (F : H P V) (p : P) (v : V) :
    (p,.some ⟨.propose,[v]⟩,PreHistory.empty) ∈ (anchors participants values F).val :=
  mem_unionHist.mpr (Or.inr ((mem_initialList participants values _).mpr
    ⟨p,allP p,Or.inr ⟨v,allV v,rfl⟩⟩))

omit [Nonempty P] in
theorem initial_free_mem (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (F : H P V) {w : W P V}
    (past : w.time = PreHistory.empty)
    (free : w.event = † ∨ ∃ v : V, w.event = .some ⟨.propose,[v]⟩) :
    w ∈ (anchors participants values F).val := by
  rcases w with ⟨p,event,time⟩
  change time = PreHistory.empty at past
  subst time
  rcases free with null | ⟨v,proposal⟩
  · change event = † at null
    subst event
    exact null_initial participants allP values F p
  · change event = .some ⟨.propose,[v]⟩ at proposal
    subst event
    exact proposal_initial participants allP values allV F p v

omit [Nonempty P] in
theorem slow_mem_iff (participants : List P) (values : List V) (F : H P V)
    {w : W P V} {a v : V} (slow : w.event = .some ⟨.deliverSlow,[a,v]⟩) :
    w ∈ (anchors participants values F).val ↔ w ∈ F.val := by
  constructor
  · intro member
    rcases mem_unionHist.mp member with old | extra
    · exact old
    · obtain ⟨u,_,proposal⟩ := initial_nonnull participants values extra slow
      cases slow.symm.trans proposal
  · exact seed_subset participants values F _

omit [Nonempty P] in
theorem fast_mem_iff (participants : List P) (values : List V) (F : H P V)
    {w : W P V} {a v : V} (fast : w.event = .some ⟨.deliverFast,[a,v]⟩) :
    w ∈ (anchors participants values F).val ↔ w ∈ F.val := by
  constructor
  · intro member
    rcases mem_unionHist.mp member with old | extra
    · exact old
    · obtain ⟨u,_,proposal⟩ := initial_nonnull participants values extra fast
      cases fast.symm.trans proposal
  · exact seed_subset participants values F _

omit [Nonempty P] in
theorem new_past_nonempty {Old New : H P V} (subset : Old.val ⊆ New.val) {w : W P V}
    (member : w ∈ New.val) (fresh : w ∉ Old.val)
    (prior : ∃ s ∈ Old.val, s.place = w.place) (sequential : isSequential w.place New.val) :
    ∃ s, s ∈ w.time := by
  obtain ⟨s,old,author⟩ := prior
  rcases sequential s w (subset s old) member author rfl with before | after | same
  · exact ⟨s,before⟩
  · exact (fresh (Old.time_subset old w after)).elim
  · exact (fresh (same ▸ old)).elim

/-- info: 'ModalDistribution.LowerBound.InitialContinuationAnchors.permissions' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms permissions

end ModalDistribution.LowerBound.InitialContinuationAnchors
