import ModalDistribution.LowerBound.SyntaxTransport.SelectiveEventAutomorphism
import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # Protocol transport fixing protected slow deliveries

Executions and completion are transported by a total label permutation.
Correctness additionally requires that every slow delivery in a transformed
execution names a protected learner. No learner identifier is renamed.
-/
namespace ModalDistribution.LowerBound.SelectiveEventProtocolTransport
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open BudgetDepth.Rounds (signature symbols)
open SelectiveEventAutomorphism
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]
variable {kept : Set V} (f : Iso V kept)

theorem occurs (M : Model (signature V) P) (φ : Formula (signature V)) (fixed : frm f.toBaseIso φ = φ := by simp) :
    Occurs (model f.toBaseIso M) φ ↔ Occurs M φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff f.toBaseIso M.history.val t).mp ht
    exact ⟨u,hu,(sat f.toBaseIso M φ u fixed).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world f.toBaseIso u,mem_map f.toBaseIso hu,(sat f.toBaseIso M φ u fixed).mpr hs⟩

theorem occursAt (M : Model (signature V) P) (p : P) (φ : Formula (signature V))
    (fixed : frm f.toBaseIso φ = φ := by simp) :
    OccursAt (model f.toBaseIso M) p φ ↔ OccursAt M p φ := by
  constructor
  · rintro ⟨t,ht,hp,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff f.toBaseIso M.history.val t).mp ht
    exact ⟨u,hu,hp,(sat f.toBaseIso M φ u fixed).mp hs⟩
  · rintro ⟨u,hu,hp,hs⟩
    exact ⟨world f.toBaseIso u,mem_map f.toBaseIso hu,hp,(sat f.toBaseIso M φ u fixed).mpr hs⟩

theorem observedAt (M : Model (signature V) P) (w : World P (signature V).EventType) (φ : Formula (signature V))
    (fixed : frm f.toBaseIso φ = φ := by simp) :
    ObservedAt (model f.toBaseIso M) (world f.toBaseIso w) φ ↔ ObservedAt M w φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff f.toBaseIso w.time t).mp ht
    exact ⟨u,hu,(sat f.toBaseIso M φ u fixed).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world f.toBaseIso u,mem_map f.toBaseIso hu,(sat f.toBaseIso M φ u fixed).mpr hs⟩

theorem inverse_occurs (M : Model (signature V) P) (φ : Formula (signature V))
    (fixed : frm f.toBaseIso φ = φ := by simp) :
    Occurs (inverseModel f.toBaseIso M) φ ↔ Occurs M φ := by
  have h := occurs f (inverseModel f.toBaseIso M) φ fixed
  rw [model_inverse] at h
  exact h.symm

theorem inverse_occursAt (M : Model (signature V) P) (p : P) (φ : Formula (signature V))
    (fixed : frm f.toBaseIso φ = φ := by simp) :
    OccursAt (inverseModel f.toBaseIso M) p φ ↔ OccursAt M p φ := by
  have h := occursAt f (inverseModel f.toBaseIso M) p φ fixed
  rw [model_inverse] at h
  exact h.symm

theorem inverse_observedAt (M : Model (signature V) P) (w : World P (signature V).EventType)
    (φ : Formula (signature V)) (fixed : frm f.toBaseIso φ = φ := by simp) :
    ObservedAt (inverseModel f.toBaseIso M) (unworld f.toBaseIso w) φ ↔ ObservedAt M w φ := by
  have h := observedAt f (inverseModel f.toBaseIso M) (unworld f.toBaseIso w) φ fixed
  rw [model_inverse,world_unworld] at h
  exact h.symm

omit [Nonempty P] in
theorem mem_unworld_iff (h : PreHistory P (signature V).EventType) (w : World P (signature V).EventType) :
    unworld f.toBaseIso w ∈ backward f.toBaseIso h ↔ w ∈ h := by
  have h' := mem_world_iff f.toBaseIso (backward f.toBaseIso h) (unworld f.toBaseIso w)
  rw [world_unworld,forward_backward] at h'
  exact h'.symm

omit [Nonempty P] in
theorem inverse_sequential (h : PreHistory P (signature V).EventType) (p : P) :
    isSequential p (backward f.toBaseIso h) ↔ isSequential p h := by
  have h' := sequential_iff f.toBaseIso (backward f.toBaseIso h) p
  rw [forward_backward] at h'
  exact h'.symm

omit [Nonempty P] in
theorem unworld_accessible (u v : World P (signature V).EventType) :
    unworld f.toBaseIso u ≪ unworld f.toBaseIso v ↔ u ≪ v := mem_unworld_iff f v.time u

theorem correlation_congr {M N : Model (signature V) P}
    (same : corrOf (symbols 0).toBase M = corrOf (symbols 0).toBase N) :
    corrOf (symbols 0).toBase (inverseModel f.toBaseIso M) =
      corrOf (symbols 0).toBase (inverseModel f.toBaseIso N) := by
  funext p h a b
  exact congrArg (fun κ => κ p (forward f.toBaseIso h) a b) same

theorem forward_correlation_congr {M N : Model (signature V) P}
    (same : corrOf (symbols 0).toBase M = corrOf (symbols 0).toBase (inverseModel f.toBaseIso N)) :
    corrOf (symbols 0).toBase (model f.toBaseIso M) = corrOf (symbols 0).toBase N := by
  funext p h a b
  have h' := congrArg (fun κ => κ p (backward f.toBaseIso h) a b) same
  change corrOf (symbols 0).toBase M p (backward f.toBaseIso h) a b =
    corrOf (symbols 0).toBase N p (forward f.toBaseIso (backward f.toBaseIso h)) a b at h'
  rw [forward_backward] at h'
  exact h'

def protocol (Proto : Protocol (signature V) P (symbols 0).toBase) : Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => inverseModel f.toBaseIso M ∈ Proto.executions
  env := fun M => Proto.env (inverseModel f.toBaseIso M)
  fair := fun M => Proto.fair (inverseModel f.toBaseIso M)
  fair_sequential := by
    intro M fair p live
    apply (inverse_sequential f M.history.val p).mp
    exact Proto.fair_sequential (inverseModel f.toBaseIso M) fair p
      ((inverse_sat f.toBaseIso M (symbols 0).toBase.live (finalWorld M p)).mpr live)
  fair_observes := by
    intro M fair p live w member A label liveW
    have oldW := (mem_unworld_iff f M.history.val w).mpr member
    have oldP := (inverse_sat f.toBaseIso M (symbols 0).toBase.live (finalWorld M p)).mpr live
    have oldLive : IsLive (symbols 0).toBase (inverseModel f.toBaseIso M)
        (unworld f.toBaseIso w).place (unworld f.toBaseIso w).time := by
      change IsLive (symbols 0).toBase M w.place (forward f.toBaseIso (backward f.toBaseIso w.time))
      rwa [forward_backward]
    obtain ⟨e,he,ep,observed⟩ := Proto.fair_observes (inverseModel f.toBaseIso M) fair p oldP
      (unworld f.toBaseIso w) oldW (raw (inv f.toBaseIso) A) (unworld_label f.toBaseIso label) oldLive
    have inM : world f.toBaseIso e ∈ M.history.val := by
      have := mem_map f.toBaseIso he
      simpa only [inverse_history,forward_backward] using this
    refine ⟨world f.toBaseIso e,inM,ep,?_⟩
    have imageObserved := (observedAt_rename f.toBaseIso (inverseModel f.toBaseIso M) e
      (Formula.ofEvent (raw (inv f.toBaseIso) A))).mpr observed
    change ObservedAt (model f.toBaseIso (inverseModel f.toBaseIso M)) (world f.toBaseIso e)
      (Formula.ofEvent (raw f.toBaseIso (raw (inv f.toBaseIso) A))) at imageObserved
    rwa [raw_inverse,model_inverse] at imageObserved
  local_closure := by
    intro M sources
    apply Proto.local_closure
    intro w hw A label
    have inM : world f.toBaseIso w ∈ M.history.val := by
      have := mem_map f.toBaseIso hw
      simpa only [inverse_history,forward_backward] using this
    obtain ⟨N,execN,topN,corrN,memN⟩ :=
      sources (world f.toBaseIso w) inM (raw f.toBaseIso A) (world_label f.toBaseIso label)
    have oldMem : w ∈ (inverseModel f.toBaseIso N).history.val := by
      have := (mem_unworld_iff f N.history.val (world f.toBaseIso w)).mpr memN
      rwa [unworld_world] at this
    exact ⟨inverseModel f.toBaseIso N,execN,topN,correlation_congr f corrN,oldMem⟩
  propose_free := by
    intro M N exec top pred w v label added
    refine Proto.propose_free (inverseModel f.toBaseIso M) (inverseModel f.toBaseIso N) exec top
      ?_ (unworld f.toBaseIso w) v ((inverse_critical_event_iff f w ⟨.propose,[v]⟩ trivial).mpr label) ?_
    · change (fun p h => N.predInterp p (forward f.toBaseIso h)) = (fun p h => M.predInterp p (forward f.toBaseIso h))
      rw [pred]
    · intro t
      have left : t ∈ (inverseModel f.toBaseIso N).history.val ↔ world f.toBaseIso t ∈ N.history.val := by
        have h := mem_unworld_iff f N.history.val (world f.toBaseIso t)
        rwa [unworld_world] at h
      have right : t ∈ (inverseModel f.toBaseIso M).history.val ↔ world f.toBaseIso t ∈ M.history.val := by
        have h := mem_unworld_iff f M.history.val (world f.toBaseIso t)
        rwa [unworld_world] at h
      rw [left,added,right]
      apply or_congr Iff.rfl
      constructor
      · intro eq
        have h := congrArg (unworld f.toBaseIso) eq
        rwa [unworld_world] at h
      · intro eq
        rw [eq,world_unworld]
  fair_completion := by
    intro M exec env Live seq
    have oldSeq : ∀ p ∈ Live, isSequential p (inverseModel f.toBaseIso M).history.val :=
      fun p hp => (inverse_sequential f M.history.val p).mpr (seq p hp)
    obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
      Proto.fair_completion (inverseModel f.toBaseIso M) exec env Live oldSeq
    refine ⟨model f.toBaseIso N,?_,?_,?_,topN,forward_correlation_congr f corrN,?_,?_,?_⟩
    · change inverseModel f.toBaseIso (model f.toBaseIso N) ∈ Proto.executions
      rwa [inverse_model]
    · change Proto.fair (inverseModel f.toBaseIso (model f.toBaseIso N))
      rwa [inverse_model]
    · change Proto.env (inverseModel f.toBaseIso (model f.toBaseIso N))
      rwa [inverse_model]
    · intro p h
      exact marks p (backward f.toBaseIso h)
    · intro w hw
      have old := (mem_unworld_iff f M.history.val w).mpr hw
      have newer := mem_map f.toBaseIso (sub (unworld f.toBaseIso w) old)
      rwa [world_unworld] at newer
    · intro w hw fresh
      obtain ⟨u,hu,rfl⟩ := (mem_iff f.toBaseIso N.history.val w).mp hw
      have oldFresh : u ∉ (inverseModel f.toBaseIso M).history.val := by
        intro old
        have back := mem_map f.toBaseIso old
        rw [inverse_history] at back
        rw [forward_backward] at back
        exact fresh back
      refine ⟨(control u hu oldFresh).1,?_⟩
      intro v proposal
      exact (control u hu oldFresh).2 v
        ((critical_event_iff f u ⟨.propose,[v]⟩ trivial).mp proposal)

theorem hiding_completion (Proto : Protocol (signature V) P (symbols 0).toBase)
    (hide : Proto.HidingCompletion) : (protocol f Proto).HidingCompletion := by
  intro M exec env Live Vis seq down visible
  let oldVis (w : World P (signature V).EventType) := Vis (world f.toBaseIso w)
  have oldSeq : ∀ p ∈ Live, isSequential p (inverseModel f.toBaseIso M).history.val :=
    fun p hp => (inverse_sequential f M.history.val p).mpr (seq p hp)
  have oldDown : ∀ w ∈ (inverseModel f.toBaseIso M).history.val, oldVis w →
      ∀ u, u ≪ w → oldVis u := by
    intro w hw vis u prior
    have member := mem_map f.toBaseIso hw
    rw [inverse_history] at member
    rw [forward_backward] at member
    exact down (world f.toBaseIso w) member vis (world f.toBaseIso u) ((accessible_iff f.toBaseIso u w).mpr prior)
  have oldVisible : ∀ w ∈ (inverseModel f.toBaseIso M).history.val, w.place ∈ Live → oldVis w := by
    intro w hw live
    have member := mem_map f.toBaseIso hw
    rw [inverse_history] at member
    rw [forward_backward] at member
    exact visible (world f.toBaseIso w) member live
  obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
    hide (inverseModel f.toBaseIso M) exec env Live oldVis oldSeq oldDown oldVisible
  refine ⟨model f.toBaseIso N,?_,?_,?_,topN,forward_correlation_congr f corrN,?_,?_,?_⟩
  · change inverseModel f.toBaseIso (model f.toBaseIso N) ∈ Proto.executions
    rwa [inverse_model]
  · change Proto.fair (inverseModel f.toBaseIso (model f.toBaseIso N))
    rwa [inverse_model]
  · change Proto.env (inverseModel f.toBaseIso (model f.toBaseIso N))
    rwa [inverse_model]
  · intro p h
    exact marks p (backward f.toBaseIso h)
  · intro w hw
    have old := (mem_unworld_iff f M.history.val w).mpr hw
    have newer := mem_map f.toBaseIso (sub (unworld f.toBaseIso w) old)
    rwa [world_unworld] at newer
  · intro w hw fresh
    obtain ⟨u,hu,rfl⟩ := (mem_iff f.toBaseIso N.history.val w).mp hw
    have oldFresh : u ∉ (inverseModel f.toBaseIso M).history.val := by
      intro old
      have back := mem_map f.toBaseIso old
      rw [inverse_history] at back
      rw [forward_backward] at back
      exact fresh back
    have allowed := control u hu oldFresh
    refine ⟨allowed.1,?_⟩
    intro z before old
    have oldZ := (mem_unworld_iff f M.history.val z).mpr old
    have prior : unworld f.toBaseIso z ≪ u := by
      have mapped := (unworld_accessible f z (world f.toBaseIso u)).mpr before
      rwa [unworld_world] at mapped
    have vis := allowed.2 (unworld f.toBaseIso z) prior oldZ
    change Vis (world f.toBaseIso (unworld f.toBaseIso z)) at vis
    rwa [world_unworld] at vis

theorem correctOn (Proto : Protocol (signature V) P (symbols 0).toBase)
    (correct : HBB4.Local.CorrectOn Proto kept)
    (only : ∀ M ∈ (protocol f Proto).executions, ∀ a v,
      Occurs M ((symbols 0).toBase.deliver a v) → a ∈ kept) :
    HBB4.Local.CorrectOn (protocol f Proto) kept := by
  refine ⟨?_,?_,?_⟩
  · intro M exec env a b v u edge first second
    have firstKept := only M exec a v first
    have secondKept := only M exec b u second
    apply correct.1 (inverseModel f.toBaseIso M) exec env a b v u
    · intro p
      exact (inverse_sat f.toBaseIso M (Formula.ofPredicate ⟨(symbols 0).toBase.correlationSymb,[a,b]⟩)
        (finalWorld M p)).mpr (edge p)
    · exact (inverse_occurs f M ((symbols 0).toBase.deliver a v) (frm_deliver f 0 a v firstKept)).mpr first
    · exact (inverse_occurs f M ((symbols 0).toBase.deliver b u) (frm_deliver f 0 b u secondKept)).mpr second
  · intro M exec env fair l v targeted quorum unique seen p live
    have oldQ : ∃ Q ∈ ((inverseModel f.toBaseIso M).learner l).quorums,
        ∀ q ∈ Q,
          (⟪finalWorld (inverseModel f.toBaseIso M) q⟫ ⊨[inverseModel f.toBaseIso M] (symbols 0).toBase.live) := by
      obtain ⟨Q,qQ,qLive⟩ := quorum
      exact ⟨Q,qQ,fun q hq => (inverse_sat f.toBaseIso M (symbols 0).toBase.live (finalWorld M q)).mpr (qLive q hq)⟩
    have oldUnique : UniqueOccurrence (inverseModel f.toBaseIso M) (symbols 0).toBase.propose := by
      obtain ⟨v,hv,unique⟩ := unique
      exact ⟨v,(inverse_occurs f M ((symbols 0).toBase.propose v)).mpr hv,
        fun u hu => unique u ((inverse_occurs f M ((symbols 0).toBase.propose u)).mp hu)⟩
    have oldSeen : ∃ e ∈ (inverseModel f.toBaseIso M).history.val,
        (⟪e⟫ ⊨[inverseModel f.toBaseIso M] (symbols 0).toBase.live) ∧
        ObservedAt (inverseModel f.toBaseIso M) e ((symbols 0).toBase.propose v) := by
      obtain ⟨e,he,hl,hs⟩ := seen
      exact ⟨unworld f.toBaseIso e,(mem_unworld_iff f M.history.val e).mpr he,
        (inverse_sat f.toBaseIso M (symbols 0).toBase.live e).mpr hl,
        (inverse_observedAt f M e ((symbols 0).toBase.propose v)).mpr hs⟩
    exact (inverse_occursAt f M p ((symbols 0).toBase.deliver l v) (frm_deliver f 0 l v targeted)).mp
      (correct.2.1 (inverseModel f.toBaseIso M) exec env fair l v targeted oldQ oldUnique oldSeen p
        ((inverse_sat f.toBaseIso M (symbols 0).toBase.live (finalWorld M p)).mpr live))
  · intro M exec env fair a b v targeted edge quorum delivered p live
    have sourceKept := only M exec a v delivered
    have oldEdge : ∀ q,
        Correlated (inverseModel f.toBaseIso M) (symbols 0).toBase.correlationSymb
          (finalWorld (inverseModel f.toBaseIso M) q) a b :=
      fun q => (inverse_sat f.toBaseIso M (Formula.ofPredicate ⟨(symbols 0).toBase.correlationSymb,[a,b]⟩)
        (finalWorld M q)).mpr (edge q)
    have oldQ : ∃ Q ∈ ((inverseModel f.toBaseIso M).learner b).quorums,
        ∀ q ∈ Q,
          (⟪finalWorld (inverseModel f.toBaseIso M) q⟫ ⊨[inverseModel f.toBaseIso M] (symbols 0).toBase.live) := by
      obtain ⟨Q,qQ,qLive⟩ := quorum
      exact ⟨Q,qQ,fun q hq => (inverse_sat f.toBaseIso M (symbols 0).toBase.live (finalWorld M q)).mpr (qLive q hq)⟩
    exact (inverse_occursAt f M p ((symbols 0).toBase.deliver b v) (frm_deliver f 0 b v targeted)).mp
      (correct.2.2 (inverseModel f.toBaseIso M) exec env fair a b v targeted oldEdge oldQ
        ((inverse_occurs f M ((symbols 0).toBase.deliver a v) (frm_deliver f 0 a v sourceKept)).mpr delivered) p
        ((inverse_sat f.toBaseIso M (symbols 0).toBase.live (finalWorld M p)).mpr live))

omit [Nonempty P] in
theorem cone_member (d z : World P (signature V).EventType) :
    z ∈ cone (world f.toBaseIso d) ↔ ∃ u ∈ cone d, z = world f.toBaseIso u := by
  constructor
  · intro hz
    rcases mem_cone.mp hz with rfl | prior
    · exact ⟨d,mem_cone.mpr (Or.inl rfl),rfl⟩
    · obtain ⟨u,hu,eq⟩ := (mem_iff f.toBaseIso d.time z).mp prior
      exact ⟨u,mem_cone.mpr (Or.inr hu),eq⟩
  · rintro ⟨u,hu,rfl⟩
    rcases mem_cone.mp hu with rfl | prior
    · exact mem_cone.mpr (Or.inl rfl)
    · exact mem_cone.mpr (Or.inr ((accessible_iff f.toBaseIso u d).mpr prior))

omit [Nonempty P] in
theorem honest (d : World P (signature V).EventType) (hh : HonestCone d) : HonestCone (world f.toBaseIso d) := by
  intro p z t hz ht zp tp
  obtain ⟨u,hu,rfl⟩ := (cone_member f d z).mp hz
  obtain ⟨v,hv,rfl⟩ := (cone_member f d t).mp ht
  rcases hh p u v hu hv zp tp with before | after | eq
  · exact Or.inl ((accessible_iff f.toBaseIso u v).mpr before)
  · exact Or.inr (Or.inl ((accessible_iff f.toBaseIso v u).mpr after))
  · exact Or.inr (Or.inr (congrArg (world f.toBaseIso) eq))

omit [Nonempty P] in
theorem afterProposal (d : World P (signature V).EventType)
    (after : AfterProposal (symbols 0).toBase d) : AfterProposal (symbols 0).toBase (world f.toBaseIso d) := by
  intro t ht author
  obtain ⟨u,hu,rfl⟩ := (cone_member f d t).mp ht
  obtain ⟨s,hs,v,label⟩ := after u hu author
  exact ⟨world f.toBaseIso s,(accessible_iff f.toBaseIso s u).mpr hs,v,
    (critical_event_iff f s ⟨.propose,[v]⟩ trivial).mpr label⟩

omit [Nonempty P] in
theorem usesOnly (Q : Set P) (d : World P (signature V).EventType)
    (within : UsesOnly Q d) : UsesOnly Q (world f.toBaseIso d) := by
  refine ⟨within.1,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := (mem_iff f.toBaseIso d.time t).mp ht
  exact within.2 u hu

theorem valid_rename (M : Model (signature V) P) (φ : Formula (signature V))
    (valid : □W⊨[M] φ) : □W⊨[model f.toBaseIso M] frm f.toBaseIso φ := by
  intro w hw
  obtain ⟨k,hk,he⟩ := possible_image f.toBaseIso M.history.val hw
  let s : World P (signature V).EventType := (w.place,f.equiv.invFun w.event,k)
  have equal : world f.toBaseIso s = w := by
    rcases w with ⟨p,e,t⟩
    change t = forward f.toBaseIso k at he
    change (p,f.equiv.toFun (f.equiv.invFun e),forward f.toBaseIso k) = (p,e,t)
    rw [he,f.equiv.right_inv]
  exact equal ▸ (sat_rename f.toBaseIso M φ s).mpr (valid hk)

theorem thyLive (M : Model (signature V) P) (h : M ⊨ᵀ ThyLive (symbols 0).liveSymb) :
    Theory.Valid (model f.toBaseIso M) (ThyLive (symbols 0).liveSymb) := by
  have body {ψ : Formula (signature V)} (hb : KnowledgeBody ψ) :
      ∃ φ, KnowledgeBody φ ∧ frm f.toBaseIso φ = ψ := by
    cases hb with
    | event E =>
      exact ⟨_,.event (raw (inv f.toBaseIso) E),congrArg Formula.ofEvent (raw_inverse f.toBaseIso E)⟩
    | known E =>
      exact ⟨_,.known (raw (inv f.toBaseIso) E),
        congrArg (fun e => ♢ᶠ↓[[]] (Formula.ofEvent e)) (raw_inverse f.toBaseIso E)⟩
    | quorum l E =>
      exact ⟨_,.quorum l (raw (inv f.toBaseIso) E),
        congrArg (fun e => □ᶠ↓[[l]] (Formula.ofEvent e)) (raw_inverse f.toBaseIso E)⟩
  intro φ hφ
  rcases hφ with rfl | rfl | ⟨ls,ψ,hψ,rfl⟩ | ⟨ls,ψ,hψ,rfl⟩
  · exact valid_rename f M _ (thyLive_liveAlways h)
  · exact valid_rename f M _ (thyLive_liveSeq h)
  · obtain ⟨φ,hb,rfl⟩ := body hψ
    exact valid_rename f M _ (thyLive_knowledgeDiamond h ls φ hb)
  · obtain ⟨φ,hb,rfl⟩ := body hψ
    exact valid_rename f M _ (thyLive_knowledgeBox h ls φ hb)

theorem network (Proto : Protocol (signature V) P (symbols 0).toBase)
    (network : ∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) :
    ∀ M, (protocol f Proto).fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb := by
  intro M fair
  have transported := thyLive f (inverseModel f.toBaseIso M) (network (inverseModel f.toBaseIso M) fair)
  rwa [model_inverse] at transported

section Exposure

open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)

variable (g : Iso V kept)

theorem inverse_correlation (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) (M : Model (signature V) P)
    (fixed : corrOf (symbols 0).toBase M = κ) :
    corrOf (symbols 0).toBase (inverseModel g.toBaseIso M) = κ := by
  funext p h a b
  change corrOf (symbols 0).toBase M p (forward g.toBaseIso h) a b = κ p h a b
  rw [fixed,exposure p (forward g.toBaseIso h) h (sequential_iff g.toBaseIso h)]

theorem correlation_of_inverse (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) (M : Model (signature V) P)
    (fixed : corrOf (symbols 0).toBase (inverseModel g.toBaseIso M) = κ) :
    corrOf (symbols 0).toBase M = κ := by
  funext p h a b
  have fixedAt := congrArg (fun k => k p (backward g.toBaseIso h) a b) fixed
  change corrOf (symbols 0).toBase M p (forward g.toBaseIso (backward g.toBaseIso h)) a b =
    κ p (backward g.toBaseIso h) a b at fixedAt
  rw [forward_backward,exposure p (backward g.toBaseIso h) h (inverse_sequential g h)] at fixedAt
  exact fixedAt

theorem environment_iff (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (M : Model (signature V) P) :
    Environment B T κ 0 (inverseModel g.toBaseIso M) ↔ Environment B T κ 0 M := by
  constructor
  · intro valid
    exact ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid valid.2.1
      (correlation_of_inverse g κ exposure M valid.2.2)
      (fun p => (inverse_sequential g M.history.val p).mp)
  · intro valid
    exact ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid valid.2.1
      (inverse_correlation g κ exposure M valid.2.2)
      (fun p => (inverse_sequential g M.history.val p).mpr)

theorem environment_eq (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (fixed : Proto.env = Environment B T κ 0) :
    (protocol g Proto).env = Environment B T κ 0 := by
  funext M
  apply propext
  change Proto.env (inverseModel g.toBaseIso M) ↔ _
  rw [fixed]
  exact environment_iff g T κ B exposure stable M

theorem within {T : Topology (signature V) P} {cap : Nat}
    (x : TopologyDepth.Synthesis.Target T) (M : Model (signature V) P)
    (targeted : x.learner ∈ kept) (good : TopologyDepth.Synthesis.Within cap x M) :
    TopologyDepth.Synthesis.Within cap x (model g.toBaseIso M) := by
  obtain ⟨marks,happy,unique,d,hd,delivered,author,only,hh,after,depth⟩ := good
  refine ⟨?_,?_,?_,world g.toBaseIso d,mem_map g.toBaseIso hd,?_,author,usesOnly g x.quorum d only,
    honest g d hh,afterProposal g d after,?_⟩
  · intro p h
    exact marks p (backward g.toBaseIso h)
  · obtain ⟨quorum,one,seen⟩ := happy
    refine ⟨?_,?_,?_⟩
    · obtain ⟨Q,qQ,liveQ⟩ := quorum
      exact ⟨Q,qQ,fun p hp => (sat g.toBaseIso M (symbols 0).toBase.live (finalWorld M p)).mpr (liveQ p hp)⟩
    · obtain ⟨v,hv,one⟩ := one
      exact ⟨v,(occurs g M ((symbols 0).toBase.propose v)).mpr hv,
        fun u hu => one u ((occurs g M ((symbols 0).toBase.propose u)).mp hu)⟩
    · obtain ⟨e,he,hl,hs⟩ := seen
      exact ⟨world g.toBaseIso e,mem_map g.toBaseIso he,(sat g.toBaseIso M (symbols 0).toBase.live e).mpr hl,
        (observedAt g M e ((symbols 0).toBase.propose x.value)).mpr hs⟩
  · obtain ⟨s,hs,label,one⟩ := unique
    refine ⟨world g.toBaseIso s,mem_map g.toBaseIso hs,
      (critical_event_iff g s ⟨.propose,[x.value]⟩ trivial).mpr label,?_⟩
    intro w hw v labelW
    obtain ⟨u,hu,rfl⟩ := (mem_iff g.toBaseIso M.history.val w).mp hw
    exact congrArg (world g.toBaseIso) (one u hu v
      ((critical_event_iff g u ⟨.propose,[v]⟩ trivial).mp labelW))
  · exact (sat g.toBaseIso M ((symbols 0).toBase.deliver x.learner x.value) d
      (frm_deliver g 0 x.learner x.value targeted)).mpr delivered
  · change PreHistory.height (forward g.toBaseIso d.time) ≤ cap
    rwa [HistoryRelabel.height]

end Exposure

/-- info: 'ModalDistribution.LowerBound.SelectiveEventProtocolTransport.hiding_completion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_completion

end ModalDistribution.LowerBound.SelectiveEventProtocolTransport
