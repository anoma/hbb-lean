import ModalDistribution.LowerBound.SyntaxTransport.PayloadEventAutomorphism
import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # Protocol covariance under a payload-only permutation

The event permutation changes payload slots while preserving all learner
identifiers. Correctness, hiding completion, the original exposure
correlation and budgets, and the original ThyLive are transported.
-/
namespace ModalDistribution.LowerBound.PayloadProtocolTransport
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open BudgetDepth.Rounds (signature symbols)
open SelectiveEventAutomorphism
open PayloadEventAutomorphism
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]
variable (f : V ≃ V)

theorem occurs (M : Model (signature V) P) (φ : Formula (signature V)) (fixed : frm (iso f) φ = φ := by simp) :
    Occurs (model (iso f) M) φ ↔ Occurs M φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) M.history.val t).mp ht
    exact ⟨u,hu,(sat (iso f) M φ u fixed).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world (iso f) u,mem_map (iso f) hu,(sat (iso f) M φ u fixed).mpr hs⟩

theorem occursAt (M : Model (signature V) P) (p : P) (φ : Formula (signature V))
    (fixed : frm (iso f) φ = φ := by simp) :
    OccursAt (model (iso f) M) p φ ↔ OccursAt M p φ := by
  constructor
  · rintro ⟨t,ht,hp,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) M.history.val t).mp ht
    exact ⟨u,hu,hp,(sat (iso f) M φ u fixed).mp hs⟩
  · rintro ⟨u,hu,hp,hs⟩
    exact ⟨world (iso f) u,mem_map (iso f) hu,hp,(sat (iso f) M φ u fixed).mpr hs⟩

theorem observedAt (M : Model (signature V) P) (w : World P (signature V).EventType) (φ : Formula (signature V))
    (fixed : frm (iso f) φ = φ := by simp) :
    ObservedAt (model (iso f) M) (world (iso f) w) φ ↔ ObservedAt M w φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) w.time t).mp ht
    exact ⟨u,hu,(sat (iso f) M φ u fixed).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world (iso f) u,mem_map (iso f) hu,(sat (iso f) M φ u fixed).mpr hs⟩

theorem inverse_occurs (M : Model (signature V) P) (φ : Formula (signature V)) (fixed : frm (iso f) φ = φ := by simp) :
    Occurs (inverseModel (iso f) M) φ ↔ Occurs M φ := by
  have h := occurs f (inverseModel (iso f) M) φ fixed
  rw [model_inverse] at h
  exact h.symm

theorem inverse_occursAt (M : Model (signature V) P) (p : P) (φ : Formula (signature V))
    (fixed : frm (iso f) φ = φ := by simp) :
    OccursAt (inverseModel (iso f) M) p φ ↔ OccursAt M p φ := by
  have h := occursAt f (inverseModel (iso f) M) p φ fixed
  rw [model_inverse] at h
  exact h.symm

theorem inverse_observedAt (M : Model (signature V) P) (w : World P (signature V).EventType)
    (φ : Formula (signature V)) (fixed : frm (iso f) φ = φ := by simp) :
    ObservedAt (inverseModel (iso f) M) (unworld (iso f) w) φ ↔ ObservedAt M w φ := by
  have h := observedAt f (inverseModel (iso f) M) (unworld (iso f) w) φ fixed
  rw [model_inverse,world_unworld] at h
  exact h.symm

omit [Nonempty P] in
theorem mem_unworld_iff (h : PreHistory P (signature V).EventType) (w : World P (signature V).EventType) :
    unworld (iso f) w ∈ backward (iso f) h ↔ w ∈ h := by
  have h' := mem_world_iff (iso f) (backward (iso f) h) (unworld (iso f) w)
  rw [world_unworld,forward_backward] at h'
  exact h'.symm

omit [Nonempty P] in
theorem inverse_sequential (h : PreHistory P (signature V).EventType) (p : P) :
    isSequential p (backward (iso f) h) ↔ isSequential p h := by
  have h' := sequential_iff (iso f) (backward (iso f) h) p
  rw [forward_backward] at h'
  exact h'.symm

omit [Nonempty P] in
theorem unworld_accessible (u v : World P (signature V).EventType) :
    unworld (iso f) u ≪ unworld (iso f) v ↔ u ≪ v := mem_unworld_iff f v.time u

theorem correlation_congr {M N : Model (signature V) P}
    (same : corrOf (symbols 0).toBase M = corrOf (symbols 0).toBase N) :
    corrOf (symbols 0).toBase (inverseModel (iso f) M) = corrOf (symbols 0).toBase (inverseModel (iso f) N) := by
  funext p h a b
  exact congrArg (fun κ => κ p (forward (iso f) h) a b) same

theorem forward_correlation_congr {M N : Model (signature V) P}
    (same : corrOf (symbols 0).toBase M = corrOf (symbols 0).toBase (inverseModel (iso f) N)) :
    corrOf (symbols 0).toBase (model (iso f) M) = corrOf (symbols 0).toBase N := by
  funext p h a b
  have h' := congrArg (fun κ => κ p (backward (iso f) h) a b) same
  change corrOf (symbols 0).toBase M p (backward (iso f) h) a b =
    corrOf (symbols 0).toBase N p (forward (iso f) (backward (iso f) h)) a b at h'
  rw [forward_backward] at h'
  exact h'

def protocol (Proto : Protocol (signature V) P (symbols 0).toBase) : Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => inverseModel (iso f) M ∈ Proto.executions
  env := fun M => Proto.env (inverseModel (iso f) M)
  fair := fun M => Proto.fair (inverseModel (iso f) M)
  fair_sequential := by
    intro M fair p live
    apply (inverse_sequential f M.history.val p).mp
    exact Proto.fair_sequential (inverseModel (iso f) M) fair p
      ((inverse_sat (iso f) M (symbols 0).toBase.live (finalWorld M p)).mpr live)
  fair_observes := by
    intro M fair p live w member A label liveW
    have oldW := (mem_unworld_iff f M.history.val w).mpr member
    have oldP := (inverse_sat (iso f) M (symbols 0).toBase.live (finalWorld M p)).mpr live
    have oldLive :
        IsLive (symbols 0).toBase (inverseModel (iso f) M) (unworld (iso f) w).place (unworld (iso f) w).time := by
      change IsLive (symbols 0).toBase M w.place (forward (iso f) (backward (iso f) w.time))
      rwa [forward_backward]
    obtain ⟨e,he,ep,observed⟩ := Proto.fair_observes (inverseModel (iso f) M) fair p oldP
      (unworld (iso f) w) oldW (raw (inv (iso f)) A) (unworld_label (iso f) label) oldLive
    have inM : world (iso f) e ∈ M.history.val := by
      have := mem_map (iso f) he
      simpa only [inverse_history,forward_backward] using this
    refine ⟨world (iso f) e,inM,ep,?_⟩
    have imageObserved := (observedAt_rename (iso f) (inverseModel (iso f) M) e
      (Formula.ofEvent (raw (inv (iso f)) A))).mpr observed
    change ObservedAt (model (iso f) (inverseModel (iso f) M)) (world (iso f) e)
      (Formula.ofEvent (raw (iso f) (raw (inv (iso f)) A))) at imageObserved
    rwa [raw_inverse,model_inverse] at imageObserved
  local_closure := by
    intro M sources
    apply Proto.local_closure
    intro w hw A label
    have inM : world (iso f) w ∈ M.history.val := by
      have := mem_map (iso f) hw
      simpa only [inverse_history,forward_backward] using this
    obtain ⟨N,execN,topN,corrN,memN⟩ := sources (world (iso f) w) inM (raw (iso f) A) (world_label (iso f) label)
    have oldMem : w ∈ (inverseModel (iso f) N).history.val := by
      have := (mem_unworld_iff f N.history.val (world (iso f) w)).mpr memN
      rwa [unworld_world] at this
    exact ⟨inverseModel (iso f) N,execN,topN,correlation_congr f corrN,oldMem⟩
  propose_free := by
    intro M N exec top pred w v label added
    refine Proto.propose_free (inverseModel (iso f) M) (inverseModel (iso f) N) exec top
      ?_ (unworld (iso f) w) (f.invFun v) ((inverse_proposal_iff f w v).mpr label) ?_
    · change (fun p h => N.predInterp p (forward (iso f) h)) = (fun p h => M.predInterp p (forward (iso f) h))
      rw [pred]
    · intro t
      have left : t ∈ (inverseModel (iso f) N).history.val ↔ world (iso f) t ∈ N.history.val := by
        have h := mem_unworld_iff f N.history.val (world (iso f) t)
        rwa [unworld_world] at h
      have right : t ∈ (inverseModel (iso f) M).history.val ↔ world (iso f) t ∈ M.history.val := by
        have h := mem_unworld_iff f M.history.val (world (iso f) t)
        rwa [unworld_world] at h
      rw [left,added,right]
      apply or_congr Iff.rfl
      constructor
      · intro eq
        have h := congrArg (unworld (iso f)) eq
        rwa [unworld_world] at h
      · intro eq
        rw [eq,world_unworld]
  fair_completion := by
    intro M exec env Live seq
    have oldSeq : ∀ p ∈ Live, isSequential p (inverseModel (iso f) M).history.val :=
      fun p hp => (inverse_sequential f M.history.val p).mpr (seq p hp)
    obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
      Proto.fair_completion (inverseModel (iso f) M) exec env Live oldSeq
    refine ⟨model (iso f) N,?_,?_,?_,topN,forward_correlation_congr f corrN,?_,?_,?_⟩
    · change inverseModel (iso f) (model (iso f) N) ∈ Proto.executions
      rwa [inverse_model]
    · change Proto.fair (inverseModel (iso f) (model (iso f) N))
      rwa [inverse_model]
    · change Proto.env (inverseModel (iso f) (model (iso f) N))
      rwa [inverse_model]
    · intro p h
      exact marks p (backward (iso f) h)
    · intro w hw
      have old := (mem_unworld_iff f M.history.val w).mpr hw
      have newer := mem_map (iso f) (sub (unworld (iso f) w) old)
      rwa [world_unworld] at newer
    · intro w hw fresh
      obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) N.history.val w).mp hw
      have oldFresh : u ∉ (inverseModel (iso f) M).history.val := by
        intro old
        have back := mem_map (iso f) old
        rw [inverse_history] at back
        rw [forward_backward] at back
        exact fresh back
      refine ⟨(control u hu oldFresh).1,?_⟩
      intro v proposal
      apply (control u hu oldFresh).2 (f.invFun v)
      apply (proposal_iff f u (f.invFun v)).mp
      simp only [PayloadEventAutomorphism.apply_inverse f] at proposal ⊢; exact proposal

theorem hiding_completion (Proto : Protocol (signature V) P (symbols 0).toBase)
    (hide : Proto.HidingCompletion) : (protocol f Proto).HidingCompletion := by
  intro M exec env Live Vis seq down visible
  let oldVis (w : World P (signature V).EventType) := Vis (world (iso f) w)
  have oldSeq : ∀ p ∈ Live, isSequential p (inverseModel (iso f) M).history.val :=
    fun p hp => (inverse_sequential f M.history.val p).mpr (seq p hp)
  have oldDown : ∀ w ∈ (inverseModel (iso f) M).history.val, oldVis w →
      ∀ u, u ≪ w → oldVis u := by
    intro w hw vis u prior
    have member := mem_map (iso f) hw
    rw [inverse_history] at member
    rw [forward_backward] at member
    exact down (world (iso f) w) member vis (world (iso f) u) ((accessible_iff (iso f) u w).mpr prior)
  have oldVisible : ∀ w ∈ (inverseModel (iso f) M).history.val, w.place ∈ Live → oldVis w := by
    intro w hw live
    have member := mem_map (iso f) hw
    rw [inverse_history] at member
    rw [forward_backward] at member
    exact visible (world (iso f) w) member live
  obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
    hide (inverseModel (iso f) M) exec env Live oldVis oldSeq oldDown oldVisible
  refine ⟨model (iso f) N,?_,?_,?_,topN,forward_correlation_congr f corrN,?_,?_,?_⟩
  · change inverseModel (iso f) (model (iso f) N) ∈ Proto.executions
    rwa [inverse_model]
  · change Proto.fair (inverseModel (iso f) (model (iso f) N))
    rwa [inverse_model]
  · change Proto.env (inverseModel (iso f) (model (iso f) N))
    rwa [inverse_model]
  · intro p h
    exact marks p (backward (iso f) h)
  · intro w hw
    have old := (mem_unworld_iff f M.history.val w).mpr hw
    have newer := mem_map (iso f) (sub (unworld (iso f) w) old)
    rwa [world_unworld] at newer
  · intro w hw fresh
    obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) N.history.val w).mp hw
    have oldFresh : u ∉ (inverseModel (iso f) M).history.val := by
      intro old
      have back := mem_map (iso f) old
      rw [inverse_history] at back
      rw [forward_backward] at back
      exact fresh back
    have allowed := control u hu oldFresh
    refine ⟨allowed.1,?_⟩
    intro z before old
    have oldZ := (mem_unworld_iff f M.history.val z).mpr old
    have prior : unworld (iso f) z ≪ u := by
      have mapped := (unworld_accessible f z (world (iso f) u)).mpr before
      rwa [unworld_world] at mapped
    have vis := allowed.2 (unworld (iso f) z) prior oldZ
    change Vis (world (iso f) (unworld (iso f) z)) at vis
    rwa [world_unworld] at vis

theorem occurs_rename (M : Model (signature V) P) (φ : Formula (signature V)) :
    Occurs (model (iso f) M) (frm (iso f) φ) ↔ Occurs M φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) M.history.val t).mp ht
    exact ⟨u,hu,(sat_rename (iso f) M φ u).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world (iso f) u,mem_map (iso f) hu,(sat_rename (iso f) M φ u).mpr hs⟩

theorem occursAt_rename (M : Model (signature V) P) (p : P) (φ : Formula (signature V)) :
    OccursAt (model (iso f) M) p (frm (iso f) φ) ↔ OccursAt M p φ := by
  constructor
  · rintro ⟨t,ht,author,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) M.history.val t).mp ht
    exact ⟨u,hu,author,(sat_rename (iso f) M φ u).mp hs⟩
  · rintro ⟨u,hu,author,hs⟩
    exact ⟨world (iso f) u,mem_map (iso f) hu,author,(sat_rename (iso f) M φ u).mpr hs⟩

theorem inverse_occurs_rename (M : Model (signature V) P) (φ : Formula (signature V)) :
    Occurs (inverseModel (iso f) M) φ ↔ Occurs M (frm (iso f) φ) := by
  have renamed := occurs_rename f (inverseModel (iso f) M) φ
  rw [model_inverse] at renamed
  exact renamed.symm

theorem inverse_occursAt_rename (M : Model (signature V) P) (p : P) (φ : Formula (signature V)) :
    OccursAt (inverseModel (iso f) M) p φ ↔ OccursAt M p (frm (iso f) φ) := by
  have renamed := occursAt_rename f (inverseModel (iso f) M) p φ
  rw [model_inverse] at renamed
  exact renamed.symm

theorem inverse_observedAt_rename (M : Model (signature V) P)
    (w : World P (signature V).EventType) (φ : Formula (signature V)) :
    ObservedAt (inverseModel (iso f) M) (unworld (iso f) w) φ ↔
      ObservedAt M w (frm (iso f) φ) := by
  have renamed := SelectiveEventAutomorphism.observedAt_rename (iso f)
    (inverseModel (iso f) M) (unworld (iso f) w) φ
  rw [model_inverse,world_unworld] at renamed
  exact renamed.symm

theorem inverse_proposal (M : Model (signature V) P) (v : V) :
    Occurs (inverseModel (iso f) M) ((symbols 0).toBase.propose (f.invFun v)) ↔
      Occurs M ((symbols 0).toBase.propose v) := by
  simpa only [PayloadEventAutomorphism.frm_propose,PayloadEventAutomorphism.apply_inverse f] using
    inverse_occurs_rename f M ((symbols 0).toBase.propose (f.invFun v))

theorem inverse_delivery (M : Model (signature V) P) (a v : V) :
    Occurs (inverseModel (iso f) M) ((symbols 0).toBase.deliver a (f.invFun v)) ↔
      Occurs M ((symbols 0).toBase.deliver a v) := by
  simpa only [PayloadEventAutomorphism.frm_deliver,PayloadEventAutomorphism.apply_inverse f] using
    inverse_occurs_rename f M ((symbols 0).toBase.deliver a (f.invFun v))

theorem inverse_deliveryAt (M : Model (signature V) P) (p : P) (a v : V) :
    OccursAt (inverseModel (iso f) M) p ((symbols 0).toBase.deliver a (f.invFun v)) ↔
      OccursAt M p ((symbols 0).toBase.deliver a v) := by
  simpa only [PayloadEventAutomorphism.frm_deliver,PayloadEventAutomorphism.apply_inverse f] using
    inverse_occursAt_rename f M p ((symbols 0).toBase.deliver a (f.invFun v))

theorem inverse_seenProposal (M : Model (signature V) P)
    (w : World P (signature V).EventType) (v : V) :
    ObservedAt (inverseModel (iso f) M) (unworld (iso f) w)
        ((symbols 0).toBase.propose (f.invFun v)) ↔
      ObservedAt M w ((symbols 0).toBase.propose v) := by
  simpa only [PayloadEventAutomorphism.frm_propose,PayloadEventAutomorphism.apply_inverse f] using
    inverse_observedAt_rename f M w ((symbols 0).toBase.propose (f.invFun v))

theorem correctOn (Proto : Protocol (signature V) P (symbols 0).toBase) (learners : Set V)
    (correct : HBB4.Local.CorrectOn Proto learners) :
    HBB4.Local.CorrectOn (protocol f Proto) learners := by
  refine ⟨?_,?_,?_⟩
  · intro M exec env a b v u edge first second
    have equal : f.invFun v = f.invFun u := correct.1 (inverseModel (iso f) M) exec env
      a b (f.invFun v) (f.invFun u)
      (fun p => (inverse_sat (iso f) M
        (Formula.ofPredicate ⟨(symbols 0).toBase.correlationSymb,[a,b]⟩)
        (finalWorld M p)).mpr (edge p))
      ((inverse_delivery f M a v).mpr first) ((inverse_delivery f M b u).mpr second)
    have renamed := congrArg f.toFun equal
    simp only [PayloadEventAutomorphism.apply_inverse f] at renamed; exact renamed
  · intro M exec env fair l v targeted quorum unique seen p live
    have oldQ : ∃ Q ∈ ((inverseModel (iso f) M).learner l).quorums,
        ∀ q ∈ Q, (⟪finalWorld (inverseModel (iso f) M) q⟫ ⊨[inverseModel (iso f) M]
          (symbols 0).toBase.live) := by
      obtain ⟨Q,qQ,qLive⟩ := quorum
      exact ⟨Q,qQ,fun q hq => (inverse_sat (iso f) M (symbols 0).toBase.live
        (finalWorld M q)).mpr (qLive q hq)⟩
    have oldUnique : UniqueOccurrence (inverseModel (iso f) M) (symbols 0).toBase.propose := by
      obtain ⟨z,proposed,unique⟩ := unique
      refine ⟨f.invFun z,(inverse_proposal f M z).mpr proposed,?_⟩
      intro u occurred
      have renamed : Occurs M ((symbols 0).toBase.propose (f.toFun u)) := by
        simpa only [PayloadEventAutomorphism.frm_propose] using
          (inverse_occurs_rename f M ((symbols 0).toBase.propose u)).mp occurred
      have equal := congrArg f.invFun (unique (f.toFun u) renamed)
      simp only [PayloadEventAutomorphism.inverse_apply f] at equal; exact equal
    have oldSeen : ∃ e ∈ (inverseModel (iso f) M).history.val,
        (⟪e⟫ ⊨[inverseModel (iso f) M] (symbols 0).toBase.live) ∧
        ObservedAt (inverseModel (iso f) M) e ((symbols 0).toBase.propose (f.invFun v)) := by
      obtain ⟨e,he,hl,hs⟩ := seen
      exact ⟨unworld (iso f) e,(mem_unworld_iff f M.history.val e).mpr he,
        (inverse_sat (iso f) M (symbols 0).toBase.live e).mpr hl,
        (inverse_seenProposal f M e v).mpr hs⟩
    exact (inverse_deliveryAt f M p l v).mp
      (correct.2.1 (inverseModel (iso f) M) exec env fair l (f.invFun v) targeted oldQ oldUnique oldSeen
        p ((inverse_sat (iso f) M (symbols 0).toBase.live (finalWorld M p)).mpr live))
  · intro M exec env fair a b v targeted edge quorum delivered p live
    have oldEdge : ∀ q, Correlated (inverseModel (iso f) M) (symbols 0).toBase.correlationSymb
        (finalWorld (inverseModel (iso f) M) q) a b :=
      fun q => (inverse_sat (iso f) M (Formula.ofPredicate ⟨(symbols 0).toBase.correlationSymb,[a,b]⟩)
        (finalWorld M q)).mpr (edge q)
    have oldQ : ∃ Q ∈ ((inverseModel (iso f) M).learner b).quorums,
        ∀ q ∈ Q, (⟪finalWorld (inverseModel (iso f) M) q⟫ ⊨[inverseModel (iso f) M]
          (symbols 0).toBase.live) := by
      obtain ⟨Q,qQ,qLive⟩ := quorum
      exact ⟨Q,qQ,fun q hq => (inverse_sat (iso f) M (symbols 0).toBase.live
        (finalWorld M q)).mpr (qLive q hq)⟩
    exact (inverse_deliveryAt f M p b v).mp
      (correct.2.2 (inverseModel (iso f) M) exec env fair a b (f.invFun v) targeted oldEdge oldQ
        ((inverse_delivery f M a v).mpr delivered) p
        ((inverse_sat (iso f) M (symbols 0).toBase.live (finalWorld M p)).mpr live))

omit [Nonempty P] in
theorem cone_member (d z : World P (signature V).EventType) :
    z ∈ cone (world (iso f) d) ↔ ∃ u ∈ cone d, z = world (iso f) u := by
  constructor
  · intro hz
    rcases mem_cone.mp hz with rfl | prior
    · exact ⟨d,mem_cone.mpr (Or.inl rfl),rfl⟩
    · obtain ⟨u,hu,eq⟩ := (mem_iff (iso f) d.time z).mp prior
      exact ⟨u,mem_cone.mpr (Or.inr hu),eq⟩
  · rintro ⟨u,hu,rfl⟩
    rcases mem_cone.mp hu with rfl | prior
    · exact mem_cone.mpr (Or.inl rfl)
    · exact mem_cone.mpr (Or.inr ((accessible_iff (iso f) u d).mpr prior))

omit [Nonempty P] in
theorem honest (d : World P (signature V).EventType) (hh : HonestCone d) : HonestCone (world (iso f) d) := by
  intro p z t hz ht zp tp
  obtain ⟨u,hu,rfl⟩ := (cone_member f d z).mp hz
  obtain ⟨v,hv,rfl⟩ := (cone_member f d t).mp ht
  rcases hh p u v hu hv zp tp with before | after | eq
  · exact Or.inl ((accessible_iff (iso f) u v).mpr before)
  · exact Or.inr (Or.inl ((accessible_iff (iso f) v u).mpr after))
  · exact Or.inr (Or.inr (congrArg (world (iso f)) eq))

omit [Nonempty P] in
theorem afterProposal (d : World P (signature V).EventType)
    (after : AfterProposal (symbols 0).toBase d) : AfterProposal (symbols 0).toBase (world (iso f) d) := by
  intro t ht author
  obtain ⟨u,hu,rfl⟩ := (cone_member f d t).mp ht
  obtain ⟨s,hs,v,label⟩ := after u hu author
  exact ⟨world (iso f) s,(accessible_iff (iso f) s u).mpr hs,f.toFun v,
    (proposal_iff f s v).mpr label⟩

omit [Nonempty P] in
theorem usesOnly (Q : Set P) (d : World P (signature V).EventType)
    (within : UsesOnly Q d) : UsesOnly Q (world (iso f) d) := by
  refine ⟨within.1,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := (mem_iff (iso f) d.time t).mp ht
  exact within.2 u hu

theorem valid_rename (M : Model (signature V) P) (φ : Formula (signature V))
    (valid : □W⊨[M] φ) : □W⊨[model (iso f) M] frm (iso f) φ := by
  intro w hw
  obtain ⟨k,hk,he⟩ := possible_image (iso f) M.history.val hw
  let s : World P (signature V).EventType := (w.place,(iso f).equiv.invFun w.event,k)
  have equal : world (iso f) s = w := by
    rcases w with ⟨p,e,t⟩
    change t = forward (iso f) k at he
    change (p,(iso f).equiv.toFun ((iso f).equiv.invFun e),forward (iso f) k) = (p,e,t)
    rw [he,(iso f).equiv.right_inv]
  exact equal ▸ (sat_rename (iso f) M φ s).mpr (valid hk)

theorem thyLive (M : Model (signature V) P) (h : M ⊨ᵀ ThyLive (symbols 0).liveSymb) :
    Theory.Valid (model (iso f) M) (ThyLive (symbols 0).liveSymb) := by
  have body {ψ : Formula (signature V)} (hb : KnowledgeBody ψ) :
      ∃ φ, KnowledgeBody φ ∧ frm (iso f) φ = ψ := by
    cases hb with
    | event E =>
      exact ⟨_,.event (raw (inv (iso f)) E),congrArg Formula.ofEvent (raw_inverse (iso f) E)⟩
    | known E =>
      exact ⟨_,.known (raw (inv (iso f)) E),
        congrArg (fun e => ♢ᶠ↓[[]] (Formula.ofEvent e)) (raw_inverse (iso f) E)⟩
    | quorum l E =>
      exact ⟨_,.quorum l (raw (inv (iso f)) E),
        congrArg (fun e => □ᶠ↓[[l]] (Formula.ofEvent e)) (raw_inverse (iso f) E)⟩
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
  have transported := thyLive f (inverseModel (iso f) M) (network (inverseModel (iso f) M) fair)
  rwa [model_inverse] at transported

section Exposure

open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)

variable (g : V ≃ V)

theorem inverse_correlation (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) (M : Model (signature V) P)
    (fixed : corrOf (symbols 0).toBase M = κ) :
    corrOf (symbols 0).toBase (inverseModel (iso g) M) = κ := by
  funext p h a b
  change corrOf (symbols 0).toBase M p (forward (iso g) h) a b = κ p h a b
  rw [fixed,exposure p (forward (iso g) h) h (sequential_iff (iso g) h)]

theorem correlation_of_inverse (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) (M : Model (signature V) P)
    (fixed : corrOf (symbols 0).toBase (inverseModel (iso g) M) = κ) :
    corrOf (symbols 0).toBase M = κ := by
  funext p h a b
  have fixedAt := congrArg (fun k => k p (backward (iso g) h) a b) fixed
  change corrOf (symbols 0).toBase M p (forward (iso g) (backward (iso g) h)) a b =
    κ p (backward (iso g) h) a b at fixedAt
  rw [forward_backward,exposure p (backward (iso g) h) h (inverse_sequential g h)] at fixedAt
  exact fixedAt

theorem environment_iff (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (M : Model (signature V) P) :
    Environment B T κ 0 (inverseModel (iso g) M) ↔ Environment B T κ 0 M := by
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
  change Proto.env (inverseModel (iso g) M) ↔ _
  rw [fixed]
  exact environment_iff g T κ B exposure stable M

end Exposure

/-- info: 'ModalDistribution.LowerBound.PayloadProtocolTransport.hiding_completion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_completion

/-- info: 'ModalDistribution.LowerBound.PayloadProtocolTransport.correctOn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correctOn

end ModalDistribution.LowerBound.PayloadProtocolTransport
