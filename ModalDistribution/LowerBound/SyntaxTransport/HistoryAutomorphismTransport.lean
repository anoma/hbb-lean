import ModalDistribution.LowerBound.SyntaxTransport.HistoryListAutomorphism
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis
import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # Transport through hereditary list automorphisms

Changing only predecessor-list syntax preserves every formula, all local
permissions and both completion interfaces. Exposure correlations retain
their original interpretation because sequential profiles are unchanged.
-/

namespace ModalDistribution.LowerBound.HistoryAutomorphismTransport

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open HistoryListAutomorphism
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable (f : ListIso (World P S.EventType))

def model (M : Model S P) : Model S P where
  history := map f M.history
  learner := M.learner
  predInterp := fun p h => M.predInterp p (backward f h)

def inverseModel (M : Model S P) : Model S P where
  history := unmap f M.history
  learner := M.learner
  predInterp := fun p h => M.predInterp p (forward f h)

theorem model_inverse (M : Model S P) : model f (inverseModel f M) = M := by
  cases M with
  | mk H κ T =>
    have hist : map f (unmap f H) = H := by
      apply History.ext
      exact forward_backward f H.val
    have pred : (fun p h => κ p (forward f (backward f h))) = κ := by
      funext p h
      rw [forward_backward]
    change Model.mk (map f (unmap f H)) (fun p h => κ p (forward f (backward f h))) T = _
    rw [hist,pred]

theorem inverse_model (M : Model S P) : inverseModel f (model f M) = M := by
  cases M with
  | mk H κ T =>
    have hist : unmap f (map f H) = H := by
      apply History.ext
      exact backward_forward f H.val
    have pred : (fun p h => κ p (backward f (forward f h))) = κ := by
      funext p h
      rw [backward_forward]
    change Model.mk (unmap f (map f H)) (fun p h => κ p (backward f (forward f h))) T = _
    rw [hist,pred]

theorem sat (M : Model S P) (φ : Formula S) (w : World P S.EventType) :
    (⟪world f w⟫ ⊨[model f M] φ) ↔ (⟪w⟫ ⊨[M] φ) := by
  induction φ generalizing w with
  | bot | eq => exact Iff.rfl
  | imp φ ψ hφ hψ => exact imp_congr_ctx (hφ w) (fun _ => hψ w)
  | «forall» body ih => exact forall_congr' (fun v => ih v w)
  | event e =>
    change (w.event = .some ⟨e.sym,e.args⟩ ∧
      world f (w.place,.some ⟨e.sym,e.args⟩,w.time) ∈ forward f M.history.val) ↔ _
    exact and_congr Iff.rfl (mem_world_iff f _ _)
  | predicate e =>
    change (⟨e.sym,e.args⟩ ∈ M.predInterp w.place (backward f (forward f w.time))) ↔ _
    rw [backward_forward]
    rfl
  | past φ ih =>
    constructor
    · rintro ⟨t,ht,hp,h⟩
      obtain ⟨s,hs,rfl⟩ := (mem_iff f w.time t).mp ht
      exact ⟨s,hs,hp,(ih s).mp h⟩
    · rintro ⟨s,hs,hp,h⟩
      exact ⟨world f s,mem_map f hs,hp,(ih s).mpr h⟩
  | atEnd φ ih => exact ih (finalWorld M w.place)
  | diamond ls φ ih =>
    have aux (ls : List S.Value) (acc : Set P) :
        Sat.check (model f M) (fun p => Sat (model f M) p † (forward f w.time) φ) ls acc ↔
        Sat.check M (fun p => Sat M p † w.time φ) ls acc := by
      induction ls generalizing acc with
      | nil => exact exists_congr (fun p => and_congr Iff.rfl (ih (p,†,w.time)))
      | cons l ls ind => exact forall_congr' (fun Q => imp_congr_ctx Iff.rfl (fun _ => ind (acc ∩ Q)))
    exact aux ls Set.univ
  | seq => exact sequential_iff f w.time w.place

theorem inverse_sat (M : Model S P) (φ : Formula S) (w : World P S.EventType) :
    (⟪unworld f w⟫ ⊨[inverseModel f M] φ) ↔ (⟪w⟫ ⊨[M] φ) := by
  have h := sat f (inverseModel f M) φ (unworld f w)
  rw [model_inverse,world_unworld] at h
  exact h.symm

theorem valid (M : Model S P) (φ : Formula S) (h : □W⊨[M] φ) :
    □W⊨[model f M] φ := by
  intro w hw
  obtain ⟨k,hk,he⟩ := possible_image f M.history.val hw
  let s : World P S.EventType := (w.place,w.event,k)
  have equal : world f s = w := by
    rcases w with ⟨p,e,t⟩
    change t = forward f k at he
    change (p,e,forward f k) = (p,e,t)
    rw [he]
  exact equal ▸ (sat f M φ s).mpr (h hk)

theorem theory (M : Model S P) (Θ : Set (Formula S)) (h : M ⊨ᵀ Θ) :
    Theory.Valid (model f M) Θ := by
  intro φ hφ
  exact valid f M φ (h hφ)

theorem occurs (M : Model S P) (φ : Formula S) :
    Occurs (model f M) φ ↔ Occurs M φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff f M.history.val t).mp ht
    exact ⟨u,hu,(sat f M φ u).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world f u,mem_map f hu,(sat f M φ u).mpr hs⟩

theorem occursAt (M : Model S P) (p : P) (φ : Formula S) :
    OccursAt (model f M) p φ ↔ OccursAt M p φ := by
  constructor
  · rintro ⟨t,ht,hp,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff f M.history.val t).mp ht
    exact ⟨u,hu,hp,(sat f M φ u).mp hs⟩
  · rintro ⟨u,hu,hp,hs⟩
    exact ⟨world f u,mem_map f hu,hp,(sat f M φ u).mpr hs⟩

theorem observedAt (M : Model S P) (w : World P S.EventType) (φ : Formula S) :
    ObservedAt (model f M) (world f w) φ ↔ ObservedAt M w φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff f w.time t).mp ht
    exact ⟨u,hu,(sat f M φ u).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world f u,mem_map f hu,(sat f M φ u).mpr hs⟩

theorem inverse_occurs (M : Model S P) (φ : Formula S) :
    Occurs (inverseModel f M) φ ↔ Occurs M φ := by
  have h := occurs f (inverseModel f M) φ
  rw [model_inverse] at h
  exact h.symm

theorem inverse_occursAt (M : Model S P) (p : P) (φ : Formula S) :
    OccursAt (inverseModel f M) p φ ↔ OccursAt M p φ := by
  have h := occursAt f (inverseModel f M) p φ
  rw [model_inverse] at h
  exact h.symm

theorem inverse_observedAt (M : Model S P) (w : World P S.EventType) (φ : Formula S) :
    ObservedAt (inverseModel f M) (unworld f w) φ ↔ ObservedAt M w φ := by
  have h := observedAt f (inverseModel f M) (unworld f w) φ
  rw [model_inverse,world_unworld] at h
  exact h.symm

omit [Nonempty P] in
theorem mem_unworld_iff (h : PreHistory P S.EventType) (w : World P S.EventType) :
    unworld f w ∈ backward f h ↔ w ∈ h := by
  have h' := mem_world_iff f (backward f h) (unworld f w)
  rw [world_unworld,forward_backward] at h'
  exact h'.symm

omit [Nonempty P] in
theorem inverse_sequential (h : PreHistory P S.EventType) (p : P) :
    isSequential p (backward f h) ↔ isSequential p h := by
  have h' := sequential_iff f (backward f h) p
  rw [forward_backward] at h'
  exact h'.symm

omit [Nonempty P] in
theorem unworld_accessible (u v : World P S.EventType) :
    unworld f u ≪ unworld f v ↔ u ≪ v := mem_unworld_iff f v.time u

theorem correlation_congr {σ : ThyHBB4.ProtocolSignature S} {M N : Model S P}
    (same : corrOf σ M = corrOf σ N) :
    corrOf σ (inverseModel f M) = corrOf σ (inverseModel f N) := by
  funext p h a b
  exact congrArg (fun κ => κ p (forward f h) a b) same

theorem forward_correlation_congr {σ : ThyHBB4.ProtocolSignature S} {M N : Model S P}
    (same : corrOf σ M = corrOf σ (inverseModel f N)) :
    corrOf σ (model f M) = corrOf σ N := by
  funext p h a b
  have h' := congrArg (fun κ => κ p (backward f h) a b) same
  change corrOf σ M p (backward f h) a b = corrOf σ N p (forward f (backward f h)) a b at h'
  rw [forward_backward] at h'
  exact h'

def protocol {σ : ThyHBB4.ProtocolSignature S} (Proto : Protocol S P σ) : Protocol S P σ where
  executions := fun M => inverseModel f M ∈ Proto.executions
  env := fun M => Proto.env (inverseModel f M)
  fair := fun M => Proto.fair (inverseModel f M)
  fair_sequential := by
    intro M fair p live
    apply (inverse_sequential f M.history.val p).mp
    exact Proto.fair_sequential (inverseModel f M) fair p
      ((inverse_sat f M σ.live (finalWorld M p)).mpr live)
  fair_observes := by
    intro M fair p live w member A label liveW
    have oldW := (mem_unworld_iff f M.history.val w).mpr member
    have oldP := (inverse_sat f M σ.live (finalWorld M p)).mpr live
    have oldLive : IsLive σ (inverseModel f M) (unworld f w).place (unworld f w).time := by
      change IsLive σ M w.place (forward f (backward f w.time))
      rwa [forward_backward]
    obtain ⟨e,he,ep,observed⟩ := Proto.fair_observes (inverseModel f M) fair p oldP
      (unworld f w) oldW A label oldLive
    have inM : world f e ∈ M.history.val := by
      have := mem_map f he
      simpa only [inverseModel,unmap,forward_backward] using this
    refine ⟨world f e,inM,ep,?_⟩
    have imageObserved := (observedAt f (inverseModel f M) e (Formula.ofEvent A)).mpr observed
    rwa [model_inverse] at imageObserved
  local_closure := by
    intro M sources
    apply Proto.local_closure
    intro w hw A label
    have inM : world f w ∈ M.history.val := by
      have := mem_map f hw
      simpa only [inverseModel,unmap,forward_backward] using this
    obtain ⟨N,execN,topN,corrN,memN⟩ := sources (world f w) inM A label
    have oldMem : w ∈ (inverseModel f N).history.val := by
      have := (mem_unworld_iff f N.history.val (world f w)).mpr memN
      rwa [unworld_world] at this
    exact ⟨inverseModel f N,execN,topN,correlation_congr f corrN,oldMem⟩
  propose_free := by
    intro M N exec top pred w v label added
    refine Proto.propose_free (inverseModel f M) (inverseModel f N) exec top
      ?_ (unworld f w) v label ?_
    · change (fun p h => N.predInterp p (forward f h)) = (fun p h => M.predInterp p (forward f h))
      rw [pred]
    · intro t
      have left : t ∈ (inverseModel f N).history.val ↔ world f t ∈ N.history.val := by
        have h := mem_unworld_iff f N.history.val (world f t)
        rwa [unworld_world] at h
      have right : t ∈ (inverseModel f M).history.val ↔ world f t ∈ M.history.val := by
        have h := mem_unworld_iff f M.history.val (world f t)
        rwa [unworld_world] at h
      rw [left,added,right]
      apply or_congr Iff.rfl
      constructor
      · intro eq
        have h := congrArg (unworld f) eq
        rwa [unworld_world] at h
      · intro eq
        rw [eq,world_unworld]
  fair_completion := by
    intro M exec env Live seq
    have oldSeq : ∀ p ∈ Live, isSequential p (inverseModel f M).history.val :=
      fun p hp => (inverse_sequential f M.history.val p).mpr (seq p hp)
    obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
      Proto.fair_completion (inverseModel f M) exec env Live oldSeq
    refine ⟨model f N,?_,?_,?_,topN,forward_correlation_congr f corrN,?_,?_,?_⟩
    · change inverseModel f (model f N) ∈ Proto.executions
      rwa [inverse_model]
    · change Proto.fair (inverseModel f (model f N))
      rwa [inverse_model]
    · change Proto.env (inverseModel f (model f N))
      rwa [inverse_model]
    · intro p h
      exact marks p (backward f h)
    · intro w hw
      have old := (mem_unworld_iff f M.history.val w).mpr hw
      have newer := mem_map f (sub (unworld f w) old)
      rwa [world_unworld] at newer
    · intro w hw fresh
      obtain ⟨u,hu,rfl⟩ := (mem_iff f N.history.val w).mp hw
      have oldFresh : u ∉ (inverseModel f M).history.val := by
        intro old
        have back := mem_map f old
        dsimp only [inverseModel,unmap] at back
        rw [forward_backward] at back
        exact fresh back
      exact control u hu oldFresh

theorem hiding_completion {σ : ThyHBB4.ProtocolSignature S} (Proto : Protocol S P σ)
    (hide : Proto.HidingCompletion) : (protocol f Proto).HidingCompletion := by
  intro M exec env Live Vis seq down visible
  let oldVis (w : World P S.EventType) := Vis (world f w)
  have oldSeq : ∀ p ∈ Live, isSequential p (inverseModel f M).history.val :=
    fun p hp => (inverse_sequential f M.history.val p).mpr (seq p hp)
  have oldDown : ∀ w ∈ (inverseModel f M).history.val, oldVis w →
      ∀ u, u ≪ w → oldVis u := by
    intro w hw vis u prior
    have member := mem_map f hw
    dsimp only [inverseModel,unmap] at member
    rw [forward_backward] at member
    exact down (world f w) member vis (world f u) ((accessible_iff f u w).mpr prior)
  have oldVisible : ∀ w ∈ (inverseModel f M).history.val, w.place ∈ Live → oldVis w := by
    intro w hw live
    have member := mem_map f hw
    dsimp only [inverseModel,unmap] at member
    rw [forward_backward] at member
    exact visible (world f w) member live
  obtain ⟨N,execN,fairN,envN,topN,corrN,marks,sub,control⟩ :=
    hide (inverseModel f M) exec env Live oldVis oldSeq oldDown oldVisible
  refine ⟨model f N,?_,?_,?_,topN,forward_correlation_congr f corrN,?_,?_,?_⟩
  · change inverseModel f (model f N) ∈ Proto.executions
    rwa [inverse_model]
  · change Proto.fair (inverseModel f (model f N))
    rwa [inverse_model]
  · change Proto.env (inverseModel f (model f N))
    rwa [inverse_model]
  · intro p h
    exact marks p (backward f h)
  · intro w hw
    have old := (mem_unworld_iff f M.history.val w).mpr hw
    have newer := mem_map f (sub (unworld f w) old)
    rwa [world_unworld] at newer
  · intro w hw fresh
    obtain ⟨u,hu,rfl⟩ := (mem_iff f N.history.val w).mp hw
    have oldFresh : u ∉ (inverseModel f M).history.val := by
      intro old
      have back := mem_map f old
      dsimp only [inverseModel,unmap] at back
      rw [forward_backward] at back
      exact fresh back
    have allowed := control u hu oldFresh
    refine ⟨allowed.1,?_⟩
    intro z before old
    have oldZ := (mem_unworld_iff f M.history.val z).mpr old
    have prior : unworld f z ≪ u := by
      have mapped := (unworld_accessible f z (world f u)).mpr before
      rwa [unworld_world] at mapped
    have vis := allowed.2 (unworld f z) prior oldZ
    change Vis (world f (unworld f z)) at vis
    rwa [world_unworld] at vis

theorem correctOn {σ : ThyHBB4.ProtocolSignature S} (Proto : Protocol S P σ)
    (learners : Set S.Value) (correct : HBB4.Local.CorrectOn Proto learners) :
    HBB4.Local.CorrectOn (protocol f Proto) learners := by
  refine ⟨?_,?_,?_⟩
  · intro M exec env a b v u edge first second
    apply correct.1 (inverseModel f M) exec env a b v u
    · intro p
      exact (inverse_sat f M (Formula.ofPredicate ⟨σ.correlationSymb,[a,b]⟩)
        (finalWorld M p)).mpr (edge p)
    · exact (inverse_occurs f M (σ.deliver a v)).mpr first
    · exact (inverse_occurs f M (σ.deliver b u)).mpr second
  · intro M exec env fair l v targeted quorum unique seen p live
    have oldQ : ∃ Q ∈ ((inverseModel f M).learner l).quorums,
        ∀ q ∈ Q, (⟪finalWorld (inverseModel f M) q⟫ ⊨[inverseModel f M] σ.live) := by
      obtain ⟨Q,qQ,qLive⟩ := quorum
      exact ⟨Q,qQ,fun q hq => (inverse_sat f M σ.live (finalWorld M q)).mpr (qLive q hq)⟩
    have oldUnique : UniqueOccurrence (inverseModel f M) σ.propose := by
      obtain ⟨v,hv,unique⟩ := unique
      exact ⟨v,(inverse_occurs f M (σ.propose v)).mpr hv,
        fun u hu => unique u ((inverse_occurs f M (σ.propose u)).mp hu)⟩
    have oldSeen : ∃ e ∈ (inverseModel f M).history.val,
        (⟪e⟫ ⊨[inverseModel f M] σ.live) ∧
        ObservedAt (inverseModel f M) e (σ.propose v) := by
      obtain ⟨e,he,hl,hs⟩ := seen
      exact ⟨unworld f e,(mem_unworld_iff f M.history.val e).mpr he,
        (inverse_sat f M σ.live e).mpr hl,(inverse_observedAt f M e (σ.propose v)).mpr hs⟩
    exact (inverse_occursAt f M p (σ.deliver l v)).mp
      (correct.2.1 (inverseModel f M) exec env fair l v targeted oldQ oldUnique oldSeen p
        ((inverse_sat f M σ.live (finalWorld M p)).mpr live))
  · intro M exec env fair a b v targeted edge quorum delivered p live
    have oldEdge : ∀ q,
        Correlated (inverseModel f M) σ.correlationSymb (finalWorld (inverseModel f M) q) a b :=
      fun q => (inverse_sat f M (Formula.ofPredicate ⟨σ.correlationSymb,[a,b]⟩)
        (finalWorld M q)).mpr (edge q)
    have oldQ : ∃ Q ∈ ((inverseModel f M).learner b).quorums,
        ∀ q ∈ Q, (⟪finalWorld (inverseModel f M) q⟫ ⊨[inverseModel f M] σ.live) := by
      obtain ⟨Q,qQ,qLive⟩ := quorum
      exact ⟨Q,qQ,fun q hq => (inverse_sat f M σ.live (finalWorld M q)).mpr (qLive q hq)⟩
    exact (inverse_occursAt f M p (σ.deliver b v)).mp
      (correct.2.2 (inverseModel f M) exec env fair a b v targeted oldEdge oldQ
        ((inverse_occurs f M (σ.deliver a v)).mpr delivered) p
        ((inverse_sat f M σ.live (finalWorld M p)).mpr live))

theorem correct {σ : ThyHBB4.ProtocolSignature S} (Proto : Protocol S P σ)
    (correct : Proto.Correct) : (protocol f Proto).Correct := by
  apply HBB4.Local.correct_of_correctOn_univ
  apply correctOn f Proto Set.univ
  exact ⟨correct.1,fun M hx he hf l v _ => correct.2.1 M hx he hf l v,
    fun M hx he hf a b v _ => correct.2.2 M hx he hf a b v⟩

theorem network {σ : ThyHBB4.ProtocolSignature S} (Proto : Protocol S P σ)
    (network : ∀ M, Proto.fair M → M ⊨ᵀ ThyLive σ.liveSymb) :
    ∀ M, (protocol f Proto).fair M → M ⊨ᵀ ThyLive σ.liveSymb := by
  intro M fair
  have transported := theory f (inverseModel f M) (ThyLive σ.liveSymb)
    (network (inverseModel f M) fair)
  rwa [model_inverse] at transported

omit [Nonempty P] in
theorem cone_member (d z : World P S.EventType) :
    z ∈ cone (world f d) ↔ ∃ u ∈ cone d, z = world f u := by
  constructor
  · intro hz
    rcases mem_cone.mp hz with rfl | prior
    · exact ⟨d,mem_cone.mpr (Or.inl rfl),rfl⟩
    · obtain ⟨u,hu,eq⟩ := (mem_iff f d.time z).mp prior
      exact ⟨u,mem_cone.mpr (Or.inr hu),eq⟩
  · rintro ⟨u,hu,rfl⟩
    rcases mem_cone.mp hu with rfl | prior
    · exact mem_cone.mpr (Or.inl rfl)
    · exact mem_cone.mpr (Or.inr ((accessible_iff f u d).mpr prior))

omit [Nonempty P] in
theorem honest (d : World P S.EventType) (hh : HonestCone d) : HonestCone (world f d) := by
  intro p z t hz ht zp tp
  obtain ⟨u,hu,rfl⟩ := (cone_member f d z).mp hz
  obtain ⟨v,hv,rfl⟩ := (cone_member f d t).mp ht
  rcases hh p u v hu hv zp tp with before | after | eq
  · exact Or.inl ((accessible_iff f u v).mpr before)
  · exact Or.inr (Or.inl ((accessible_iff f v u).mpr after))
  · exact Or.inr (Or.inr (congrArg (world f) eq))

omit [Nonempty P] in
theorem afterProposal (σ : ThyHBB4.ProtocolSignature S) (d : World P S.EventType)
    (after : AfterProposal σ d) : AfterProposal σ (world f d) := by
  intro t ht author
  obtain ⟨u,hu,rfl⟩ := (cone_member f d t).mp ht
  obtain ⟨s,hs,v,label⟩ := after u hu author
  exact ⟨world f s,(accessible_iff f s u).mpr hs,v,label⟩

omit [Nonempty P] in
theorem usesOnly (Q : Set P) (d : World P S.EventType)
    (within : UsesOnly Q d) : UsesOnly Q (world f d) := by
  refine ⟨within.1,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := (mem_iff f d.time t).mp ht
  exact within.2 u hu

section Exposure

open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)

variable {V : Type}
variable (g : ListIso (World P (signature V).EventType))

theorem inverse_correlation (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) (M : Model (signature V) P)
    (fixed : corrOf (symbols 0).toBase M = κ) :
    corrOf (symbols 0).toBase (inverseModel g M) = κ := by
  funext p h a b
  change corrOf (symbols 0).toBase M p (forward g h) a b = κ p h a b
  rw [fixed,exposure p (forward g h) h (sequential_iff g h)]

theorem correlation_of_inverse (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) (M : Model (signature V) P)
    (fixed : corrOf (symbols 0).toBase (inverseModel g M) = κ) :
    corrOf (symbols 0).toBase M = κ := by
  funext p h a b
  have fixedAt := congrArg (fun k => k p (backward g h) a b) fixed
  change corrOf (symbols 0).toBase M p (forward g (backward g h)) a b =
    κ p (backward g h) a b at fixedAt
  rw [forward_backward,exposure p (backward g h) h (inverse_sequential g h)] at fixedAt
  exact fixedAt

theorem environment_iff (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (M : Model (signature V) P) :
    Environment B T κ 0 (inverseModel g M) ↔ Environment B T κ 0 M := by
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
  change Proto.env (inverseModel g M) ↔ _
  rw [fixed]
  exact environment_iff g T κ B exposure stable M

theorem within {T : Topology (signature V) P} {cap : Nat}
    (x : TopologyDepth.Synthesis.Target T) (M : Model (signature V) P)
    (good : TopologyDepth.Synthesis.Within cap x M) :
    TopologyDepth.Synthesis.Within cap x (model g M) := by
  obtain ⟨marks,happy,unique,d,hd,delivered,author,only,hh,after,depth⟩ := good
  refine ⟨?_,?_,?_,world g d,mem_map g hd,?_,author,usesOnly g x.quorum d only,
    honest g d hh,afterProposal g (symbols 0).toBase d after,?_⟩
  · intro p h
    exact marks p (backward g h)
  · obtain ⟨quorum,one,seen⟩ := happy
    refine ⟨?_,?_,?_⟩
    · obtain ⟨Q,qQ,liveQ⟩ := quorum
      exact ⟨Q,qQ,fun p hp => (sat g M (symbols 0).toBase.live (finalWorld M p)).mpr (liveQ p hp)⟩
    · obtain ⟨v,hv,one⟩ := one
      exact ⟨v,(occurs g M ((symbols 0).toBase.propose v)).mpr hv,
        fun u hu => one u ((occurs g M ((symbols 0).toBase.propose u)).mp hu)⟩
    · obtain ⟨e,he,hl,hs⟩ := seen
      exact ⟨world g e,mem_map g he,(sat g M (symbols 0).toBase.live e).mpr hl,
        (observedAt g M e ((symbols 0).toBase.propose x.value)).mpr hs⟩
  · obtain ⟨s,hs,label,one⟩ := unique
    refine ⟨world g s,mem_map g hs,label,?_⟩
    intro w hw v labelW
    obtain ⟨u,hu,rfl⟩ := (mem_iff g M.history.val w).mp hw
    exact congrArg (world g) (one u hu v labelW)
  · exact (sat g M ((symbols 0).toBase.deliver x.learner x.value) d).mpr delivered
  · change PreHistory.height (forward g d.time) ≤ cap
    rwa [HistoryListAutomorphism.height]

include g in
theorem realizable_transport (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (cap : Nat) (realized : TopologyDepth.Synthesis.Realizable (Environment B T κ 0)
      (TopologyDepth.Synthesis.Within (T := T) cap)) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : TopologyDepth.Synthesis.Target T,
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
          TopologyDepth.Synthesis.Within cap x M := by
  obtain ⟨Proto,ok,hide,env,net,targets⟩ := realized
  refine ⟨protocol g Proto,correct g Proto ok,hiding_completion g Proto hide,
    environment_eq g Proto T κ B exposure stable env,network g Proto net,?_⟩
  intro x
  obtain ⟨M,exec,valid,fair,goal⟩ := targets x
  refine ⟨model g M,?_,?_,?_,within g x M goal⟩
  · change inverseModel g (model g M) ∈ Proto.executions
    rwa [inverse_model]
  · change Proto.env (inverseModel g (model g M))
    rwa [inverse_model]
  · change Proto.fair (inverseModel g (model g M))
    rwa [inverse_model]

end Exposure

/-- info: 'ModalDistribution.LowerBound.HistoryAutomorphismTransport.realizable_transport' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable_transport

end ModalDistribution.LowerBound.HistoryAutomorphismTransport
