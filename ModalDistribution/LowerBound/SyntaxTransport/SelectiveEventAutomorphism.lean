import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedLabels
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # Event permutations fixing only protected delivery labels

Null labels and all proper proposals are fixed. Proper slow deliveries are
fixed only for the selected learner set. The bijection still transports all
formulas, predicates, hereditary histories, and literal predecessor lists.
-/

namespace ModalDistribution.LowerBound.SelectiveEventAutomorphism

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P V : Type}

def Critical (learners : Set V) : MaybeEvent (signature V).EventType → Prop
  | .none => True
  | .some ⟨.propose,[_]⟩ => True
  | .some ⟨.deliverSlow,[a,_]⟩ => a ∈ learners
  | _ => False

structure Iso (V : Type) (learners : Set V) where
  equiv : MaybeEvent (signature V).EventType ≃ MaybeEvent (signature V).EventType
  critical : ∀ e, Critical learners e → equiv.toFun e = e

structure BaseIso (V : Type) where
  equiv : MaybeEvent (signature V).EventType ≃ MaybeEvent (signature V).EventType
  null_eq : equiv.toFun † = †

def Iso.toBaseIso {learners : Set V} (f : Iso V learners) : BaseIso V :=
  ⟨f.equiv,f.critical † trivial⟩

instance {learners : Set V} : CoeOut (Iso V learners) (BaseIso V) := ⟨Iso.toBaseIso⟩

variable {learners : Set V} (f : BaseIso V)

theorem label_injective : Function.Injective f.equiv.toFun := by
  intro a b h
  exact (f.equiv.left_inv a).symm.trans ((congrArg f.equiv.invFun h).trans (f.equiv.left_inv b))

theorem inverse_label_injective : Function.Injective f.equiv.invFun := by
  intro a b h
  exact (f.equiv.right_inv a).symm.trans ((congrArg f.equiv.toFun h).trans (f.equiv.right_inv b))

theorem inverse_critical (f : Iso V learners) (e : MaybeEvent (signature V).EventType)
    (hc : Critical learners e) : f.equiv.invFun e = e := by
  have h := f.equiv.left_inv e
  rwa [f.critical e hc] at h

@[simp] theorem label_null : f.equiv.toFun † = † := f.null_eq
@[simp] theorem inverse_null : f.equiv.invFun † = † := by
  have equal := f.equiv.left_inv †
  rwa [f.null_eq] at equal

def inv : BaseIso V where
  equiv := ⟨f.equiv.invFun,f.equiv.toFun,f.equiv.right_inv,f.equiv.left_inv⟩
  null_eq := inverse_null f

abbrev forward : PreHistory P (signature V).EventType → PreHistory P (signature V).EventType :=
  HistoryRelabel.history f.equiv.toFun
abbrev backward : PreHistory P (signature V).EventType → PreHistory P (signature V).EventType :=
  HistoryRelabel.history f.equiv.invFun
abbrev world : World P (signature V).EventType → World P (signature V).EventType :=
  HistoryRelabel.world f.equiv.toFun
abbrev unworld : World P (signature V).EventType → World P (signature V).EventType :=
  HistoryRelabel.world f.equiv.invFun
abbrev map : History P (signature V).EventType → History P (signature V).EventType :=
  HistoryRelabel.map f.equiv.toFun
abbrev unmap : History P (signature V).EventType → History P (signature V).EventType :=
  HistoryRelabel.map f.equiv.invFun

theorem forward_backward (h : PreHistory P (signature V).EventType) : forward f (backward f h) = h := by
  rw [forward,backward,HistoryRelabel.history_comp]
  have eq : f.equiv.toFun ∘ f.equiv.invFun = id := funext f.equiv.right_inv
  rw [eq,HistoryRelabel.history_id]

theorem backward_forward (h : PreHistory P (signature V).EventType) : backward f (forward f h) = h := by
  rw [forward,backward,HistoryRelabel.history_comp]
  have eq : f.equiv.invFun ∘ f.equiv.toFun = id := funext f.equiv.left_inv
  rw [eq,HistoryRelabel.history_id]

theorem world_unworld (w : World P (signature V).EventType) : world f (unworld f w) = w := by
  rcases w with ⟨p,e,h⟩
  change (p,f.equiv.toFun (f.equiv.invFun e),forward f (backward f h)) = (p,e,h)
  rw [f.equiv.right_inv,forward_backward]

theorem unworld_world (w : World P (signature V).EventType) : unworld f (world f w) = w := by
  rcases w with ⟨p,e,h⟩
  change (p,f.equiv.invFun (f.equiv.toFun e),backward f (forward f h)) = (p,e,h)
  rw [f.equiv.left_inv,backward_forward]

theorem mem_iff (h : PreHistory P (signature V).EventType) (u : World P (signature V).EventType) :
    u ∈ forward f h ↔ ∃ t ∈ h, u = world f t := HistoryRelabel.mem_iff _ _ _
theorem mem_map {h : PreHistory P (signature V).EventType} {w : World P (signature V).EventType}
    (hw : w ∈ h) : world f w ∈ forward f h := HistoryRelabel.mem_map _ hw
theorem mem_world_iff (h : PreHistory P (signature V).EventType) (w : World P (signature V).EventType) :
    world f w ∈ forward f h ↔ w ∈ h := HistoryRelabel.mem_world_iff _ (label_injective f) _ _
theorem accessible_iff (u w : World P (signature V).EventType) :
    world f u ≪ world f w ↔ u ≪ w := HistoryRelabel.accessible_iff _ (label_injective f) _ _
theorem sequential_iff (h : PreHistory P (signature V).EventType) (p : P) :
    isSequential p (forward f h) ↔ isSequential p h := HistoryRelabel.sequential_iff _ (label_injective f) _ _
theorem world_injective : Function.Injective (world (P := P) f) := HistoryRelabel.world_injective _ (label_injective f)
theorem possible_image (h : PreHistory P (signature V).EventType) {k : PreHistory P (signature V).EventType}
    (hk : k ⪯ forward f h) : ∃ l, l ⪯ h ∧ k = forward f l := HistoryRelabel.possible_image _ _ hk

def raw (E : (signature V).EventType) : (signature V).EventType :=
  match f.equiv.toFun (.some E) with
  | .some A => A
  | .none => E

theorem some_raw (E : (signature V).EventType) :
    f.equiv.toFun (.some E) = .some (raw f E) := by
  unfold raw
  cases he : f.equiv.toFun (.some E) with
  | some A => rfl
  | none =>
    have bad : f.equiv.toFun (.some E) = f.equiv.toFun † := he.trans (label_null f).symm
    have bad := label_injective f bad
    cases bad

theorem raw_inverse (E : (signature V).EventType) : raw f (raw (inv f) E) = E := by
  have h : MaybeEvent.some (raw f (raw (inv f) E)) = .some E := by
    rw [← some_raw f,← some_raw (inv f)]
    exact f.equiv.right_inv (.some E)
  exact MaybeEvent.some.inj h

theorem atom_iff (e : MaybeEvent (signature V).EventType) (E : (signature V).EventType) :
    f.equiv.toFun e = .some (raw f E) ↔ e = .some E := by
  rw [← some_raw f E]
  exact ⟨fun h => label_injective f h,congrArg f.equiv.toFun⟩

def frm : Formula (signature V) → Formula (signature V)
  | .bot => .bot
  | .imp φ ψ => .imp (frm φ) (frm ψ)
  | .eq v u => .eq v u
  | .forall body => .forall (fun v => frm (body v))
  | .event e => .ofEvent (raw f ⟨e.sym,e.args⟩)
  | .predicate e => .predicate e
  | .past φ => .past (frm φ)
  | .atEnd φ => .atEnd (frm φ)
  | .diamond ls φ => .diamond ls (frm φ)
  | .seq => .seq

@[simp] theorem frm_live (r : Nat) : frm f (symbols r).toBase.live = (symbols r).toBase.live := rfl

@[simp] theorem frm_predicate (A : (signature V).AtomicPredType) :
    frm f (Formula.ofPredicate A) = Formula.ofPredicate A := rfl

theorem world_label {w : World P (signature V).EventType} {A : (signature V).EventType}
    (label : w.event = .some A) : (world f w).event = .some (raw f A) := by
  change f.equiv.toFun w.event = _
  rw [label,some_raw]

theorem unworld_label {w : World P (signature V).EventType} {A : (signature V).EventType}
    (label : w.event = .some A) : (unworld f w).event = .some (raw (inv f) A) :=
  world_label (inv f) label

theorem critical_event_iff (f : Iso V learners) (w : World P (signature V).EventType) (A : (signature V).EventType)
    (critical : Critical learners (.some A)) :
    (world f w).event = .some A ↔ w.event = .some A := by
  change f.equiv.toFun w.event = .some A ↔ _
  constructor
  · intro h
    exact label_injective f (h.trans (f.critical (.some A) critical).symm)
  · intro h
    rw [h]
    exact f.critical (.some A) critical

theorem inverse_critical_event_iff (f : Iso V learners) (w : World P (signature V).EventType)
    (A : (signature V).EventType)
    (critical : Critical learners (.some A)) :
    (unworld f w).event = .some A ↔ w.event = .some A := by
  change f.equiv.invFun w.event = .some A ↔ _
  constructor
  · intro label
    exact inverse_label_injective f (label.trans (inverse_critical f (.some A) critical).symm)
  · intro label
    rw [label,inverse_critical f (.some A) critical]

@[simp] theorem raw_critical (f : Iso V learners) (E : (signature V).EventType)
    (critical : Critical learners (.some E)) : raw f E = E := by
  apply MaybeEvent.some.inj
  rw [← some_raw]
  exact f.critical (.some E) critical

@[simp] theorem frm_propose (f : Iso V learners) (r : Nat) (v : V) :
    frm f ((symbols r).toBase.propose v) = (symbols r).toBase.propose v := by
  change Formula.ofEvent (raw f ⟨.propose,[v]⟩) = _
  rw [raw_critical f ⟨.propose,[v]⟩ trivial]
  rfl

@[simp] theorem frm_deliver (f : Iso V learners) (r : Nat) (a v : V) (kept : a ∈ learners) :
    frm f ((symbols r).toBase.deliver a v) = (symbols r).toBase.deliver a v := by
  change Formula.ofEvent (raw f ⟨.deliverSlow,[a,v]⟩) = _
  rw [raw_critical f ⟨.deliverSlow,[a,v]⟩ kept]
  rfl

variable [Nonempty P]

def model (M : Model (signature V) P) : Model (signature V) P where
  history := map f M.history
  learner := M.learner
  predInterp := fun p h => M.predInterp p (backward f h)

def inverseModel (M : Model (signature V) P) : Model (signature V) P := model (inv f) M

@[simp] theorem inverse_history (M : Model (signature V) P) :
    (inverseModel f M).history.val = backward f M.history.val := rfl

theorem model_inverse (M : Model (signature V) P) : model f (inverseModel f M) = M := by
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

theorem inverse_model (M : Model (signature V) P) : inverseModel f (model f M) = M := by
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

theorem sat_rename (M : Model (signature V) P) (φ : Formula (signature V))
    (w : World P (signature V).EventType) :
    (⟪world f w⟫ ⊨[model f M] frm f φ) ↔ (⟪w⟫ ⊨[M] φ) := by
  induction φ generalizing w with
  | bot | eq => exact Iff.rfl
  | imp φ ψ hφ hψ => exact imp_congr_ctx (hφ w) (fun _ => hψ w)
  | «forall» body ih => exact forall_congr' (fun v => ih v w)
  | event e =>
    let E : (signature V).EventType := ⟨e.sym,e.args⟩
    change (f.equiv.toFun w.event = .some (raw f E) ∧
      (w.place,.some (raw f E),forward f w.time) ∈ forward f M.history.val) ↔ _
    rw [← some_raw f E]
    exact and_congr ⟨fun h => label_injective f h,congrArg f.equiv.toFun⟩
      (mem_world_iff f M.history.val (w.place,.some E,w.time))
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
  | atEnd φ ih =>
    have h := ih (finalWorld M w.place)
    simp only [frm,Sat,model,world,HistoryRelabel.world,World.place,World.event,
      World.time,finalWorld,label_null] at h ⊢
    exact h
  | diamond ls φ ih =>
    have aux (ls : List V) (acc : Set P) :
        Sat.check (model f M) (fun p => Sat (model f M) p † (forward f w.time) (frm f φ)) ls acc ↔
        Sat.check M (fun p => Sat M p † w.time φ) ls acc := by
      induction ls generalizing acc with
      | nil =>
        apply exists_congr
        intro p
        apply and_congr Iff.rfl
        have h := ih (p,†,w.time)
        simpa only [world,HistoryRelabel.world,World.place,World.event,World.time,label_null] using h
      | cons l ls ind => exact forall_congr' (fun Q => imp_congr_ctx Iff.rfl (fun _ => ind (acc ∩ Q)))
    exact aux ls Set.univ
  | seq => exact sequential_iff f w.time w.place

theorem sat (M : Model (signature V) P) (φ : Formula (signature V))
    (w : World P (signature V).EventType) (fixed : frm f φ = φ := by simp) :
    (⟪world f w⟫ ⊨[model f M] φ) ↔ (⟪w⟫ ⊨[M] φ) := by
  have h := sat_rename f M φ w
  rwa [fixed] at h

theorem inverse_sat (M : Model (signature V) P) (φ : Formula (signature V))
    (w : World P (signature V).EventType) (fixed : frm f φ = φ := by simp) :
    (⟪unworld f w⟫ ⊨[inverseModel f M] φ) ↔ (⟪w⟫ ⊨[M] φ) := by
  have h := sat f (inverseModel f M) φ (unworld f w) fixed
  rw [model_inverse,world_unworld] at h
  exact h.symm

theorem observedAt_rename (M : Model (signature V) P) (w : World P (signature V).EventType)
    (φ : Formula (signature V)) :
    ObservedAt (model f M) (world f w) (frm f φ) ↔ ObservedAt M w φ := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨u,hu,rfl⟩ := (mem_iff f w.time t).mp ht
    exact ⟨u,hu,(sat_rename f M φ u).mp hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨world f u,mem_map f hu,(sat_rename f M φ u).mpr hs⟩

end ModalDistribution.LowerBound.SelectiveEventAutomorphism
