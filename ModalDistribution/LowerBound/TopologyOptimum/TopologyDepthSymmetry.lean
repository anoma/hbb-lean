import ModalDistribution.LowerBound.TopologyOptimum.ZeroBudgetStar
import ModalDistribution.LowerBound.SyntaxTransport.HistoryRelabel
import ModalDistribution.Core.Equiv

/-! # Value-permutation invariance of compulsory-signer broadcast

The value position of an external proposal or delivery is renamed. The learner
position is held fixed, even though learners and application values have the
same Lean type. Auxiliary event symbols and predicate arguments are fixed.
-/
namespace ModalDistribution.LowerBound.TopologyDepth.Permutation

open ModalDistribution.Logic ModalDistribution.Logic.Formula ModalDistribution.Examples
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open scoped Formula PreHistory

variable {P V : Type}

def raw (f : V → V) : Event V → Event V
  | ⟨.propose,xs⟩ => ⟨.propose,xs.map f⟩
  | ⟨.deliverSlow,l::xs⟩ => ⟨.deliverSlow,l::xs.map f⟩
  | E => E

def lab (f : V → V) : MaybeEvent (Event V) → MaybeEvent (Event V)
  | .none => .none
  | .some E => .some (raw f E)

theorem roundtrip (f g : V → V) (inv : ∀ v, g (f v) = v) (E : Event V) :
    raw g (raw f E) = E := by
  rcases E with ⟨s,xs⟩
  have hg : g ∘ f = id := funext inv
  have back (ys : List V) : (ys.map f).map g = ys := by rw [List.map_map, hg, List.map_id]
  cases s <;> cases xs <;> simp only [raw]
  · exact congrArg (Signature.Event.mk _) (back [])
  · exact congrArg (Signature.Event.mk _) (back (_ :: _))
  · exact congrArg (fun a => Signature.Event.mk _ (_ :: a)) (back _)

theorem inj (ρ : V ≃ V) : Function.Injective (lab ρ.toFun) := by
  have h (e : MaybeEvent (Event V)) : lab ρ.invFun (lab ρ.toFun e) = e := by
    cases e with
    | none => rfl
    | some e => exact congrArg MaybeEvent.some (roundtrip _ _ ρ.left_inv e)
  intro e z eq
  exact (h e).symm.trans ((congrArg (lab ρ.invFun) eq).trans (h z))

abbrev hist (ρ : V ≃ V) := HistoryRelabel.history (P := P) (lab ρ.toFun)
abbrev wrld (ρ : V ≃ V) := HistoryRelabel.world (P := P) (lab ρ.toFun)

theorem atom_iff (ρ : V ≃ V) (e : MaybeEvent (Event V)) (E : Event V) :
    lab ρ.toFun e = .some (raw ρ.toFun E) ↔ e = .some E :=
  ⟨fun h => inj ρ (show lab ρ.toFun e = lab ρ.toFun (.some E) from h),fun h => h ▸ rfl⟩

theorem proposed_iff (ρ : V ≃ V) (h : PreHistory P (Event V)) (v : V) :
    PaddedEcho.Proposed (hist ρ h) (ρ.toFun v) ↔ PaddedEcho.Proposed h v := by
  constructor
  · rintro ⟨w,hw,hE⟩
    obtain ⟨t,ht,rfl⟩ := (HistoryRelabel.mem_iff _ h _).mp hw
    exact ⟨t,ht,(atom_iff ρ t.event ⟨.propose,[v]⟩).mp hE⟩
  · rintro ⟨w,hw,hE⟩
    exact ⟨wrld ρ w,HistoryRelabel.mem_map _ hw,(atom_iff ρ w.event ⟨.propose,[v]⟩).mpr hE⟩

theorem token_iff (ρ : V ≃ V) (hub : P) (w : World P (Event V)) (v : V) :
    Token hub (wrld ρ w) (ρ.toFun v) ↔ Token hub w v := by
  apply and_congr Iff.rfl
  apply or_congr
  · apply and_congr (atom_iff ρ w.event ⟨.propose,[v]⟩)
    constructor
    · intro h t ht
      exact h (wrld ρ t) (HistoryRelabel.mem_map _ ht)
    · intro h t ht
      obtain ⟨u,hu,rfl⟩ := (HistoryRelabel.mem_iff _ w.time _).mp ht
      exact h u hu
  · exact exists_congr (fun l => atom_iff ρ w.event ⟨.deliverSlow,[l,v]⟩)

theorem seen_iff (ρ : V ≃ V) (hub : P) (h : PreHistory P (Event V)) (v : V) :
    Seen hub (hist ρ h) (ρ.toFun v) ↔ Seen hub h v := by
  constructor
  · rintro ⟨w,hw,hT⟩
    obtain ⟨t,ht,rfl⟩ := (HistoryRelabel.mem_iff _ h _).mp hw
    exact ⟨t,ht,(token_iff ρ hub t v).mp hT⟩
  · rintro ⟨t,ht,hT⟩
    exact ⟨wrld ρ t,HistoryRelabel.mem_map _ ht,(token_iff ρ hub t v).mpr hT⟩

theorem can_iff (ρ : V ≃ V) (hub p : P) (h : PreHistory P (Event V)) (v : V) :
    Can hub p (hist ρ h) (ρ.toFun v) ↔ Can hub p h v := by
  apply or_congr _ (and_congr Iff.rfl (seen_iff ρ hub h v))
  apply and_congr Iff.rfl (and_congr (proposed_iff ρ h v) _)
  constructor
  · intro hc u hu
    exact ρ.left_inv.injective (hc _ ((seen_iff ρ hub h u).mpr hu))
  · intro hc u hu
    have e := ρ.right_inv u
    have h' := (seen_iff ρ hub h (ρ.invFun u)).mp (by simpa only [ρ.right_inv u] using hu)
    exact e.symm.trans (congrArg ρ.toFun (hc _ h'))

theorem rules_iff (ρ : V ≃ V) (hub : P) (H : History P (Event V)) :
    Rules hub (HistoryRelabel.map (lab ρ.toFun) H) ↔ Rules hub H := by
  constructor
  · intro hr w hw E hE
    have h := hr (wrld ρ w) (HistoryRelabel.mem_map _ hw) _ ((atom_iff ρ w.event E).mpr hE)
    rcases h with ⟨u,hu⟩ | ⟨l,u,hu,hc⟩
    · apply Or.inl
      exact ⟨ρ.invFun u,(atom_iff ρ w.event ⟨.propose,[ρ.invFun u]⟩).mp (by rw [← ρ.right_inv u] at hu; exact hu)⟩
    · apply Or.inr
      exact ⟨l,ρ.invFun u,
        (atom_iff ρ w.event ⟨.deliverSlow,[l,ρ.invFun u]⟩).mp (by rw [← ρ.right_inv u] at hu; exact hu),
        (can_iff ρ hub w.place w.time _).mp (by simp only [ρ.right_inv u] at hc ⊢; exact hc)⟩
  · intro hr w hw E hE
    obtain ⟨t,ht,rfl⟩ := (HistoryRelabel.mem_iff _ H.val _).mp hw
    cases he : t.event with
    | none => change lab ρ.toFun t.event = .some E at hE; rw [he] at hE; cases hE
    | some z =>
      rcases hr t ht z he with ⟨u,hu⟩ | ⟨l,u,hu,hc⟩
      · exact Or.inl ⟨_,(atom_iff ρ t.event ⟨.propose,[u]⟩).mpr hu⟩
      · exact Or.inr ⟨l,_,(atom_iff ρ t.event ⟨.deliverSlow,[l,u]⟩).mpr hu,(can_iff ρ _ _ _ _).mpr hc⟩

def inv (ρ : V ≃ V) : V ≃ V := ⟨ρ.invFun,ρ.toFun,ρ.right_inv,ρ.left_inv⟩

theorem restore (ρ : V ≃ V) (h : PreHistory P (Event V)) : hist (inv ρ) (hist ρ h) = h := by
  change HistoryRelabel.history _ (HistoryRelabel.history _ _) = _
  rw [HistoryRelabel.history_comp]
  have e : lab (inv ρ).toFun ∘ lab ρ.toFun = id := by
    funext e
    cases e with
    | none => rfl
    | some e => exact congrArg MaybeEvent.some (roundtrip _ _ ρ.left_inv e)
  rw [e,HistoryRelabel.history_id]

variable [Nonempty P]

def model (ρ : V ≃ V) (M : Model (signature V) P) : Model (signature V) P where
  history := HistoryRelabel.map (lab ρ.toFun) M.history
  learner := M.learner
  predInterp := fun p h => M.predInterp p (hist (inv ρ) h)

def frm (ρ : V ≃ V) : Formula (signature V) → Formula (signature V)
  | .bot => .bot
  | .imp φ ψ => .imp (frm ρ φ) (frm ρ ψ)
  | .eq v u => .eq v u
  | .forall body => .forall (fun v => frm ρ (body v))
  | .event e => .ofEvent (raw ρ.toFun ⟨e.sym,e.args⟩)
  | .predicate e => .predicate e
  | .past φ => .past (frm ρ φ)
  | .atEnd φ => .atEnd (frm ρ φ)
  | .diamond ls φ => .diamond ls (frm ρ φ)
  | .seq => .seq

theorem sat (ρ : V ≃ V) (M : Model (signature V) P) (φ : Formula (signature V))
    (w : World P (Event V)) :
    (⟪wrld ρ w⟫ ⊨[model ρ M] frm ρ φ) ↔ (⟪w⟫ ⊨[M] φ) := by
  induction φ generalizing w with
  | bot | eq => exact Iff.rfl
  | imp φ ψ hφ hψ => exact imp_congr_ctx (hφ w) (fun _ => hψ w)
  | «forall» f ih => exact forall_congr' (fun v => ih v w)
  | event e =>
    let E : Event V := ⟨e.sym,e.args⟩
    change (lab ρ.toFun w.event = .some (raw ρ.toFun E) ∧
      wrld ρ (w.place,.some E,w.time) ∈ hist ρ M.history.val) ↔ _
    exact and_congr (atom_iff ρ w.event E) (HistoryRelabel.mem_world_iff _ (inj ρ) _ _)
  | predicate e =>
    change (⟨e.sym,e.args⟩ ∈ M.predInterp w.place (hist (inv ρ) (hist ρ w.time))) ↔ _
    rw [restore]
    rfl
  | past φ ih =>
    constructor
    · rintro ⟨t,ht,hp,h⟩
      obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff _ w.time _).mp ht
      exact ⟨s,hs,hp,(ih s).mp h⟩
    · rintro ⟨s,hs,hp,h⟩
      exact ⟨wrld ρ s,HistoryRelabel.mem_map _ hs,hp,(ih s).mpr h⟩
  | atEnd φ ih => exact ih (finalWorld M w.place)
  | diamond ls φ ih =>
    have aux (ls : List V) (acc : Set P) :
        Sat.check (model ρ M) (fun p => Sat (model ρ M) p † (hist ρ w.time) (frm ρ φ)) ls acc ↔
        Sat.check M (fun p => Sat M p † w.time φ) ls acc := by
      induction ls generalizing acc with
      | nil =>
        exact exists_congr (fun p => and_congr Iff.rfl (ih (p,†,w.time)))
      | cons l ls ind =>
        exact forall_congr' (fun Q => imp_congr_ctx Iff.rfl (fun _ => ind (acc ∩ Q)))
    exact aux ls Set.univ
  | seq => exact HistoryRelabel.sequential_iff _ (inj ρ) w.time w.place

theorem valid (ρ : V ≃ V) (M : Model (signature V) P) (φ : Formula (signature V))
    (h : □W⊨[M] φ) : □W⊨[model ρ M] frm ρ φ := by
  intro w hw
  obtain ⟨k,hk,he⟩ := HistoryRelabel.possible_image (lab ρ.toFun) M.history.val hw
  let s : World P (Event V) := (w.place,lab ρ.invFun w.event,k)
  have eq : wrld ρ s = w := by
    rcases w with ⟨p,e,t⟩
    change (p,lab ρ.toFun (lab ρ.invFun e),hist ρ k) = (p,e,t)
    change t = hist ρ k at he
    rw [← he]
    cases e with
    | none => rfl
    | some e => exact congrArg (fun y => (p,MaybeEvent.some y,t)) (roundtrip _ _ ρ.right_inv e)
  exact eq ▸ (sat ρ M φ s).mpr (h hk)

theorem thyLive (ρ : V ≃ V) (M : Model (signature V) P) (h : M ⊨ᵀ ThyLive (σ V).liveSymb) :
    Theory.Valid (model ρ M) (ThyLive (σ V).liveSymb) := by
  have body {ψ : Formula (signature V)} (hb : KnowledgeBody ψ) :
      ∃ φ, KnowledgeBody φ ∧ frm ρ φ = ψ := by
    cases hb with
    | event E =>
      refine ⟨_,.event (raw ρ.invFun E),?_⟩
      exact congrArg Formula.ofEvent (roundtrip _ _ ρ.right_inv E)
    | known E =>
      refine ⟨_,.known (raw ρ.invFun E),?_⟩
      exact congrArg (fun e => ♢ᶠ↓[[]] (Formula.ofEvent e)) (roundtrip _ _ ρ.right_inv E)
    | quorum l E =>
      refine ⟨_,.quorum l (raw ρ.invFun E),?_⟩
      exact congrArg (fun e => □ᶠ↓[[l]] (Formula.ofEvent e)) (roundtrip _ _ ρ.right_inv E)
  intro φ hφ
  rcases hφ with rfl | rfl | ⟨ls,ψ,hψ,rfl⟩ | ⟨ls,ψ,hψ,rfl⟩
  · exact valid ρ M _ (thyLive_liveAlways h)
  · exact valid ρ M _ (thyLive_liveSeq h)
  · obtain ⟨φ,hb,rfl⟩ := body hψ
    exact valid ρ M _ (thyLive_knowledgeDiamond h ls φ hb)
  · obtain ⟨φ,hb,rfl⟩ := body hψ
    exact valid ρ M _ (thyLive_knowledgeBox h ls φ hb)

theorem fair (ρ : V ≃ V) {M : Model (signature V) P} {hub : P} (hf : Fair hub M) :
    Fair hub (model ρ M) := by
  have occ {p : P} {l v : V} (h : OccursAt M p ((σ V).deliver l v)) :
      OccursAt (model ρ M) p ((σ V).deliver l (ρ.toFun v)) := by
    obtain ⟨s,hs,hp,hE⟩ := h
    exact ⟨wrld ρ s,HistoryRelabel.mem_map _ hs,hp,(sat ρ M _ s).mpr hE⟩
  refine ⟨thyLive ρ M hf.1,?_,?_⟩
  · intro t ht hl hp u hprop l
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff _ M.history.val _).mp ht
    obtain ⟨v,hv⟩ := hf.2.1 s hs ((sat ρ M _ s).mp hl) hp (ρ.invFun u)
      ((proposed_iff ρ s.time _).mp (by simp only [ρ.right_inv u] at hprop ⊢; exact hprop)) l
    exact ⟨_,occ hv⟩
  · intro t ht hl u hseen l
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff _ M.history.val _).mp ht
    have h := hf.2.2 s hs ((sat ρ M _ s).mp hl) (ρ.invFun u)
      ((seen_iff ρ hub s.time _).mp (by simp only [ρ.right_inv u] at hseen ⊢; exact hseen)) l
    have hs := occ h
    simp only [ρ.right_inv u] at hs
    exact hs

/-- One protocol with both application values treated identically at the
level of executions, environments and full fairness. Learner identities are fixed. -/
theorem star (ρ : Star.Value ≃ Star.Value) (M : Model (signature Star.Value) Star.Participant) :
    (M ∈ (Star.broadcast κTop).executions → model ρ M ∈ (Star.broadcast κTop).executions) ∧
    ((Star.broadcast κTop).env M → (Star.broadcast κTop).env (model ρ M)) ∧
    ((Star.broadcast κTop).fair M → (Star.broadcast κTop).fair (model ρ M)) := by
  refine ⟨(rules_iff ρ 0 M.history).mpr,?_,fair ρ⟩
  intro he
  refine ⟨he.1,?_,HistoryRelabel.sequential_forward _ he.2.2⟩
  funext p h a b
  apply propext
  exact ⟨fun _ => trivial,fun _ => correlated_of_top he.2.1 (p,†,hist (inv ρ) h) a b⟩

end ModalDistribution.LowerBound.TopologyDepth.Permutation
