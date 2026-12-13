import ModalDistribution.LowerBound.EarlyDelivery.CausalActions
import ModalDistribution.LowerBound.EarlyDelivery.EarlyDeliveryProtocol

/-! # Finite fair-completion saturation for arbitrary globally causal correlation -/
namespace ModalDistribution.LowerBound.Causal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]

namespace Construction
open Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)

structure Good (C : Context V P) (B : Nat) (M₀ : Model (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) : Prop where
  allowed : ∀ w ∈ H.val, C.Allowed B w
  envOK : EnvOK (symbols B).toBase (C.run B Live H)
  admissible : C.Admissible B H
  thyLive : Theory.Valid (M := C.run B Live H) (ThyLive (symbols B).liveSymb)
  observed : Early.AllAtomsObserved H Live
  subset : M₀.history.val ⊆ H.val
  sequential : ∀ p, isSequential (Event := (signature V).EventType) p H.val ↔
    isSequential (Event := (signature V).EventType) p M₀.history.val
  newOnly : ∀ w ∈ H.val, w ∉ M₀.history.val →
    w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩

theorem envOK_layer (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ) (Live : Set P)
    (H : History P (signature V).EventType) (ps : List P)
    (he : EnvOK (symbols B).toBase (C.run B Live H)) :
    EnvOK (symbols B).toBase (C.run B Live (ObservationClosure.layer H ps)) := by
  cases ps with
  | nil =>
    have hh : ObservationClosure.layer H [] = H := by
      apply History.ext; cases H with | mk h hh => cases h; rfl
    rw [hh]
    exact @he
  | cons p ps =>
    let N := C.run B Live (ObservationClosure.layer H (p :: ps))
    have hκN : corrOf (symbols B).toBase N = C.κ :=
      EnvironmentOperations.model_correlation _ _ _ _ _
    have hm : ThyHBB4.CausalMonotonicity N (symbols B).toBase := hCM N hκN
    apply EnvironmentOperations.envOK_flat (σ := symbols B)
      (M := C.run B Live H) (N := N) rfl
      (hκN.trans (EnvironmentOperations.model_correlation _ _ _ _ _).symm)
    · refine ⟨ObservationClosure.subset_layer H (p :: ps), ?_,
        fun _ => ObservationClosure.sequential_layer_iff⟩
      intro t ht hn
      obtain ⟨q,_,rfl⟩ := (ObservationClosure.mem_layer.mp ht).resolve_right hn
      rfl
    · exact ⟨ObservationClosure.tick H p,
        ObservationClosure.tick_mem (List.mem_cons_self ..),rfl⟩
    · exact hm
    · exact he

theorem close_good (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (M₀ : Model (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) (ps : List P)
    (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hb : ∀ w ∈ H.val, C.Allowed B w)
    (he : EnvOK (symbols B).toBase (C.run B Live H)) (hA : C.Admissible B H)
    (hsub : M₀.history.val ⊆ H.val)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p H.val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hnew : ∀ w ∈ H.val, w ∉ M₀.history.val →
      w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p H.val) :
    Good C B M₀ Live (ObservationClosure.twice H ps) where
  allowed := by
    intro w hw E hE
    exact hb w (ObservationClosure.twice_atom_original hw hE) E hE
  envOK := envOK_layer C B hCM Live _ ps (envOK_layer C B hCM Live H ps he)
  admissible := .layer ps (.layer ps hA)
  thyLive := ObservationClosure.thyLive rfl
    (fun w => (EnvironmentOperations.model_live _ _ _ _ _ w.place w.time).trans (hps w.place).symm)
    (fun p hp => hlive p ((hps p).mp hp))
  observed := Early.allAtomsObserved_twice H Live ps hps
  subset := fun t ht => ObservationClosure.subset_twice H ps t (hsub t ht)
  sequential := fun p => ObservationClosure.sequential_twice_iff.trans (hseq p)
  newOnly := by
    intro w hw hn
    by_cases hold : w ∈ H.val
    · exact hnew w hold hn
    · obtain ⟨hp,he⟩ := ObservationClosure.twice_new hw hold
      exact ⟨(hps w.place).mp hp,fun v he' => by rw [he] at he'; cases he'⟩

def actions (vs : List V) (B : Nat) : List (Action V B) :=
  vs.map Action.echo ++ vs.flatMap (fun a => vs.flatMap (fun v =>
    (List.finRange (B + 1)).map (Action.vote a v)))

theorem actions_complete (vs : List V) (hvs : ∀ v, v ∈ vs) (B : Nat) (a : Action V B) :
    a ∈ actions vs B := by
  cases a with
  | echo v => exact List.mem_append_left _ (List.mem_map.mpr ⟨v,hvs v,rfl⟩)
  | vote a v n =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,hvs a,
      List.mem_flatMap.mpr ⟨v,hvs v,List.mem_map.mpr ⟨n,List.mem_ofFn.mpr ⟨n,rfl⟩,rfl⟩⟩⟩)

omit [Nonempty P] in
theorem present_mono {B : Nat} {H K : History P (signature V).EventType}
    (hsub : H.val ⊆ K.val) {p : P} {a : Action V B} : Present H p a → Present K p a := by
  rintro ⟨w,hw,hp,he⟩
  exact ⟨w,hsub w hw,hp,he⟩

/-- Every valid prefix and chosen sequential live set has a finite saturated extension. -/
theorem saturated_extension (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M₀ : Model (signature V) P) (hb : C.Executions B M₀) (he : C.Environment B M₀)
    (Live : Set P)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val) :
    ∃ H, Good C B M₀ Live H ∧ ∀ p a, C.Enabled B Live H p a → Present H p a := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hp => hp.2,fun hp => ⟨hparticipants p,hp⟩⟩
  have hκrun (H : History P (signature V).EventType) :
      corrOf (symbols B).toBase (C.run B Live H) = C.κ :=
    EnvironmentOperations.model_correlation _ _ _ _ _
  have he₀ : EnvOK (symbols B).toBase (C.run B Live M₀.history) :=
    EnvironmentOperations.envOK_transfer he.1.symm
      ((hκrun M₀.history).trans he.2.1.symm) rfl he.2.2.1
  have hi : ∃ H, Good C B M₀ Live H :=
    ⟨ObservationClosure.twice M₀.history ps,
      close_good C B hCM M₀ Live M₀.history ps hps hb he₀ he.2.2.2
        (fun _ ht => ht) (fun _ => Iff.rfl)
        (fun _ hw hn => (hn hw).elim) hlive⟩
  let pairs := participants.flatMap (fun p => (actions values B).map (fun a => (p,a)))
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated pairs (Good C B M₀ Live)
    (fun H x => Present H x.1 x.2) (fun H x => C.Enabled B Live H x.1 x.2) hi (by
      intro H hg x _ hx _
      let p := x.1
      let a := x.2
      let J := append H p (.some a.atom)
      have hsub : H.val ⊆ J.val := append_subset H p _
      have hbJ : ∀ w ∈ J.val, C.Allowed B w := by
        intro w hw
        rcases mem_append.mp hw with rfl | hw
        · exact enabled_allowed C B Live H hg.allowed p a hx
        · exact hg.allowed w hw
      have hκJ := hκrun J
      have hmono : ThyHBB4.CausalMonotonicity (C.run B Live J) (symbols B).toBase :=
        hCM (C.run B Live J) hκJ
      have heJ : EnvOK (symbols B).toBase (C.run B Live J) :=
        EnvironmentOperations.envOK_flat (σ := symbols B)
          (M := C.run B Live H) (N := C.run B Live J) rfl
          (hκJ.trans (hκrun H).symm)
          ⟨hsub,by
            intro t ht hn
            exact congrArg World.time ((mem_append.mp ht).resolve_right hn),
            fun _ => append_sequential_iff⟩
          ⟨(p,.some a.atom,H.val),append_mem H p _,rfl⟩ hmono hg.envOK
      have hseqJ : ∀ q, isSequential (Event := (signature V).EventType) q J.val ↔
          isSequential (Event := (signature V).EventType) q M₀.history.val :=
        fun q => append_sequential_iff.trans (hg.sequential q)
      have hnewJ : ∀ w ∈ J.val, w ∉ M₀.history.val →
          w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩ := by
        intro w hw hn
        rcases mem_append.mp hw with rfl | hw
        · refine ⟨hx.1,?_⟩
          intro v
          cases a <;> simp [World.event,Action.atom]
        · exact hg.newOnly w hw hn
      have hliveJ : ∀ q ∈ Live, isSequential (Event := (signature V).EventType) q J.val :=
        fun q hq => (hseqJ q).mpr (hlive q hq)
      let K := ObservationClosure.twice J ps
      have hgoodK : Good C B M₀ Live K := close_good C B hCM M₀ Live J ps hps
        hbJ heJ (.append p (.some a.atom) hg.admissible)
        (fun w hw => hsub w (hg.subset w hw)) hseqJ hnewJ hliveJ
      have hHK : H.val ⊆ K.val :=
        fun w hw => ObservationClosure.subset_twice J ps w (hsub w hw)
      refine ⟨K,hgoodK,fun y hy => present_mono hHK hy,?_⟩
      exact ⟨(p,.some a.atom,H.val),ObservationClosure.subset_twice J ps _
        (append_mem H p _),rfl,rfl⟩)
  refine ⟨H,hg,?_⟩
  intro p a ha
  apply hsat (p,a) _ ha
  exact List.mem_flatMap.mpr ⟨p,hparticipants p,
    List.mem_map.mpr ⟨a,actions_complete values hvalues B a,rfl⟩⟩

end Construction
end ModalDistribution.LowerBound.Causal
