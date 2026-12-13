import ModalDistribution.LowerBound.EarlyDelivery.CausalRules

/-! # An environment closed under fair-completion extensions

All standard budgeted models are admitted. Single-proposal histories supply
honest witnesses even when the fixed correlation inspects labels or causal
height. Full-history appends and null layers close these bases under completion.
-/
namespace ModalDistribution.LowerBound.Causal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]

namespace Context
variable (C : Context V P)
def UniqueProposals (H : History P (signature V).EventType) : Prop :=
  ∀ t ∈ H.val, ∀ s ∈ H.val, ∀ v u : V,
    t.event = .some ⟨.propose,[v]⟩ → s.event = .some ⟨.propose,[u]⟩ → v = u

inductive Admissible (B : Nat) : History P (signature V).EventType → Prop
  | standard {H} : C.Standard B H.val → Admissible B H
  | unique {H} : UniqueProposals H → Admissible B H
  | append {H} (p : P) (E : MaybeEvent (signature V).EventType) : Admissible B H →
      Admissible B (Stable.Construction.append H p E)
  | layer {H} (ps : List P) : Admissible B H → Admissible B (ObservationClosure.layer H ps)

def Environment (B : Nat) (M : Model (signature V) P) : Prop :=
  M.learner = C.T ∧ corrOf (symbols B).toBase M = C.κ ∧
    EnvOK (symbols B).toBase M ∧ C.Admissible B M.history

def Strong (H : History P (signature V).EventType) : Prop :=
  ∀ p a b v u, Closure (C.κ p H.val) a b →
    (∃ t ∈ H.val, t.event = .some ⟨.deliverSlow,[a,v]⟩) →
    (∃ t ∈ H.val, t.event = .some ⟨.deliverSlow,[b,u]⟩) → v = u
end Context

/-- The pointwise invariant covers all admitted prefixes and all permitted tails. -/
theorem strong (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (H : History P (signature V).EventType) (hH : C.Admissible B H)
    (hb : ∀ w ∈ H.val, C.Allowed B w) : C.Strong H := by
  revert hb
  induction hH with
  | @standard H hs =>
    intro hb
    let M := C.run B (fun _ => False) H
    have hbM : C.Executions B M := hb
    have heM := standard_env C B H (fun _ => False) hs
    have hκM : corrOf (auxiliary B).toBase M = C.κ :=
      EnvironmentOperations.model_correlation _ _ _ _ _
    have hback := standard_backward C B hbM rfl hκM hs
    have hsafe := Stable.safety_model (auxiliary_distinct B) hback heM
    let N := stripLive (auxiliary B) M
    have hκN : corrOf (auxiliary B).toBase N = C.κ :=
      (stripLive_corrOf M).trans hκM
    intro p a b v u hc ⟨t,ht,hev⟩ ⟨s,hs',heu⟩
    let w := finalWorld N p
    have hw : w.time ⪯ N.history.val := PreHistory.happensBeforeEq_refl _
    have hc' : Closure (Correlated N (auxiliary B).correlationSymb w) a b := by
      apply Closure.mono (R := C.κ p H.val) _ hc
      intro x y hxy
      change corrOf (auxiliary B).toBase N p H.val x y
      rw [hκN]
      exact hxy
    have hab := Closure.of_per (R := Correlated N (auxiliary B).correlationSymb w)
      (fun x y h => hsafe.correlationSymm hw (a := x) (b := y) h)
      (fun x y z h h' => hsafe.correlationTrans hw (a := x) (b := y) (c := z) h h') hc'
    have haa := hsafe.correlationTrans hw hab (hsafe.correlationSymm hw hab)
    have hv : Occurs N ((auxiliary B).vote a v B) :=
      ⟨t,ht,ofEvent_iff.mpr ⟨by simpa [auxiliary] using hev,ht⟩⟩
    have hu : Occurs N ((auxiliary B).vote b u B) :=
      ⟨s,hs',ofEvent_iff.mpr ⟨by simpa [auxiliary] using heu,hs'⟩⟩
    by_cases h : v = u
    · exact h
    · have hd := hsafe.depthBound_dominates a
      have hh := VM.conflicting_rank_lt hsafe hw haa hab h hd hv hu
      change maxDepth N (Correlated N (auxiliary B).correlationSymb) a ≤ B at hd
      change B < maxDepth N (Correlated N (auxiliary B).correlationSymb) a at hh
      omega
  | @unique H huniq =>
    intro hb p a b v u _ ⟨t,ht,he⟩ ⟨s,hs,he'⟩
    let M := C.run B (fun _ => False) H
    have hbM : C.Executions B M := hb
    obtain ⟨x,hx,hxE⟩ := vote_provenance C B hbM ht
      (n := B) (by simpa [auxiliary] using he)
    obtain ⟨y,hy,hyE⟩ := vote_provenance C B hbM hs
      (n := B) (by simpa [auxiliary] using he')
    exact huniq x (H.time_subset ht x hx) y (H.time_subset hs y hy) v u hxE hyE
  | @append H p E hA ih =>
    intro hb
    let K := Stable.Construction.append H p E
    let M := C.run B (fun _ => False) K
    let t : World P (signature V).EventType := (p,E,H.val)
    have hstrong := ih (fun w hw => hb w (Stable.Construction.append_subset H p E w hw))
    have ht : t ∈ K.val := Stable.Construction.append_mem H p E
    have hκrun : corrOf (symbols B).toBase M = C.κ :=
      EnvironmentOperations.model_correlation _ _ _ _ _
    have hmono : ThyHBB4.CausalMonotonicity M (symbols B).toBase := hCM M hκrun
    have below (q : P) : ∀ a b, C.κ q K.val a b → C.κ p H.val a b := by
      intro a b hc
      have hcM : Correlated M (symbols B).correlationSymb (finalWorld M q) a b := by
        change corrOf (symbols B).toBase M q K.val a b
        rw [hκrun]
        exact hc
      have htM := hmono (PreHistory.happensBeforeEq_refl _) hcM ht
      change corrOf (symbols B).toBase M p H.val a b at htM
      rwa [hκrun] at htM
    intro q a b v u hc ⟨x,hx,hxE⟩ ⟨y,hy,hyE⟩
    have hc' := Closure.mono (below q) hc
    rcases Stable.Construction.mem_append.mp hx with rfl | hx
    · rcases Stable.Construction.mem_append.mp hy with rfl | hy
      · have heq := MaybeEvent.some.inj (hxE.symm.trans hyE)
        have ha := congrArg Signature.Event.args heq
        simp only [List.cons.injEq, and_true] at ha
        exact ha.2
      · exact delivery_compatible C B (hb t ht) hxE b u hc' y hy hyE
    · rcases Stable.Construction.mem_append.mp hy with rfl | hy
      · exact (delivery_compatible C B (hb t ht) hyE a v (.symm hc') x hx hxE).symm
      · exact hstrong p a b v u hc' ⟨x,hx,hxE⟩ ⟨y,hy,hyE⟩
  | @layer H ps hA ih =>
    intro hb
    cases ps with
    | nil =>
      have he : ObservationClosure.layer H [] = H := by
        apply History.ext
        cases H with
        | mk h hh => cases h; rfl
      rw [he] at hb ⊢
      exact ih hb
    | cons p ps =>
      let K := ObservationClosure.layer H (p :: ps)
      let M := C.run B (fun _ => False) K
      have hstrong := ih (fun w hw => hb w (ObservationClosure.subset_layer H (p :: ps) w hw))
      have hκrun : corrOf (symbols B).toBase M = C.κ :=
        EnvironmentOperations.model_correlation _ _ _ _ _
      have hmono : ThyHBB4.CausalMonotonicity M (symbols B).toBase := hCM M hκrun
      have below (q : P) : ∀ a b, C.κ q K.val a b → C.κ p H.val a b := by
        intro a b hc
        have hcM : Correlated M (symbols B).correlationSymb (finalWorld M q) a b := by
          change corrOf (symbols B).toBase M q K.val a b
          rw [hκrun]
          exact hc
        have ht : ObservationClosure.tick H p ∈ K.val :=
          ObservationClosure.tick_mem (List.mem_cons_self ..)
        have htM := hmono (PreHistory.happensBeforeEq_refl _) hcM ht
        change corrOf (symbols B).toBase M p H.val a b at htM
        rwa [hκrun] at htM
      intro q a b v u hc ⟨x,hx,hxE⟩ ⟨y,hy,hyE⟩
      exact hstrong p a b v u (Closure.mono (below q) hc)
        ⟨x,ObservationClosure.atom_original hx hxE,hxE⟩
        ⟨y,ObservationClosure.atom_original hy hyE,hyE⟩

end ModalDistribution.LowerBound.Causal
