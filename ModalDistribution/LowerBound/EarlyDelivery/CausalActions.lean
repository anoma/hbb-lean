import ModalDistribution.LowerBound.EarlyDelivery.CausalEnvironment
import ModalDistribution.LowerBound.FiniteHistories.FiniteSaturation

/-! # Finite action obligations for the globally causal compiler -/
namespace ModalDistribution.LowerBound.Causal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]
attribute [local instance] Classical.propDecidable

inductive Action (V : Type) (B : Nat) where
  | echo (v : V)
  | vote (a v : V) (n : Fin (B + 1))

def Action.atom {B : Nat} : Action V B → (signature V).EventType
  | .echo v => ⟨.echo,[v]⟩
  | .vote a v n => ⟨(auxiliary B).voteSymb n.val,[a,v]⟩

def Present {B : Nat} (H : History P (signature V).EventType) (p : P) (a : Action V B) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w.event = .some a.atom

namespace Context
variable (C : Context V P)
def VotePrerequisite (B : Nat) (H : History P (signature V).EventType)
    (p : P) (a v : V) (n : Nat) : Prop :=
  (n = 0 ∧ (HasCert C.T a (p,†,H.val) ⟨.echo,[v]⟩ ∨
    ∃ b, C.κ p H.val a b ∧ ∃ t ∈ H.val,
      t.event = .some ⟨(auxiliary B).voteSymb B,[b,v]⟩)) ∨
  ∃ k, n = k + 1 ∧ HasCert C.T a (p,†,H.val) ⟨(auxiliary B).voteSymb k,[a,v]⟩

def Enabled (B : Nat) (Live : Set P) (H : History P (signature V).EventType)
    (p : P) (a : Action V B) : Prop :=
  p ∈ Live ∧ match a with
  | .echo v => (∃ t ∈ H.val, t.event = .some ⟨.propose,[v]⟩) ∧
      ∀ u, ¬∃ t ∈ H.val, t.place = p ∧ t.event = .some ⟨.echo,[u]⟩
  | .vote a v n =>
      if C.Standard B H.val then
        UncontestedOrOutranked (C.run B Live H) (auxiliary B)
          (finalWorld (C.run B Live H) p) a v ∧ C.VotePrerequisite B H p a v n.val
      else n.val = B ∧ (∃ t ∈ H.val, t.event = .some ⟨.propose,[v]⟩) ∧
        C.Compatible p H.val a v
end Context

theorem auxiliary_vote_injective (B : Nat) {n m : Nat}
    (he : (auxiliary (V := V) B).voteSymb n = (auxiliary B).voteSymb m) : n = m := by
  by_cases hn : n = B
  · subst n
    by_cases hm : m = B
    · exact hm.symm
    · simp [auxiliary,hm] at he
  · by_cases hm : m = B
    · subst m; simp [auxiliary,hn] at he
    · simp [auxiliary,hn,hm] at he
      exact EventSymbol.vote.inj he

theorem auxiliary_vote_ne_slow (B n : Nat) :
    (auxiliary (V := V) B).voteSymb n ≠ (auxiliary B).deliverSlowSymb := by
  by_cases hn : n = B
  · simp [auxiliary,hn]
  · simp only [auxiliary,ite_eq_right hn]
    exact fun he => hn (EventSymbol.vote.inj he)

/-- Permitted normal ranks are globally bounded, including old prefix ranks. -/
theorem vote_rank_bound (C : Context V P) (B : Nat)
    {w : World P (signature V).EventType} (hw : C.Allowed B w) {a v : V} {n : Nat}
    (he : w.event = .some ⟨(auxiliary B).voteSymb n,[a,v]⟩) : n ≤ B := by
  rcases (hw _ he).1 with ⟨u,hu⟩ | ⟨u,hu⟩ | ⟨m,hm,b,u,hu⟩
  · have hh := congrArg Signature.Event.sym hu
    have hd := (auxiliary_distinct (V := V) B).propose_ne_vote n
    exact False.elim (hd hh.symm)
  · have hh := congrArg Signature.Event.sym hu
    by_cases hn : n = B <;> simp [auxiliary, symbols, hn] at hh
  · have hn := auxiliary_vote_injective (V := V) B (congrArg Signature.Event.sym hu)
    omega

/-- Each enabled action obeys the complete local permission relation. -/
theorem enabled_allowed (C : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) (hb : ∀ w ∈ H.val, C.Allowed B w)
    (p : P) (a : Action V B) (ha : C.Enabled B Live H p a) :
    C.Allowed B (p,.some a.atom,H.val) := by
  intro E hE
  have hEq : E = a.atom := (MaybeEvent.some.inj hE).symm
  subst E
  have hκ (M : Model (signature V) P) (hM : M = C.run B Live H) :
      corrOf (auxiliary B).toBase M = C.κ := by
    subst M
    exact EnvironmentOperations.model_correlation _ _ _ _ _
  cases a with
  | echo v =>
    obtain ⟨_,hprop,hnone⟩ := ha
    refine ⟨Or.inr (Or.inl ⟨v,rfl⟩),Or.inl ⟨?_,?_⟩⟩
    · constructor
      · intro u he
        have hu : v = u := by simp [Action.atom,World.event,auxiliary,symbols] at he; exact he
        subst u
        exact hprop
      · intro a u he; simp [Action.atom,World.event,auxiliary,symbols] at he
      · intro a u n he; simp [Action.atom,World.event,auxiliary,symbols] at he
      · intro a u he; simp [Action.atom,World.event,auxiliary,symbols] at he
      · intro a u he; simp [Action.atom,World.event,auxiliary,symbols] at he
      · intro u z _ hz
        exact False.elim (hnone z hz)
      · intro a b u z n he; simp [Action.atom,World.event,auxiliary,symbols] at he
    · intro a u he; cases he
  | vote a v rank =>
    refine ⟨Or.inr (Or.inr ⟨rank.val,by omega,a,v,rfl⟩),?_⟩
    by_cases hs : C.Standard B H.val
    · have hen : UncontestedOrOutranked (C.run B Live H) (auxiliary B)
          (finalWorld (C.run B Live H) p) a v ∧ C.VotePrerequisite B H p a v rank.val := by
        simpa only [Context.Enabled,ite_eq_left hs] using ha.2
      obtain ⟨huoo,hpre⟩ := hen
      let M := C.run B Live H
      have hcorr := hκ M rfl
      have henv := standard_env C B H Live hs
      have hp : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
      have raw {E : (signature V).EventType}
          (ho : ObservedAt M (finalWorld M p) (Formula.ofEvent E)) :
          ∃ t ∈ H.val, t.event = .some E := by
        obtain ⟨t,ht,he⟩ := ho
        exact ⟨t,ht,(ofEvent_iff.mp he).1⟩
      have cor (x y : V) : Correlated M (auxiliary B).correlationSymb (finalWorld M p) x y ↔
          C.κ p H.val x y := by change corrOf (auxiliary B).toBase M p H.val x y ↔ _; rw [hcorr]
      have identify {m : Nat} {b u : V}
          (he : World.event (p,MaybeEvent.some (Action.vote a v rank).atom,H.val) =
            .some ⟨(auxiliary B).voteSymb m,[b,u]⟩) : rank.val = m ∧ a = b ∧ v = u := by
        have ee := MaybeEvent.some.inj he
        have hn := auxiliary_vote_injective (V := V) B (congrArg Signature.Event.sym ee)
        have hv := congrArg Signature.Event.args ee
        simp only [Action.atom,List.cons.injEq,and_true] at hv
        exact ⟨hn,hv⟩
      refine Or.inl ⟨?_,?_⟩
      · constructor
        · intro u he; simp [Action.atom,World.event,auxiliary,symbols] at he
        · intro b u he
          obtain ⟨hn,rfl,rfl⟩ := identify he
          rcases hpre with ⟨_,hc⟩ | ⟨k,hk,_⟩
          · rcases hc with hc | ⟨b,hc,t,ht,he⟩
            · exact Or.inl hc
            · exact Or.inr ⟨b,B,hc,t,ht,he⟩
          · omega
        · intro b u n he
          obtain ⟨hn,rfl,rfl⟩ := identify he
          rcases hpre with ⟨hz,_⟩ | ⟨k,hk,hc⟩
          · omega
          · have heq : k = n := by omega
            subst k
            exact hc
        · intro b u he
          have hh := congrArg Signature.Event.sym (MaybeEvent.some.inj he)
          exact False.elim (auxiliary_vote_ne_slow (V := V) B rank.val hh)
        · intro b u he
          by_cases hn : rank.val = B <;> simp [Action.atom,World.event,auxiliary,symbols,hn] at he
        · intro u z he; simp [Action.atom,World.event,auxiliary,symbols] at he
        · intro b c u z n he hz hc hne
          obtain ⟨_,rfl,rfl⟩ := identify he
          obtain ⟨t,ht,_,htE⟩ := hz
          have hca := henv.1.correlationSymm hp ((cor a c).mpr hc)
          have hobs : ObservedAt M (finalWorld M p) ((auxiliary B).vote c z n) :=
            ⟨t,ht,ofEvent_iff.mpr ⟨htE,ht⟩⟩
          obtain ⟨d,m,hm,hda,ho⟩ := huoo c z n hca hne hobs
          exact ⟨d,m,hm,(cor a d).mp (henv.1.correlationSymm hp hda),raw ho⟩
      · intro b u he
        have hv := congrArg Signature.Event.args he
        simp only [Action.atom,List.cons.injEq,and_true] at hv
        obtain ⟨rfl,rfl⟩ := hv
        intro c z hc t ht htE
        have hcM : Closure (Correlated M (auxiliary B).correlationSymb (finalWorld M p)) a c :=
          Closure.mono (fun x y hxy => (cor x y).mpr hxy) hc
        have hac := Closure.of_per
          (R := Correlated M (auxiliary B).correlationSymb (finalWorld M p))
          (fun x y h => henv.1.correlationSymm hp (a := x) (b := y) h)
          (fun x y z h h' => henv.1.correlationTrans hp (a := x) (b := y) (c := z) h h') hcM
        by_cases heq : v = z
        · exact heq
        · have ho : ObservedAt M (finalWorld M p) ((auxiliary B).vote c z B) :=
            ⟨t,ht,ofEvent_iff.mpr ⟨by simpa [auxiliary] using htE,ht⟩⟩
          obtain ⟨d,m,hm,_,t',ht',htE'⟩ := huoo c z B
            (henv.1.correlationSymm hp hac) (Ne.symm heq) ho
          have hbound := vote_rank_bound C B (hb t' ht') (ofEvent_iff.mp htE').1
          omega
    · have hen : rank.val = B ∧ (∃ t ∈ H.val, t.event = .some ⟨.propose,[v]⟩) ∧
          C.Compatible p H.val a v := by
        simpa only [Context.Enabled,ite_eq_right hs] using ha.2
      exact Or.inr ⟨hs,a,v,by simp [Action.atom,auxiliary,hen.1],hen.2⟩

end ModalDistribution.LowerBound.Causal
