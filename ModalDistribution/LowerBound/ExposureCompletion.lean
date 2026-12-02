import ModalDistribution.LowerBound.ExposureEnvironment
import ModalDistribution.LowerBound.EarlyDeliveryProtocol

/-! # Finite completion on arbitrary exposure-based topologies -/
namespace ModalDistribution.LowerBound.Exposure
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]

structure Context (V P : Type) where
  T : Topology (signature V) P
  F : Set P → V → V → Prop

namespace Context
variable (π : Context V P)
def κ : Correlation (signature V) P := correlation π.F
variable (σ : ThyHBB4.ProtocolSignature (signature V))
def mkModel (σ : ThyHBB4.ProtocolSignature (signature V)) (H : History P (signature V).EventType) (Live : Set P) : Model (signature V) P where
  history := H
  predInterp := fun p h => fun x =>
    (x = ⟨σ.liveSymb, []⟩ ∧ p ∈ Live) ∨ ∃ a b, x = ⟨σ.correlationSymb, [a, b]⟩ ∧ π.κ p h a b
  learner := π.T

theorem mkModel_learner (H : History P (signature V).EventType) (Live : Set P) :
    (π.mkModel σ H Live).learner = π.T := rfl

theorem mkModel_hist (H : History P (signature V).EventType) (Live : Set P) :
    (π.mkModel σ H Live).history = H := rfl

theorem mkModel_corrOf (H : History P (signature V).EventType) (Live : Set P) :
    corrOf σ (π.mkModel σ H Live) = π.κ := by
  funext p h a b
  apply propext
  change ((⟨σ.correlationSymb, [a, b]⟩ : (signature V).AtomicPredType) = ⟨σ.liveSymb, []⟩ ∧ p ∈ Live) ∨
    (∃ a' b', (⟨σ.correlationSymb, [a, b]⟩ : (signature V).AtomicPredType) = ⟨σ.correlationSymb, [a', b']⟩ ∧
      π.κ p h a' b') ↔ π.κ p h a b
  constructor
  · rintro (⟨h1, _⟩ | ⟨a', b', h1, h2⟩)
    · exact absurd (congrArg Signature.AtomicPred.args h1) (by simp)
    · have := congrArg Signature.AtomicPred.args h1
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      exact h2
  · intro h1; exact Or.inr ⟨a, b, rfl, h1⟩

theorem mkModel_isLive (H : History P (signature V).EventType) (Live : Set P) (p : P)
    (h : PreHistory P (signature V).EventType) : IsLive σ (π.mkModel σ H Live) p h ↔ p ∈ Live := by
  change ((⟨σ.liveSymb, []⟩ : (signature V).AtomicPredType) = ⟨σ.liveSymb, []⟩ ∧ p ∈ Live) ∨
    (∃ a' b', (⟨σ.liveSymb, []⟩ : (signature V).AtomicPredType) = ⟨σ.correlationSymb, [a', b']⟩ ∧
      π.κ p h a' b') ↔ p ∈ Live
  constructor
  · rintro (⟨_, h1⟩ | ⟨a', b', h1, _⟩)
    · exact h1
    · exact absurd (congrArg Signature.AtomicPred.args h1) (by simp)
  · intro h1; exact Or.inl ⟨rfl, h1⟩

theorem correlated_iff (σ : ThyHBB4C.ProtocolSignature (signature V))
    {M : Model (signature V) P} (hκ : corrOf σ.toBase M = π.κ)
    (w : World P (signature V).EventType) (a b : V) :
    Correlated M σ.correlationSymb w a b ↔ π.κ w.place w.time a b := by
  change corrOf σ.toBase M w.place w.time a b ↔ _
  rw [hκ]
end Context

namespace Construction
/-- The finite set of event types that completion may add. -/
inductive Action (V : Type) (B : Nat) where
  | echo (v : V)
  | vote (l v : V) (n : Fin (B + 1))
  | slow (l v : V)
  | fast (l v : V)

def Action.atom {B : Nat} : Action V B → (signature V).EventType
  | .echo v => ⟨.echo, [v]⟩
  | .vote l v n => ⟨.vote n.val, [l, v]⟩
  | .slow l v => ⟨.deliverSlow, [l, v]⟩
  | .fast l v => ⟨.deliverFast, [l, v]⟩

def Present {B : Nat} (H : History P (signature V).EventType) (p : P) (a : Action V B) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w.event = .some a.atom

def run (π : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) : Model (signature V) P :=
  π.mkModel (symbols B).toBase H Live

def VotePrerequisite (M : Model (signature V) P) (B : Nat) (p : P) (l v : V) (n : Nat) : Prop :=
  (n = 0 ∧ ((⟪finalWorld M p⟫ ⊨[M] (symbols B).echoCertificate l v) ∨
    ∃ s, Correlated M (symbols B).correlationSymb (finalWorld M p) l s ∧
      ObservedAt M (finalWorld M p) ((symbols B).vote s v B))) ∨
  ∃ k, n = k + 1 ∧ (⟪finalWorld M p⟫ ⊨[M] (symbols B).voteCertificate l v k)

/-- A missing action can be appended above the entire current history when its
backward prerequisites hold there. Echoes are added only for participants that
have never echoed. Voting uses the stable, final-world `UoO` guard. -/
def Eligible (π : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) (p : P) (a : Action V B) : Prop :=
  p ∈ Live ∧
    match a with
    | .echo v => ObservedAt (run π B Live H) (finalWorld (run π B Live H) p) ((symbols B).propose v) ∧
        ∀ u, ¬ OccursAt (run π B Live H) p ((symbols B).echo u)
    | .vote l v n =>
        UncontestedOrOutranked (run π B Live H) (symbols B)
          (finalWorld (run π B Live H) p) l v ∧
        VotePrerequisite (run π B Live H) B p l v n.val
    | .slow l v =>
        ⟪finalWorld (run π B Live H) p⟫ ⊨[run π B Live H] (symbols B).voteCertificate l v B
    | .fast _ v =>
        ⟪finalWorld (run π B Live H) p⟫ ⊨[run π B Live H] (symbols B).seqEchoes v

/-- Extensions considered by the finite saturation argument. -/
structure Good (π : Context V P) (B : Nat)
    (M₀ : Model (signature V) P) (Live : Set P) (H : History P (signature V).EventType) : Prop where
  backward : BackwardRules (run π B Live H) (symbols B)
  environment : Env (symbols B) (run π B Live H)
  thyLive : Theory.Valid (M := run π B Live H) (ThyLive (symbols B).liveSymb)
  subset : M₀.history.val ⊆ H.val
  sequential : ∀ p, isSequential (Event := (signature V).EventType) p H.val ↔
    isSequential (Event := (signature V).EventType) p M₀.history.val
  newOnly : ∀ w ∈ H.val, w ∉ M₀.history.val →
    w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨(symbols B).proposeSymb, [v]⟩

open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open HBB4.Stable.Construction (LocalRules local_of_backward backward_of_local)


variable (π : Context V P) (B : Nat) (Live : Set P)

theorem distinct_symbols : DistinctSymbols (symbols (V := V) B) := by
  constructor <;> intros <;> simp [symbols]

theorem run_live (H : History P (signature V).EventType) (w : World P (signature V).EventType) :
    (⟪w⟫ ⊨[run π B Live H] (symbols B).live) ↔ w.place ∈ Live :=
  π.mkModel_isLive (symbols B).toBase H Live w.place w.time

theorem run_correlation (H : History P (signature V).EventType) :
    corrOf (symbols B).toBase (run π B Live H) = π.κ := π.mkModel_corrOf (symbols B).toBase H Live

theorem environment_flat (H K : History P (signature V).EventType)
    (hx : FlatExtension H K) (he : Env (symbols B) (run π B Live H)) :
    Env (symbols B) (run π B Live K) :=
  env_flat (S := signature V) π.F (M := run π B Live H) (N := run π B Live K) rfl
    (run_correlation π B Live H) (run_correlation π B Live K) hx he

theorem environment_twice (H : History P (signature V).EventType) (ps : List P)
    (he : Env (symbols B) (run π B Live H)) :
    Env (symbols B) (run π B Live (ObservationClosure.twice H ps)) := by
  have step (J : History P (signature V).EventType) :
      FlatExtension J (ObservationClosure.layer J ps) :=
    ⟨ObservationClosure.subset_layer J ps, by
      intro t ht hn
      obtain ⟨p, _, rfl⟩ := (ObservationClosure.mem_layer.mp ht).resolve_right hn
      rfl, fun _ => ObservationClosure.sequential_layer_iff⟩
  exact environment_flat π B Live _ _ (step _) (environment_flat π B Live _ _ (step _) he)

/-- Reinterpreting only topology/correlation-identical models preserves every
local backward rule. -/
theorem run_backward (M₀ : Model (signature V) P)
    (hb : BackwardRules M₀ (symbols B)) (hT : M₀.learner = π.T)
    (hκ : corrOf (symbols B).toBase M₀ = π.κ) :
    BackwardRules (run π B Live M₀.history) (symbols B) := by
  apply backwardRules_of_cover (distinct_symbols B)
  intro w hw E _ _
  exact ⟨M₀, hb, hT, hκ.trans (run_correlation π B Live M₀.history).symm, hw⟩

theorem twice_backward (H : History P (signature V).EventType) (ps : List P)
    (hb : BackwardRules (run π B Live H) (symbols B)) :
    BackwardRules (run π B Live (ObservationClosure.twice H ps)) (symbols B) := by
  apply backwardRules_of_cover (distinct_symbols B)
  intro w hw E he _
  exact ⟨run π B Live H, hb, rfl, rfl, ObservationClosure.twice_atom_original hw he⟩

/-- Closing a valid extension under the two null observation layers supplies
`ThyLive` without changing any event prerequisite or sequentiality status. -/
theorem close_good (M₀ : Model (signature V) P)
    (H : History P (signature V).EventType) (ps : List P)
    (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hb : BackwardRules (run π B Live H) (symbols B))
    (he : Env (symbols B) (run π B Live H))
    (hsub : M₀.history.val ⊆ H.val)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p H.val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hnew : ∀ w ∈ H.val, w ∉ M₀.history.val →
      w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨(symbols B).proposeSymb, [v]⟩)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p H.val) :
    Good π B M₀ Live (ObservationClosure.twice H ps) where
  backward := twice_backward π B Live H ps hb
  environment := environment_twice π B Live H ps he
  thyLive := ObservationClosure.thyLive rfl
    (fun w => (run_live π B Live _ w).trans (hps w.place).symm)
    (fun p hp => hlive p ((hps p).mp hp))
  subset := fun t ht => ObservationClosure.subset_twice H ps t (hsub t ht)
  sequential := fun p => ObservationClosure.sequential_twice_iff.trans (hseq p)
  newOnly := by
    intro w hw hnot
    by_cases hold : w ∈ H.val
    · exact hnew w hold hnot
    · obtain ⟨hp, he⟩ := ObservationClosure.twice_new hw hold
      exact ⟨(hps w.place).mp hp, fun v hh => by rw [he] at hh; cases hh⟩

/-- Every valid prefix has a good extension before any saturation step. -/
theorem initial_good (M₀ : Model (signature V) P)
    (hb : BackwardRules M₀ (symbols B)) (he : Env (symbols B) M₀)
    (hT : M₀.learner = π.T) (hκ : corrOf (symbols B).toBase M₀ = π.κ)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live) :
    Good π B M₀ Live (ObservationClosure.twice M₀.history ps) := by
  apply close_good π B Live M₀ M₀.history ps hps
    (run_backward π B Live M₀ hb hT hκ)
    (env_flat (S := signature V) π.F hT.symm hκ (run_correlation π B Live M₀.history)
      ⟨fun _ ht => ht, by intro t ht hn; exact (hn ht).elim, fun _ => Iff.rfl⟩ he)
    (fun _ ht => ht) (fun _ => Iff.rfl)
  · intro w hw hn; exact (hn hw).elim
  · exact hlive



theorem append_backward (H : History P (signature V).EventType) (p : P) (a : Action V B)
    (hb : BackwardRules (run π B Live H) (symbols B))
    (hnew : LocalRules (symbols B) π.T π.κ (p, .some a.atom, H.val)) :
    BackwardRules (run π B Live (append H p (.some a.atom))) (symbols B) := by
  apply backward_of_local
  intro w hw
  rw [run_correlation]
  rcases mem_append.mp hw with rfl | hw
  · exact hnew
  · have hh := local_of_backward hb hw
    rw [run_correlation] at hh
    exact hh

/-- Every eligible action satisfies all local backward and non-equivocation
constraints above the current final history. -/
theorem eligible_local (H : History P (signature V).EventType) (p : P) (a : Action V B)
    (henv : Env (symbols B) (run π B Live H)) (ha : Eligible π B Live H p a) :
    LocalRules (symbols B) π.T π.κ (p, .some a.atom, H.val) := by
  let M := run π B Live H
  have hp : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have raw {E : (signature V).EventType} (h : ObservedAt M (finalWorld M p) (Formula.ofEvent E)) :
      ∃ t ∈ H.val, t.event = .some E := by
    obtain ⟨t, ht, he⟩ := h
    exact ⟨t, ht, (ofEvent_iff'.mp he).1⟩
  have corr {l s : V} : Correlated M (symbols B).correlationSymb (finalWorld M p) l s ↔
      π.κ p H.val l s := π.correlated_iff (symbols B) (run_correlation π B Live H) _ _ _
  cases a with
  | echo v₀ =>
    obtain ⟨_, hprop, hnone⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
      subst v
      exact raw hprop
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro v u _ hu
      obtain ⟨t, ht, htp, he⟩ := hu
      exact (hnone u ⟨t, ht, htp, ofEvent_iff'.mpr ⟨he, ht⟩⟩).elim
    · intro l b v u n he
      simp [World.event, Action.atom, symbols] at he
  | vote l₀ v₀ rank =>
    obtain ⟨_, huoo, hpre⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨hn, rfl, rfl⟩ := he
      have hn' := EventSymbol.vote.inj hn
      rcases hpre with ⟨_, hc⟩ | ⟨k, hk, _⟩
      · rcases hc with hc | ⟨s, hls, ho⟩
        · exact Or.inl ((cert_iff hp _ _).mp hc)
        · exact Or.inr ⟨s, B, corr.mp hls, raw ho⟩
      · omega
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨hn, rfl, rfl⟩ := he
      have hn' := EventSymbol.vote.inj hn
      rcases hpre with ⟨hzero, _⟩ | ⟨k, hk, hc⟩
      · omega
      · have hkn : k = n := by omega
        subst k
        exact (cert_iff hp _ _).mp hc
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro v u he
      simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he hu hlb hne
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨_, rfl, rfl⟩ := he
      obtain ⟨t, ht, _, hev⟩ := hu
      have hbl : Correlated M (symbols B).correlationSymb (finalWorld M p) b l₀ :=
        henv.1.correlationSymm hp (corr.mpr hlb)
      have hobs : ObservedAt M (finalWorld M p) ((symbols B).vote b u n) :=
        ⟨t, ht, ofEvent_iff'.mpr ⟨hev, ht⟩⟩
      obtain ⟨c, m, hm, hcl, ho⟩ := huoo b u n hbl hne hobs
      exact ⟨c, m, hm, corr.mp (henv.1.correlationSymm hp hcl), raw ho⟩
  | slow l₀ v₀ =>
    obtain ⟨_, hc⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (cert_iff hp _ _).mp hc
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro v u he
      simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he
      simp [World.event, Action.atom, symbols] at he
  | fast l₀ v₀ =>
    obtain ⟨_, hc⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (seqEchoes_iff hp _).mp hc
    · intro v u he
      simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he
      simp [World.event, Action.atom, symbols] at he

/-- Adding an eligible action and closing under observation yields another good
extension, with that participant/event pair present. -/
theorem grow_good (M₀ : Model (signature V) P)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (H : History P (signature V).EventType) (hg : Good π B M₀ Live H)
    (p : P) (a : Action V B) (ha : Eligible π B Live H p a) :
    ∃ K : History P (signature V).EventType,
      Good π B M₀ Live K ∧ H.val ⊆ K.val ∧ Present K p a := by
  let J := append H p (.some a.atom)
  let K := ObservationClosure.twice J ps
  have hsub : H.val ⊆ J.val := append_subset H p _
  have hb : BackwardRules (run π B Live J) (symbols B) :=
    append_backward π B Live H p a hg.backward (eligible_local π B Live H p a hg.environment ha)
  have he : Env (symbols B) (run π B Live J) :=
    environment_flat π B Live H J
      ⟨hsub, by
        intro t ht hn
        exact congrArg World.time ((mem_append.mp ht).resolve_right hn),
        fun _ => append_sequential_iff⟩ hg.environment
  have hseq : ∀ q, isSequential (Event := (signature V).EventType) q J.val ↔
      isSequential (Event := (signature V).EventType) q M₀.history.val :=
    fun q => append_sequential_iff.trans (hg.sequential q)
  have hnew : ∀ w ∈ J.val, w ∉ M₀.history.val →
      w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨(symbols B).proposeSymb, [v]⟩ := by
    intro w hw hn
    rcases mem_append.mp hw with rfl | hw
    · refine ⟨ha.1, ?_⟩
      intro v
      cases a <;> simp [World.event, Action.atom, symbols]
    · exact hg.newOnly w hw hn
  have hlive : ∀ q ∈ Live, isSequential (Event := (signature V).EventType) q J.val := by
    intro q hq
    apply append_sequential_iff.mpr
    have hl := (run_live π B Live H (finalWorld (run π B Live H) q)).mpr hq
    exact thyLive_liveSeq hg.thyLive (PreHistory.happensBeforeEq_refl _) hl
  refine ⟨K, close_good π B Live M₀ J ps hps hb he
    (fun w hw => hsub w (hg.subset w hw)) hseq hnew hlive,
    fun w hw => ObservationClosure.subset_twice J ps w (hsub w hw), ?_⟩
  exact ⟨(p, .some a.atom, H.val), ObservationClosure.subset_twice J ps _ (append_mem H p _),
    rfl, rfl⟩

theorem present_occursAt {B : Nat} {M : Model (signature V) P}
    {H : History P (signature V).EventType} (hH : M.history = H) {p : P} {a : Action V B} :
    Present H p a ↔ OccursAt M p (Formula.ofEvent a.atom) := by
  constructor
  · rintro ⟨w, hw, hwp, he⟩
    have hm : w ∈ M.history.val := hH ▸ hw
    exact ⟨w, hm, hwp, ofEvent_iff.mpr ⟨he, hm⟩⟩
  · rintro ⟨w, hw, hwp, he⟩
    exact ⟨w, hH ▸ hw, hwp, (ofEvent_iff.mp he).1⟩

omit [Nonempty P] in
theorem present_mono {B : Nat} {H K : History P (signature V).EventType}
    (h : H.val ⊆ K.val) {p : P} {a : Action V B} : Present H p a → Present K p a := by
  rintro ⟨w, hw, hwp, he⟩
  exact ⟨w, h w hw, hwp, he⟩

/-- Final-history eligibility is sufficient to discharge every repaired forward
obligation, including obligations triggered at earlier actual worlds. -/
theorem forward_of_saturated (π : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType)
    (hsat : ∀ p a, Eligible π B Live H p a → Present H p a) :
    Stable.ForwardRules (run π B Live H) (symbols B) := by
  classical
  let M := run π B Live H
  have hpresent : ∀ p a, Eligible π B Live H p a → OccursAt M p (Formula.ofEvent a.atom) :=
    fun p a he => (present_occursAt (M := M) rfl).mp (hsat p a he)
  have liftObs : ∀ {t : World P (signature V).EventType} {φ : Formula (signature V)},
      t ∈ M.history.val → ObservedAt M t φ → ObservedAt M (finalWorld M t.place) φ := by
    intro t φ ht ⟨e, het, he⟩
    exact ⟨e, M.history.time_subset ht e het, he⟩
  have liftCert : ∀ {t : World P (signature V).EventType} {l : V}
      {φ : Formula (signature V)}, t ∈ M.history.val →
      (⟪t⟫ ⊨[M] □ᶠ↓[[l]] φ) → (⟪finalWorld M t.place⟫ ⊨[M] □ᶠ↓[[l]] φ) := by
    intro t l φ ht hc
    exact lift_boxPast_to_end M (M.history.time_subset ht) hc t.place
  constructor
  · intro w _ v htrig
    obtain ⟨t, ht, htp, htSat⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl, ho⟩ := (Sat.and ..).mp htSat
    by_cases hex : ∃ u, OccursAt M t.place ((symbols B).echo u)
    · obtain ⟨u, hu⟩ := hex
      refine ⟨u, (Sat.sometime ..).mpr ?_⟩
      simpa only [htp] using hu
    · have he : Eligible π B Live H t.place (.echo v) := by
        refine ⟨(run_live π B Live H t).mp hl, liftObs ht (observedAt_iff.mpr ho), ?_⟩
        intro u hu
        exact hex ⟨u, hu⟩
      have hu := hpresent t.place (.echo v) he
      refine ⟨v, (Sat.sometime ..).mpr ?_⟩
      simpa only [htp] using hu
  · intro t ht l v hl hu hc
    apply (Sat.sometime ..).mpr
    exact hpresent t.place (.vote l v ⟨0, by omega⟩)
      ⟨(run_live π B Live H t).mp hl, hu,
        Or.inl ⟨rfl, Or.inl (liftCert ht hc)⟩⟩
  · intro t ht l s v hl hu hcorr ho
    apply (Sat.sometime ..).mpr
    exact hpresent t.place (.vote l v ⟨0, by omega⟩)
      ⟨(run_live π B Live H t).mp hl, hu,
        Or.inl ⟨rfl, Or.inr ⟨s, hcorr, liftObs ht (observedAt_iff.mpr ho)⟩⟩⟩
  · intro t ht l v n hn hl hu hc
    apply (Sat.sometime ..).mpr
    exact hpresent t.place (.vote l v ⟨n + 1, by change n < B at hn; omega⟩)
      ⟨(run_live π B Live H t).mp hl, hu,
        Or.inr ⟨n, rfl, liftCert ht hc⟩⟩
  · intro w _ l v htrig
    obtain ⟨t, ht, htp, htSat⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl, hc⟩ := (Sat.and ..).mp htSat
    have hu := hpresent t.place (.slow l v)
      ⟨(run_live π B Live H t).mp hl, liftCert ht hc⟩
    apply (Sat.sometime ..).mpr
    simpa only [htp] using hu
  · intro w _ l v htrig
    obtain ⟨t, ht, htp, htSat⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl, hc⟩ := (Sat.and ..).mp htSat
    have hfinal : ⟪finalWorld M t.place⟫ ⊨[M] (symbols B).seqEchoes v :=
      sequentialEchoes_iff.mpr (ThyHBB4C.sequentialEchoes_lift
        (M := M) (σ := symbols B) (w := finalWorld M t.place) (e := t)
        (PreHistory.happensBeforeEq_refl _) ht (sequentialEchoes_iff.mp hc))
    have hu := hpresent t.place (.fast l v) ⟨(run_live π B Live H t).mp hl, hfinal⟩
    apply (Sat.sometime ..).mpr
    simpa only [htp] using hu

def actions (vs : List V) (B : Nat) : List (Action V B) :=
  vs.map Action.echo ++ vs.flatMap (fun l => vs.flatMap (fun v =>
    (List.finRange (B + 1)).map (Action.vote l v) ++ [Action.slow l v, Action.fast l v]))

theorem actions_complete (vs : List V) (hvs : ∀ v, v ∈ vs) (B : Nat) (a : Action V B) :
    a ∈ actions vs B := by
  cases a with
  | echo v =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hvs v, rfl⟩)
  | vote l v n =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨l, hvs l, List.mem_flatMap.mpr ⟨v, hvs v, ?_⟩⟩
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨n, List.mem_ofFn.mpr ⟨n, rfl⟩, rfl⟩)
  | slow l v =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨l, hvs l, List.mem_flatMap.mpr ⟨v, hvs v,
      List.mem_append_right _ (List.mem_cons_self)⟩⟩
  | fast l v =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨l, hvs l, List.mem_flatMap.mpr ⟨v, hvs v,
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self))⟩⟩


end Construction
end ModalDistribution.LowerBound.Exposure
