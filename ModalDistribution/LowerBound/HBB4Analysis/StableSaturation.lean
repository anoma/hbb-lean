import ModalDistribution.LowerBound.HBB4Analysis.StableCompletion
import ModalDistribution.LowerBound.FiniteHistories.FiniteSaturation
import Init.Data.List.FinRange

/-!
# Saturation of finite stable voting obligations

The finite progress measure counts participant/action pairs. The resulting
model satisfies the repaired forward rules and the original restricted
Knowledge theory. The original transient voting obligations are not asserted.
-/

namespace ModalDistribution.LowerBound.HBB4.Stable.Construction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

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
theorem forward_of_saturated (π : Params (signature V) P) (B : Nat) (Live : Set P)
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
      rw [htp] at hu; exact hu
    · have he : Eligible π B Live H t.place (.echo v) := by
        refine ⟨(run_live π B Live H t).mp hl, liftObs ht (observedAt_iff.mpr ho), ?_⟩
        intro u hu
        exact hex ⟨u, hu⟩
      have hu := hpresent t.place (.echo v) he
      refine ⟨v, (Sat.sometime ..).mpr ?_⟩
      rw [htp] at hu; exact hu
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
    rw [htp] at hu; exact hu
  · intro w _ l v htrig
    obtain ⟨t, ht, htp, htSat⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl, hc⟩ := (Sat.and ..).mp htSat
    have hfinal : ⟪finalWorld M t.place⟫ ⊨[M] (symbols B).seqEchoes v :=
      sequentialEchoes_iff.mpr (ThyHBB4C.sequentialEchoes_lift
        (M := M) (σ := symbols B) (w := finalWorld M t.place) (e := t)
        (PreHistory.happensBeforeEq_refl _) ht (sequentialEchoes_iff.mp hc))
    have hu := hpresent t.place (.fast l v) ⟨(run_live π B Live H t).mp hl, hfinal⟩
    apply (Sat.sometime ..).mpr
    rw [htp] at hu; exact hu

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

/-- Any finite list of participants and values covering the respective types
turns the extension-step theorem into a completed model. -/
theorem fair_good_of_growth (π : Params (signature V) P) (B : Nat)
    (M₀ : Model (signature V) P) (Live : Set P)
    (ps : List P) (hps : ∀ p ∈ Live, p ∈ ps) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (hinitial : ∃ H, Good π B M₀ Live H)
    (hgrow : ∀ H, Good π B M₀ Live H → ∀ p a, Eligible π B Live H p a →
      ∃ K, Good π B M₀ Live K ∧ H.val ⊆ K.val ∧ Present K p a) :
    ∃ H, Good π B M₀ Live H ∧ Stable.Fair (symbols B) (run π B Live H) := by
  let pairs := ps.flatMap (fun p => (actions vs B).map (fun a => (p, a)))
  obtain ⟨H, hgood, hsat⟩ := FiniteSaturation.exists_saturated pairs (Good π B M₀ Live)
    (fun H x => Present H x.1 x.2) (fun H x => Eligible π B Live H x.1 x.2) hinitial
    (by
      intro H hh x _ he _
      obtain ⟨K, hk, hsub, hp⟩ := hgrow H hh x.1 x.2 he
      exact ⟨K, hk, fun _ hs => present_mono hsub hs, hp⟩)
  refine ⟨H, hgood, hgood.thyLive, forward_of_saturated π B Live H ?_⟩
  intro p a he
  apply hsat (p, a) _ he
  exact List.mem_flatMap.mpr ⟨p, hps p he.1,
    List.mem_map.mpr ⟨a, actions_complete vs hvs B a, rfl⟩⟩

/-- The repaired theory has fair completion on every finite fuse topology at
its prescribed budget. The prefix may already use arbitrary natural ranks. -/
theorem completion (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Stable.Completion (symbols B) π.T π.κ := by
  classical
  intro M₀ hb he hT hκ Live hlive
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hparticipants p, h⟩⟩
  obtain ⟨H, hg, hf⟩ := fair_good_of_growth π B M₀ Live ps
    (fun p hp => (hps p).mpr hp) values hvalues
    ⟨ObservationClosure.twice M₀.history ps,
      initial_good π B Live hD M₀ hb he hT hκ hlive ps hps⟩
    (grow_good π B Live hD M₀ ps hps)
  refine ⟨run π B Live H, hg.backward, hf, hg.environment, hT.symm,
    (run_correlation π B Live H).trans hκ.symm, ?_, hg.subset, hg.newOnly⟩
  exact π.mkModel_isLive H Live

/-- Explicit finite instances exist for every natural budget, including zero.
The measured `AfterProposal` witness separately requires a positive budget. -/
theorem finite_completion (B : Nat) :
    Stable.Completion (symbols B) (finiteParams B).T (finiteParams B).κ :=
  completion (finiteParams B) B rfl
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v, rfl⟩)

end ModalDistribution.LowerBound.HBB4.Stable.Construction

namespace ModalDistribution.LowerBound.HBB4.Stable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

/-- An unconditional correct abstract protocol on the finite fuse topology.
Its voting obligations are the repaired ones, not those of `ThyHBB4C`. -/
def finiteProtocol (B : Nat) :
    Protocol (signature (Fin (B + 3))) (Fin (B + 2)) (symbols B).toBase :=
  stableProtocol (symbols B) (Construction.distinct_symbols B)
    (finiteParams B).T (finiteParams B).κ (Construction.finite_completion B)

theorem finiteProtocol_correct (B : Nat) : (finiteProtocol B).Correct :=
  stableProtocol_correct (symbols B) (Construction.distinct_symbols B)
    (finiteParams B).T (finiteParams B).κ (Construction.finite_completion B)

/-- The finite protocol covers every admissible environment on the fuse
topology with budget `B`; this is the hypothesis used by the lower bound. -/
theorem finiteProtocol_covers (B : Nat)
    (M : Model (signature (Fin (B + 3))) (Fin (B + 2)))
    (hT : M.learner = (finiteParams B).T)
    (hκ : corrOf (symbols B).toBase M = (finiteParams B).κ)
    (he : EnvOK (symbols B).toBase M) (hc : Coherent (symbols B).toBase M)
    (hd : DepthLE (symbols B).toBase M B) : (finiteProtocol B).env M :=
  ⟨env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) M he hc hd, hT, hκ⟩

/-- The universal lower bound now has an unconditional correct instance, on
finite participant and value types, for every positive budget. -/
theorem finiteProtocol_depth_bound_proposal (B : Nat) (hB : 1 ≤ B) :
    ∀ M ∈ (finiteProtocol B).executionsOn (finiteParams B).T (finiteParams B).κ,
      ∀ d ∈ M.history.val, ∀ v : Fin (B + 3),
        (⟪d⟫ ⊨[M] (symbols B).deliverSlow ((finiteParams B).g 0) v) →
        UsesOnly (finiteParams B).Q d → HonestCone d →
        AfterProposal (symbols B).toBase d → B + 3 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hhon hafter
  have h := fuse_depth_lower_bound_proposal (finiteProtocol B) (finiteProtocol_correct B)
    (finiteParams B) (by change 2 ≤ B + 1; omega)
    (fun N hT hκ hE hC hD =>
      finiteProtocol_covers B N hT hκ hE hC (by simpa [finiteParams] using hD))
    (fun _ he => he.1.1.correlationSeq) M hM d hd v hdel hQ hhon hafter
  change B + 1 + 2 ≤ worldDepth d at h
  omega

end ModalDistribution.LowerBound.HBB4.Stable
