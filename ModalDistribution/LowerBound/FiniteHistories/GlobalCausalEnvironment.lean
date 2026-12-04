import ModalDistribution.LowerBound.FuseLowerBound.Histories

/-!
# Globally causal correlation cannot reject an honest history through EnvOK

One environment-valid model fixes the quorum intersections required at empty
time. Causal monotonicity places every later correlation below an empty-time
correlation at a minimal predecessor. Consequently every globally sequential
history on the same topology and correlation function satisfies `EnvOK`.

The conclusion does not assert coherence or a bound on realized row depth.
-/

namespace ModalDistribution.LowerBound.GlobalCausalEnvironment

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {σ : ProtocolSignature S}

omit [Nonempty P] in
private theorem empty_of_no_members {h : PreHistory P S.EventType}
    (hn : ∀ t : World P S.EventType, t ∉ h) : h = .mk [] := by
  cases h with
  | mk l =>
    cases l with
    | nil => rfl
    | cons t ts => exact False.elim (hn t (List.mem_cons_self ..))

/-- A nonempty possible past has an actual predecessor with empty strict past. -/
theorem empty_time_predecessor {M : Model S P} {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) (hn : ∃ t, t ≪ w) :
    ∃ t, t ≪ w ∧ t.time = .mk [] := by
  obtain ⟨t, ht, hmin⟩ := exists_causally_minimal (fun t => t ≪ w) hn
  refine ⟨t, ht, empty_of_no_members ?_⟩
  intro u hu
  exact hmin u hu (accessible_trans hw hu ht)

/-- Empty time is possible in every finite hereditary history, including the
empty history itself. -/
theorem empty_possible (M : Model S P) :
    (PreHistory.mk [] : PreHistory P S.EventType) ⪯ M.history.val := by
  by_cases hn : ∃ t : World P S.EventType, t ∈ M.history.val
  · let w : World P S.EventType := (Classical.ofNonempty, †, M.history.val)
    have hw : w.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
    have hn' : ∃ t, t ≪ w := hn
    obtain ⟨t, ht, he⟩ := empty_time_predecessor (M := M) (w := w) hw hn'
    have htH : t ∈ M.history.val := ht
    have hp : t.time ⪯ M.history.val :=
      Or.inl (History.happensBefore_of_mem htH)
    rwa [he] at hp
  · have he : M.history.val = .mk [] :=
      empty_of_no_members (fun t ht => hn ⟨t, ht⟩)
    exact Or.inr he.symm

/-- Any correlation at a possible observer is already present at some
participant's empty-time world. No symmetry or transitivity assumption is
needed. -/
theorem correlated_below_empty {M : Model S P}
    (hCM : CausalMonotonicity M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b : S.Value}
    (hc : Correlated M σ.correlationSymb w a b) :
    ∃ q : P, Correlated M σ.correlationSymb (q, †, .mk []) a b := by
  by_cases hn : ∃ t, t ≪ w
  · obtain ⟨t, ht, he⟩ := empty_time_predecessor hw hn
    refine ⟨t.place, ?_⟩
    have hct := hCM hw hc ht
    change corrOf σ M t.place t.time a b at hct
    change corrOf σ M t.place (.mk []) a b
    rwa [he] at hct
  · have he : w.time = .mk [] :=
      empty_of_no_members (fun t ht => hn ⟨t, ht⟩)
    refine ⟨w.place, ?_⟩
    change corrOf σ M w.place w.time a b at hc
    change corrOf σ M w.place (.mk []) a b
    rwa [he] at hc

/-- An environment-valid source model supplies all empty-time quorum
intersections. Every globally sequential target model on the same topology and
correlation function therefore satisfies `EnvOK`, provided its correlations
are causally monotone. This is independent of the target's causal depth. -/
theorem envOK_of_all_sequential {M₀ M : Model S P}
    (hT : M.learner = M₀.learner) (hκ : corrOf σ M = corrOf σ M₀)
    (hE₀ : EnvOK σ M₀) (hCM : CausalMonotonicity M σ)
    (hseq : ∀ p : P, isSequential (Event := S.EventType) p M.history.val) :
    EnvOK σ M := by
  intro w hw a b hc
  obtain ⟨q, hq⟩ := correlated_below_empty hCM hw hc
  have hq₀ : Correlated M₀ σ.correlationSymb (q, †, .mk []) a b := by
    change corrOf σ M₀ q (.mk []) a b
    change corrOf σ M q (.mk []) a b at hq
    rwa [hκ] at hq
  have hi := hE₀ (w := (q, †, .mk [])) (empty_possible M₀) hq₀
  apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
  intro Q hQ R hR
  have hQ₀ : Q ∈ (M₀.learner a).quorums := by rwa [← hT]
  have hR₀ : R ∈ (M₀.learner b).quorums := by rwa [← hT]
  obtain ⟨p, hp, _⟩ := (sat_diamond_pair_iff M₀ (q, †, .mk []) a b Formula.seq).mp
    hi Q hQ₀ R hR₀
  exact ⟨p, hp, isSequential_of_possible hw (hseq p)⟩

/-- A globally causally monotone correlation function admits every globally
sequential history whenever it admits any `EnvOK` history on that topology.
In particular, `EnvOK` alone cannot impose a positive delivery-depth delay on
honest histories by inspecting their event labels or causal depths. -/
theorem envOK_of_globally_causal {T : Topology S P} {κ : Correlation S P}
    (hCM : CausallyMonotone σ κ)
    (hExists : ∃ M₀ : Model S P,
      M₀.learner = T ∧ corrOf σ M₀ = κ ∧ EnvOK σ M₀)
    (M : Model S P) (hT : M.learner = T) (hκ : corrOf σ M = κ)
    (hseq : ∀ p : P, isSequential (Event := S.EventType) p M.history.val) :
    EnvOK σ M := by
  obtain ⟨M₀, hT₀, hκ₀, hE₀⟩ := hExists
  exact envOK_of_all_sequential (hT.trans hT₀.symm) (hκ.trans hκ₀.symm)
    hE₀ (hCM M hκ) hseq

end ModalDistribution.LowerBound.GlobalCausalEnvironment
