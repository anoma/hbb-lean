import ModalDistribution.LowerBound.HBB4Analysis.StableCompletion
import ModalDistribution.LowerBound.FiniteHistories.GlobalCausalEnvironment

/-!
# Environment preservation for exposure-based correlation

Correlation depends on the set of sequential participants, independently of the
observer. A parallel layer of worlds with the full old history as past preserves
the environment and the realized depth, for arbitrary topologies.
-/
namespace ModalDistribution.LowerBound.Exposure

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]

/-- Correlation observes precisely which participants remain sequential. -/
def correlation (F : Set P → S.Value → S.Value → Prop) : Correlation S P :=
  fun _ h => F (fun p => isSequential (Event := S.EventType) p h)

/-- A layer adds worlds with the entire old history as their past. -/
structure FlatExtension (H K : History P S.EventType) : Prop where
  subset : H.val ⊆ K.val
  new_time : ∀ t ∈ K.val, t ∉ H.val → t.time = H.val
  sequential : ∀ p, isSequential (Event := S.EventType) p K.val ↔
    isSequential (Event := S.EventType) p H.val

variable {σ : ThyHBB4C.ProtocolSignature S}

omit [Nonempty P] in
/-- Full-history layers introduce only the new final possible time. -/
theorem possible_flat {H K : History P S.EventType} (h : FlatExtension H K)
    {t : PreHistory P S.EventType} (ht : t ⪯ K.val) : t ⪯ H.val ∨ t = K.val := by
  rcases ht with ⟨p, e, hm⟩ | he
  · by_cases hold : (p, e, t) ∈ H.val
    · exact Or.inl (Or.inl ⟨p, e, hold⟩)
    · exact Or.inl (Or.inr (h.new_time _ hm hold))
  · exact Or.inr he

/-- Full-history layers cannot increase realized correlation depth. -/
theorem maxDepth_flat (F : Set P → S.Value → S.Value → Prop)
    {M N : Model S P}
    (hM : corrOf σ.toBase M = correlation F)
    (hN : corrOf σ.toBase N = correlation F)
    (hx : FlatExtension M.history N.history) (a : S.Value) :
    maxDepth N (Correlated N σ.correlationSymb) a ≤
      maxDepth M (Correlated M σ.correlationSymb) a := by
  classical
  have eval (K : Model S P) (hK : corrOf σ.toBase K = correlation F)
      (w : World P S.EventType) :
      Correlated K σ.correlationSymb w =
        F (fun p => isSequential (Event := S.EventType) p w.time) := by
    funext b c
    change corrOf σ.toBase K w.place w.time b c = _
    rw [hK]
    rfl
  have hseq : (fun p => isSequential (Event := S.EventType) p N.history.val) =
      (fun p => isSequential (Event := S.EventType) p M.history.val) := by
    funext p
    exact propext (hx.sequential p)
  have same (w : World P S.EventType) :
      Correlated N σ.correlationSymb w = Correlated M σ.correlationSymb w := by
    rw [eval N hN, eval M hM]
  have final (w : World P S.EventType) (ht : w.time = N.history.val) :
      Correlated N σ.correlationSymb w =
        Correlated M σ.correlationSymb (finalWorld M w.place) := by
    rw [eval N hN, eval M hM, ht]
    change F _ = F _
    rw [hseq]
    rfl
  obtain ⟨ws, hp, hc, hr⟩ := maxDepth_attained N (Correlated N σ.correlationSymb) a
  let proj := fun w : World P S.EventType =>
    if w.time ⪯ M.history.val then w else finalWorld M w.place
  have pp (w : World P S.EventType) : (proj w).time ⪯ M.history.val := by
    by_cases h : w.time ⪯ M.history.val
    · have e : proj w = w := ite_eq_left h
      rw [e]
      exact h
    · have e : proj w = finalWorld M w.place := ite_eq_right h
      rw [e]
      exact PreHistory.happensBeforeEq_refl _
  have rows (i) : Correlated M σ.correlationSymb (proj (ws i)) =
      Correlated N σ.correlationSymb (ws i) := by
    by_cases hn : (ws i).time ⪯ M.history.val
    · have e : proj (ws i) = ws i := ite_eq_left hn
      rw [e]
      exact (same _).symm
    · have e : proj (ws i) = finalWorld M (ws i).place := ite_eq_right hn
      rw [e]
      exact (final _ ((possible_flat hx (hp i)).resolve_left hn)).symm
  have before_old (i j) (hij : i < j) : ws i ∈ M.history.val := by
    have hiN := HBB4.past_mem (hp j) (hc i j hij)
    apply Classical.byContradiction
    intro hn
    have ht := hx.new_time (ws i) hiN hn
    rcases possible_flat hx (hp j) with hj | hj
    · exact hn (HBB4.past_mem (M := M) hj (hc i j hij))
    · apply hr i j hij
      unfold correlationRow
      rw [eval N hN (ws i), eval N hN (ws j), ht, hj, hseq]
  apply le_maxDepth
  refine ⟨fun i => proj (ws i), fun i => pp (ws i), ?_, ?_⟩
  · intro i j hij
    have hi := before_old i j hij
    have hpi : proj (ws i) = ws i := ite_eq_left (M.time_le_of_mem hi)
    change proj (ws i) ≪ proj (ws j)
    rw [hpi]
    by_cases hj : (ws j).time ⪯ M.history.val
    · have e : proj (ws j) = ws j := ite_eq_left hj
      rw [e]
      exact hc i j hij
    · have e : proj (ws j) = finalWorld M (ws j).place := ite_eq_right hj
      rw [e]
      exact hi
  · intro i j hij heq
    apply hr i j hij
    unfold correlationRow at heq ⊢
    rw [← rows i, ← rows j]
    exact heq

/-- The standard budgeted environment survives a full-history layer. -/
theorem env_flat (F : Set P → S.Value → S.Value → Prop)
    {M N : Model S P} (hT : N.learner = M.learner)
    (hM : corrOf σ.toBase M = correlation F)
    (hN : corrOf σ.toBase N = correlation F)
    (hx : FlatExtension M.history N.history) (he : HBB4.Env σ M) :
    HBB4.Env σ N := by
  have eval (K : Model S P) (hK : corrOf σ.toBase K = correlation F)
      (w : World P S.EventType) :
      Correlated K σ.correlationSymb w =
        F (fun p => isSequential (Event := S.EventType) p w.time) := by
    funext b c
    change corrOf σ.toBase K w.place w.time b c = _
    rw [hK]
    rfl
  have hseq : (fun p => isSequential (Event := S.EventType) p N.history.val) =
      (fun p => isSequential (Event := S.EventType) p M.history.val) := by
    funext p
    exact propext (hx.sequential p)
  have same (w : World P S.EventType) :
      Correlated N σ.correlationSymb w = Correlated M σ.correlationSymb w := by
    rw [eval N hN, eval M hM]
  have final (w : World P S.EventType) (ht : w.time = N.history.val) :
      Correlated N σ.correlationSymb w =
        Correlated M σ.correlationSymb (finalWorld M w.place) := by
    rw [eval N hN, eval M hM, ht]
    change F _ = F _
    rw [hseq]
    rfl
  have mono : CausalMonotonicity N σ := by
    intro w hw a b hab u hu
    rcases possible_flat hx hw with hw | hw
    · rw [same] at hab ⊢
      exact he.2 hw hab hu
    · rw [final w hw] at hab
      rw [same]
      have huN : u ∈ N.history.val := hw ▸ hu
      by_cases huM : u ∈ M.history.val
      · exact he.2 (PreHistory.happensBeforeEq_refl _) hab huM
      · have ht := hx.new_time u huN huM
        rw [eval M hM u, ht]
        rw [eval M hM (finalWorld M w.place)] at hab
        exact hab
  refine ⟨{
    depthBound_dominates := fun a =>
      Nat.le_trans (maxDepth_flat F hM hN hx a) (he.1.depthBound_dominates a),
    correlationSeq := ?_,
    correlationSymm := ?_,
    correlationTrans := ?_,
    correlationPast := fun {_} hw {_ _} hab {_} hu _ => mono hw hab hu }, mono⟩
  · intro w hw a b hab
    apply (sat_diamond_pair_iff N w a b Formula.seq).mpr
    intro Q hQ R hR
    rw [hT] at hQ hR
    rcases possible_flat hx hw with hw | hw
    · rw [same] at hab
      obtain ⟨p, hp, hs⟩ := (sat_diamond_pair_iff M w a b Formula.seq).mp
        (he.1.correlationSeq hw hab) Q hQ R hR
      exact ⟨p, hp, hs⟩
    · rw [final w hw] at hab
      obtain ⟨p, hp, hs⟩ := (sat_diamond_pair_iff M (finalWorld M w.place) a b Formula.seq).mp
        (he.1.correlationSeq (PreHistory.happensBeforeEq_refl _) hab) Q hQ R hR
      exact ⟨p, hp, hw ▸ (hx.sequential p).mpr hs⟩
  · intro w hw a b hab
    rcases possible_flat hx hw with hw | hw
    · rw [same] at hab ⊢
      exact he.1.correlationSymm hw hab
    · rw [final w hw] at hab ⊢
      exact he.1.correlationSymm (PreHistory.happensBeforeEq_refl _) hab
  · intro w hw a b c hab hbc
    rcases possible_flat hx hw with hw | hw
    · rw [same] at hab hbc ⊢
      exact he.1.correlationTrans hw hab hbc
    · rw [final w hw] at hab hbc ⊢
      exact he.1.correlationTrans (PreHistory.happensBeforeEq_refl _) hab hbc

/-- One standard model makes every globally sequential history admissible. -/
theorem env_honest (F : Set P → S.Value → S.Value → Prop)
    {M₀ M : Model S P} (hT : M.learner = M₀.learner)
    (hκ₀ : corrOf σ.toBase M₀ = correlation F)
    (hκ : corrOf σ.toBase M = correlation F) (he : HBB4.Env σ M₀)
    (hs : ∀ p, isSequential (Event := S.EventType) p M.history.val) :
    HBB4.Env σ M := by
  let q : P := Classical.ofNonempty
  let e : World P S.EventType := (q, †, .mk [])
  have hp₀ : e.time ⪯ M₀.history.val := GlobalCausalEnvironment.empty_possible M₀
  have row (w : World P S.EventType) (hw : w.time ⪯ M.history.val) :
      Correlated M σ.correlationSymb w = Correlated M₀ σ.correlationSymb e := by
    have heq : (fun p => isSequential (Event := S.EventType) p w.time) =
        (fun p => isSequential (Event := S.EventType) p (.mk [] : PreHistory P S.EventType)) := by
      funext p
      apply propext
      exact ⟨fun _ => isSequential_of_absent (fun _ ht => nomatch ht),
        fun _ => isSequential_of_possible hw (hs p)⟩
    funext a b
    change corrOf σ.toBase M w.place w.time a b = corrOf σ.toBase M₀ q (.mk []) a b
    rw [hκ, hκ₀]
    change F _ a b = F _ a b
    rw [heq]
  have mono : CausalMonotonicity M σ := by
    intro w hw a b hc u hu
    rw [row w hw] at hc
    rw [row u (predecessor_possible hw hu)]
    exact hc
  refine ⟨⟨?_, ?_, ?_, ?_, fun {_} hw {_ _} hc {_} hu _ => mono hw hc hu⟩, mono⟩
  · intro a
    by_cases hz : maxDepth M (Correlated M σ.correlationSymb) a = 0
    · rw [hz]; exact Nat.zero_le _
    · have hn : 0 < maxDepth M (Correlated M σ.correlationSymb) a := by omega
      obtain ⟨ws, hp, _, hr⟩ := maxDepth_attained M (Correlated M σ.correlationSymb) a
      let i : Fin (maxDepth M (Correlated M σ.correlationSymb) a + 1) := ⟨0, by omega⟩
      let j : Fin (maxDepth M (Correlated M σ.correlationSymb) a + 1) := ⟨1, by omega⟩
      exact False.elim (hr i j (by show 0 < 1; omega) (by
        unfold correlationRow
        rw [row (ws i) (hp i), row (ws j) (hp j)]))
  · intro w hw a b hc
    rw [row w hw] at hc
    have henv := he.1.correlationSeq hp₀ hc
    apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
    intro Q hQ R hR
    rw [hT] at hQ hR
    obtain ⟨p, hp, _⟩ := (sat_diamond_pair_iff M₀ e a b Formula.seq).mp henv Q hQ R hR
    exact ⟨p, hp, isSequential_of_possible hw (hs p)⟩
  · intro w hw a b hc
    rw [row w hw] at hc ⊢
    exact he.1.correlationSymm hp₀ hc
  · intro w hw a b c hab hbc
    rw [row w hw] at hab hbc ⊢
    exact he.1.correlationTrans hp₀ hab hbc

end ModalDistribution.LowerBound.Exposure
