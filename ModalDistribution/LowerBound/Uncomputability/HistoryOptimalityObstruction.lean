import ModalDistribution.LowerBound.Clocks.MatchingClockStability
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # A bounded-computation trigger on finite histories

The parameter `R n` can be the decidable assertion that a specified machine
halts at step `n`. All correlation queries inspect finitely many worlds and
bounded computations. The threshold argument uses a null-only auxiliary
history, whose depth can be arbitrarily large without enlarging the measured
delivery cone.
-/
namespace ModalDistribution.LowerBound.HistoryOptimalityObstruction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open scoped Formula PreHistory
open HidingClock (Shallow HasPlace)

variable {S : Signature} {P : Type}

/-- A finite simulation witness bounded by the depth of an actual world. -/
def Evidence (R : Nat → Prop) (h : PreHistory P S.EventType) : Prop :=
  ∃ t ∈ h, ∃ n, n ≤ worldDepth t ∧ R n

theorem evidence_mono (R : Nat → Prop) {h k : PreHistory P S.EventType}
    (sub : h ⊆ k) (he : Evidence R h) : Evidence R k := by
  obtain ⟨t,ht,n,hn,hr⟩ := he
  exact ⟨t,sub t ht,n,hn,hr⟩

def gate (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (h : PreHistory P S.EventType) : Prop :=
  isSequential (Event := S.EventType) x h ∨
    (Shallow σ N L h ∧ HasPlace z h ∧ Evidence R h)

/-- The gate holds here and recursively at every tuple's strict past. -/
noncomputable def K (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P) :
    PreHistory P S.EventType → Prop :=
  PreHistory.happensBefore_wellFounded.fix
    (fun h rec => gate R σ N L x z h ∧
      ∀ h' : PreHistory P S.EventType, ∀ hb : h' ≺− h, rec h' hb)

theorem K_unfold (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (h : PreHistory P S.EventType) :
    K R σ N L x z h ↔ gate R σ N L x z h ∧
      ∀ h' : PreHistory P S.EventType, h' ≺− h → K R σ N L x z h' := by
  classical
  unfold K
  simpa using
    (PreHistory.happensBefore_wellFounded.fix_eq
      (fun h rec => gate R σ N L x z h ∧
        ∀ h' : PreHistory P S.EventType, ∀ hb : h' ≺− h, rec h' hb) h)

/-- The equivalent tuple-by-tuple form of the recursive clause. -/
theorem K_iff (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (h : PreHistory P S.EventType) :
    K R σ N L x z h ↔ gate R σ N L x z h ∧
      ∀ t : World P S.EventType, t ∈ h → K R σ N L x z t.time := by
  rw [K_unfold R]
  constructor
  · rintro ⟨hg, hh⟩
    refine ⟨hg, fun t ht => hh t.time ?_⟩
    exact History.happensBefore_of_mem ht
  · rintro ⟨hg, hh⟩
    refine ⟨hg, ?_⟩
    rintro h' ⟨p, e, ht⟩
    exact hh (p, e, h') ht

theorem k_desc (R : Nat → Prop) {σ : ProtocolSignature S} {N : Nat} {L : S.Value} {x z : P}
    {h : PreHistory P S.EventType} (hk : K R σ N L x z h)
    {t : World P S.EventType} (ht : t ∈ h) : K R σ N L x z t.time :=
  ((K_iff R σ N L x z h).mp hk).2 t ht

/-- Sequentiality implies `K R` at hereditary histories. Heredity is necessary:
sequentiality of an arbitrary nontransitive prehistory need not restrict to a
tuple's stored past. -/
theorem k_of_sequential (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    {h : PreHistory P S.EventType} (hh : isHereditarilyTransitive h)
    (hs : isSequential (Event := S.EventType) x h) : K R σ N L x z h := by
  have go : ∀ h : PreHistory P S.EventType, isHereditarilyTransitive h →
      isSequential (Event := S.EventType) x h → K R σ N L x z h := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh hs
    apply (K_unfold R σ N L x z h).mpr
    refine ⟨Or.inl hs, ?_⟩
    intro h' hb
    apply ih h' hb (hh.desc hb)
    have hsub : h' ⊆ h := hh.trans h' hb
    intro t u ht hu htp hup
    exact hs t u (hsub t ht) (hsub u hu) htp hup
  exact go h hh hs

theorem k_of_no_x (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    {h : PreHistory P S.EventType} (hh : isHereditarilyTransitive h)
    (hx : ∀ t : World P S.EventType, t ∈ h → t.place ≠ x) : K R σ N L x z h := by
  apply k_of_sequential R σ N L x z hh
  intro t u ht _ htp _
  exact False.elim (hx t ht htp)

theorem k_iff_sequential_of_not_shallow (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat)
    (L : S.Value) (x z : P) {h : PreHistory P S.EventType}
    (hh : isHereditarilyTransitive h) (hn : ¬ Shallow σ N L h) :
    K R σ N L x z h ↔ isSequential (Event := S.EventType) x h := by
  constructor
  · intro hk
    rcases ((K_unfold R σ N L x z h).mp hk).1 with hs | ⟨hsh, _⟩
    · exact hs
    · exact False.elim (hn hsh)
  · exact k_of_sequential R σ N L x z hh

theorem k_iff_sequential_of_no_z (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat)
    (L : S.Value) (x z : P) {h : PreHistory P S.EventType}
    (hh : isHereditarilyTransitive h) (hn : ¬ HasPlace z h) :
    K R σ N L x z h ↔ isSequential (Event := S.EventType) x h := by
  constructor
  · intro hk
    rcases ((K_unfold R σ N L x z h).mp hk).1 with hs | ⟨_, hz, _⟩
    · exact hs
    · exact False.elim (hn hz)
  · exact k_of_sequential R σ N L x z hh

theorem not_k_of_no_z (R : Nat → Prop) {σ : ProtocolSignature S} {N : Nat} {L : S.Value} {x z : P}
    {h : PreHistory P S.EventType}
    (hs : ¬ isSequential (Event := S.EventType) x h) (hz : ¬ HasPlace z h) :
    ¬ K R σ N L x z h := by
  intro hk
  rcases ((K_unfold R σ N L x z h).mp hk).1 with h | ⟨_, h, _⟩
  · exact hs h
  · exact hz h

/-- A shallow delivery and one new actor tuple activate `K R` whenever every
actual tuple's past still satisfies it. -/
theorem k_of_activation (R : Nat → Prop) {σ : ProtocolSignature S} {N : Nat} {L : S.Value} {x z : P}
    {h : PreHistory P S.EventType} (hd : Shallow σ N L h) (hz : HasPlace z h) (hev : Evidence R h)
    (hpast : ∀ t : World P S.EventType, t ∈ h → K R σ N L x z t.time) :
    K R σ N L x z h :=
  (K_iff R σ N L x z h).mpr ⟨Or.inr ⟨hd, hz, hev⟩, hpast⟩

theorem activation_of_x_free_pasts (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat)
    (L : S.Value) (x z : P) (H : History P S.EventType)
    (hd : Shallow σ N L H.val) (hz : HasPlace z H.val) (hev : Evidence R H.val)
    (hpast : ∀ t ∈ H.val, ∀ u : World P S.EventType, u ≪ t → u.place ≠ x) :
    K R σ N L x z H.val := by
  apply k_of_activation R hd hz hev
  intro t ht
  exact k_of_no_x R σ N L x z
    (H.hered.desc (History.happensBefore_of_mem ht)) (hpast t ht)

/-- Learner `L` is always self-correlated; learner `O` is self-correlated
exactly when `K R` holds. No distinct learners correlate. -/
def correlation (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L O : S.Value) (x z : P) :
    Correlation S P := fun _ h a b =>
  (a = L ∧ b = L) ∨ (a = O ∧ b = O ∧ K R σ N L x z h)

theorem correlation_ll (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z p : P) (h : PreHistory P S.EventType) :
    correlation R σ N L O x z p h L L := Or.inl ⟨rfl, rfl⟩

theorem correlation_oo (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) {L O : S.Value}
    (hLO : L ≠ O) (x z p : P) (h : PreHistory P S.EventType) :
    correlation R σ N L O x z p h O O ↔ K R σ N L x z h := by
  constructor
  · rintro (⟨ho, _⟩ | ⟨_, _, hk⟩)
    · exact False.elim (hLO ho.symm)
    · exact hk
  · exact fun hk => Or.inr ⟨rfl, rfl, hk⟩

variable [Nonempty P]

theorem correlated_iff (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z : P) {M : Model S P} (hκ : corrOf σ M = correlation R σ N L O x z)
    (w : World P S.EventType) (a b : S.Value) :
    Correlated M σ.correlationSymb w a b ↔
      (a = L ∧ b = L) ∨ (a = O ∧ b = O ∧ K R σ N L x z w.time) := by
  change corrOf σ M w.place w.time a b ↔ _
  rw [hκ]
  rfl

/-- The diagonal clock is causally monotone on every model interpreting it. -/
theorem causallyMonotone (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z : P) : CausallyMonotone σ (correlation R σ N L O x z) := by
  intro M hκ w _ a b hc u hu
  rw [correlated_iff R σ N L O x z hκ] at hc ⊢
  rcases hc with h | ⟨ha, hb, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨ha, hb, k_desc R hk hu⟩

/-- Symmetry and transitivity hold at every history, not merely on the
environment-valid executions. -/
theorem coherent (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L O : S.Value) (x z : P)
    {M : Model S P} (hκ : corrOf σ M = correlation R σ N L O x z) : Coherent σ M := by
  have hm : ModalDistribution.Examples.ThyHBB4.CausalMonotonicity M σ :=
    causallyMonotone R σ N L O x z M hκ
  refine ⟨?_, ?_, ?_, hm⟩
  · intro w _ a b hc
    rw [correlated_iff R σ N L O x z hκ] at hc ⊢
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb, hk⟩
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr ⟨hb, ha, hk⟩
  · intro w _ a b c hab hbc
    have heq : a = b := by
      rw [correlated_iff R σ N L O x z hκ] at hab
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb, _⟩
      · exact ha.trans hb.symm
      · exact ha.trans hb.symm
    subst b
    exact hbc
  · intro w hw a b hc u hu _
    exact hm hw hc hu

theorem row_eq_of_k_iff (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z : P) {M : Model S P} (hκ : corrOf σ M = correlation R σ N L O x z)
    {w u : World P S.EventType}
    (hk : K R σ N L x z w.time ↔ K R σ N L x z u.time) (a : S.Value) :
    correlationRow (Correlated M σ.correlationSymb) a w =
      correlationRow (Correlated M σ.correlationSymb) a u := by
  funext b
  apply propext
  change Correlated M σ.correlationSymb w a b ↔ Correlated M σ.correlationSymb u a b
  rw [correlated_iff R σ N L O x z hκ, correlated_iff R σ N L O x z hκ, hk]

/-- There are only two possible row states for any learner, so every model
interpreting this correlation R has realized depth at most one. -/
theorem depthLE_one (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat) (L O : S.Value) (x z : P)
    {M : Model S P} (hκ : corrOf σ M = correlation R σ N L O x z) : DepthLE σ M 1 := by
  intro a
  have hc := maxDepth_attained M (Correlated M σ.correlationSymb) a
  generalize maxDepth M (Correlated M σ.correlationSymb) a = n at hc ⊢
  obtain ⟨ws, _, _, hrows⟩ := hc
  by_cases hn : n ≤ 1
  · exact hn
  · have hn2 : 2 < n + 1 := by omega
    let i : Fin (n + 1) := ⟨0, by omega⟩
    let j : Fin (n + 1) := ⟨1, by omega⟩
    let k : Fin (n + 1) := ⟨2, hn2⟩
    have neq01 := hrows i j (by change 0 < 1; omega)
    have neq02 := hrows i k (by change 0 < 2; omega)
    have neq12 := hrows j k (by change 1 < 2; omega)
    have eqRows : ∀ (s t : Fin (n + 1)),
        (K R σ N L x z (ws s).time ↔ K R σ N L x z (ws t).time) →
        correlationRow (Correlated M σ.correlationSymb) a (ws s) =
          correlationRow (Correlated M σ.correlationSymb) a (ws t) :=
      fun s t hk => row_eq_of_k_iff R σ N L O x z hκ hk a
    by_cases hi : K R σ N L x z (ws i).time
    · by_cases hj : K R σ N L x z (ws j).time
      · exact False.elim (neq01 (eqRows i j ⟨fun _ => hj, fun _ => hi⟩))
      · by_cases hk : K R σ N L x z (ws k).time
        · exact False.elim (neq02 (eqRows i k ⟨fun _ => hk, fun _ => hi⟩))
        · exact False.elim (neq12 (eqRows j k
            ⟨fun h => False.elim (hj h), fun h => False.elim (hk h)⟩))
    · by_cases hj : K R σ N L x z (ws j).time
      · by_cases hk : K R σ N L x z (ws k).time
        · exact False.elim (neq12 (eqRows j k ⟨fun _ => hk, fun _ => hj⟩))
        · exact False.elim (neq02 (eqRows i k
            ⟨fun h => False.elim (hi h), fun h => False.elim (hk h)⟩))
      · exact False.elim (neq01 (eqRows i j
          ⟨fun h => False.elim (hi h), fun h => False.elim (hj h)⟩))

/-- In an honest good-case history the clock has not lost its optional row.
The realized depth is then zero, even when the advertised budget is larger. -/
theorem depthLE_zero_of_sequential (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat)
    (L O : S.Value) (x z : P) {M : Model S P}
    (hκ : corrOf σ M = correlation R σ N L O x z)
    (hseq : isSequential (Event := S.EventType) x M.history.val) :
    DepthLE σ M 0 := by
  have hk : ∀ w : World P S.EventType, w.time ⪯ M.history.val → K R σ N L x z w.time := by
    intro w hw
    have hh : isHereditarilyTransitive w.time := by
      rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with ht | ht
      · exact M.history.hered.desc ht
      · rw [ht]
        exact M.history.hered
    have hsub : w.time ⊆ M.history.val :=
      PreHistory.subset_of_happensBeforeEq
        (fun _ ht => History.subset_of_happensBefore ht) hw
    apply k_of_sequential R σ N L x z hh
    intro t u ht hu htx hux
    exact hseq t u (hsub t ht) (hsub u hu) htx hux
  intro a
  have hc := maxDepth_attained M (Correlated M σ.correlationSymb) a
  generalize maxDepth M (Correlated M σ.correlationSymb) a = n at hc ⊢
  obtain ⟨ws, hp, _, hrows⟩ := hc
  by_cases hn : n = 0
  · omega
  · let i : Fin (n + 1) := ⟨0, by omega⟩
    let j : Fin (n + 1) := ⟨1, by omega⟩
    have hi := hk (ws i) (hp i)
    have hj := hk (ws j) (hp j)
    have he := row_eq_of_k_iff R σ N L O x z hκ ⟨fun _ => hj, fun _ => hi⟩ a
    exact False.elim (hrows i j (by change 0 < 1; omega) he)

omit [Nonempty P] in
theorem k_layer_iff (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat)
    (L : S.Value) (x z : P) (H : History P S.EventType) (ps : List P) :
    K R σ N L x z (ObservationClosure.layer H ps).val ↔ K R σ N L x z H.val := by
  constructor
  · intro hk
    cases ps with
    | nil =>
      have same : (ObservationClosure.layer H []).val = H.val := by
        cases H with | mk h hh => cases h; rfl
      rwa [same] at hk
    | cons p ps =>
      exact k_desc R hk (ObservationClosure.tick_mem (show p ∈ p :: ps from List.mem_cons_self))
  · intro hk
    apply (K_iff ..).mpr
    refine ⟨?_,?_⟩
    · rcases ((K_iff ..).mp hk).1 with hs | ⟨⟨d,hd,hn,v,he⟩,⟨t,ht,hz⟩,hev⟩
      · exact Or.inl (ObservationClosure.sequential_layer_iff.mpr hs)
      · exact Or.inr ⟨⟨d,ObservationClosure.subset_layer H ps d hd,hn,v,he⟩,
          ⟨t,ObservationClosure.subset_layer H ps t ht,hz⟩,
          evidence_mono R (ObservationClosure.subset_layer H ps) hev⟩
    · intro t ht
      rcases ObservationClosure.mem_layer.mp ht with ⟨p,_,rfl⟩ | hold
      · exact hk
      · exact k_desc R hk hold

omit [Nonempty P] in
/-- Without a computation witness, relabeling cannot affect the recursive gate. -/
theorem k_relabel_of_none (R : Nat → Prop) (none : ∀ n, ¬ R n)
    (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (f : MaybeEvent S.EventType → MaybeEvent S.EventType) (inj : Function.Injective f)
    (h : PreHistory P S.EventType) :
    K R σ N L x z (HistoryRelabel.history f h) ↔ K R σ N L x z h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  have noEvidence (k : PreHistory P S.EventType) : ¬ Evidence R k := by
    rintro ⟨_,_,n,_,hr⟩
    exact none n hr
  have gateEq : gate R σ N L x z (HistoryRelabel.history f h) ↔ gate R σ N L x z h := by
    simp only [gate,noEvidence,and_false,or_false]
    exact HistoryRelabel.sequential_iff f inj h x
  rw [K_iff R σ N L x z (HistoryRelabel.history f h),K_iff R σ N L x z h]
  refine and_congr gateEq ⟨?_,?_⟩
  · intro all t ht
    have hrec := ih t.time (History.happensBefore_of_mem ht)
    exact hrec.mp (all (HistoryRelabel.world f t) (HistoryRelabel.mem_map f ht))
  · intro all u hu
    obtain ⟨t,ht,rfl⟩ := (HistoryRelabel.mem_iff f h u).mp hu
    exact (ih t.time (History.happensBefore_of_mem ht)).mpr (all t ht)

theorem envOK_of_no_z (R : Nat → Prop) (σ : ProtocolSignature S) (N : Nat)
    (L O : S.Value) (hLO : L ≠ O) (x z : P) (Q : Set P) (hQ : ∃ p, p ∈ Q)
    {M : Model S P} (hT : M.learner = HidingClockExclusion.topology Q hQ O x)
    (hκ : corrOf σ M = correlation R σ N L O x z)
    (hseq : ∀ p ∈ Q, isSequential (Event := S.EventType) p M.history.val)
    (hnoz : ∀ t ∈ M.history.val, t.place ≠ z) : EnvOK σ M := by
  classical
  intro w hw a b hc
  have hsub : w.time ⊆ M.history.val :=
    PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh) hw
  rw [correlated_iff R σ N L O x z hκ] at hc
  rcases hc with ⟨ha, hb⟩ | ⟨ha, hb, hk⟩
  · subst a
    subst b
    obtain ⟨p, hp⟩ := hQ
    have hs := Params.isSequential_mono hsub (hseq p hp)
    change Sat.check M (fun q => isSequential (Event := S.EventType) q w.time) [L,L] Set.univ
    intro U hU V hV
    have hU' : ∀ p ∈ Q, p ∈ U := by
      simp [hT, HidingClockExclusion.topology, hLO, HidingClockExclusion.principal] at hU; exact hU
    have hV' : ∀ p ∈ Q, p ∈ V := by
      simp [hT, HidingClockExclusion.topology, hLO, HidingClockExclusion.principal] at hV; exact hV
    exact ⟨p, ⟨⟨trivial, hU' p hp⟩, hV' p hp⟩, hs⟩
  · subst a
    subst b
    have hs : isSequential (Event := S.EventType) x w.time := by
      rcases ((K_iff R σ N L x z w.time).mp hk).1 with hs | ⟨_, hz, _⟩
      · exact hs
      · obtain ⟨t, ht, htz⟩ := hz
        exact (hnoz t (hsub t ht) htz).elim
    change Sat.check M (fun q => isSequential (Event := S.EventType) q w.time) [O,O] Set.univ
    intro U hU V hV
    have hU' : x ∈ U := by
      have : ∀ p, p = x → p ∈ U := by
        rw [hT] at hU
        simp only [HidingClockExclusion.topology] at hU
        exact hU
      exact this x rfl
    have hV' : x ∈ V := by
      have : ∀ p, p = x → p ∈ V := by
        rw [hT] at hV
        simp only [HidingClockExclusion.topology] at hV
        exact hV
      exact this x rfl
    exact ⟨x, ⟨⟨trivial, hU'⟩, hV'⟩, hs⟩

end ModalDistribution.LowerBound.HistoryOptimalityObstruction

namespace ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open scoped Formula PreHistory
open HidingClock (Shallow HasPlace)
open HBB4

open ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)

abbrev Sig := signature (Fin 2)
abbrev P := Fin 5
abbrev σ := (symbols (V := Fin 2) 1).toBase

def Q : Set P := fun p => p = 0 ∨ p = 1

theorem Q_nonempty : ∃ p, p ∈ Q := ⟨0,Or.inl rfl⟩

noncomputable def T : Topology Sig P :=
  HidingClockExclusion.topology Q Q_nonempty (1 : Fin 2) (2 : P)

def κ (R : Nat → Prop) : Correlation Sig P :=
  correlation R σ 5 (0 : Fin 2) (1 : Fin 2) (2 : P) (3 : P)

noncomputable def base (a : Fin 2) : Set P := if a = 1 then fun p => p = 2 else Q

theorem principal (a : Fin 2) (U : Set P) : U ∈ (T a).quorums ↔ base a ⊆ U := by
  classical
  simp only [T,HidingClockExclusion.topology,base]
  split <;> split <;> first | rfl | contradiction

theorem coherent (R : Nat → Prop) {M : Model Sig P} (hκ : corrOf σ M = κ R) :
    Coherent σ M := HistoryOptimalityObstruction.coherent R σ 5 (0 : Fin 2) (1 : Fin 2) (2 : P) (3 : P) hκ

theorem depth_one (R : Nat → Prop) {M : Model Sig P} (hκ : corrOf σ M = κ R) :
    DepthLE σ M 1 := HistoryOptimalityObstruction.depthLE_one R σ 5 (0 : Fin 2) (1 : Fin 2) (2 : P) (3 : P) hκ

theorem tickInvariant (R : Nat → Prop) : HBB4.Local.Hiding.TickInvariant (κ R) := by
  intro p H ps
  funext a b
  apply propext
  unfold κ correlation
  rw [propext (k_layer_iff R σ 5 (0 : Fin 2) (2 : P) (3 : P) H ps)]

theorem main_witness (R : Nat → Prop) {M : Model Sig P} (he : Env (symbols 1) M)
    (hT : M.learner = T) (hκ : corrOf σ M = κ R) :
    ∃ q ∈ Q, isSequential (Event := Sig.EventType) q M.history.val := by
  have hc : Correlated M (symbols 1).correlationSymb (finalWorld M (0 : P))
      (0 : Fin 2) (0 : Fin 2) := by
    change corrOf σ M _ _ _ _
    rw [hκ]
    exact Or.inl ⟨rfl,rfl⟩
  have hQ : Q ∈ (M.learner (0 : Fin 2)).quorums := by
    rw [hT]
    exact (principal 0 Q).mpr (fun _ hp => hp)
  obtain ⟨q,hq,hs⟩ := (sat_diamond_pair_iff M (finalWorld M (0 : P))
    (0 : Fin 2) (0 : Fin 2) Formula.seq).mp
      (he.1.correlationSeq (PreHistory.happensBeforeEq_refl _) hc) Q hQ Q hQ
  exact ⟨q,hq.1,hs⟩

theorem environment (R : Nat → Prop) {M : Model Sig P}
    (hb : BackwardRules M (symbols 1)) (hT : M.learner = T)
    (hκ : corrOf σ M = κ R)
    (hmain : ∃ q ∈ Q, isSequential (Event := Sig.EventType) q M.history.val) :
    Env (symbols 1) M := by
  have hco := coherent R hκ
  refine ⟨⟨depth_one R hκ,?_,hco.symm,hco.trans,hco.past⟩,hco.mono⟩
  intro w hw a b hab
  have hab' : κ R w.place w.time a b := by
    change corrOf σ M w.place w.time a b at hab
    rwa [hκ] at hab
  have hsub : w.time ⊆ M.history.val := PreHistory.subset_of_happensBeforeEq
    (fun _ hh => History.subset_of_happensBefore hh) hw
  change Sat.check M (fun p => isSequential (Event := Sig.EventType) p w.time) [a,b] Set.univ
  intro U hU W hW
  rw [hT] at hU hW
  rcases hab' with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hK⟩
  · obtain ⟨q,hq,hs⟩ := hmain
    exact ⟨q,⟨⟨trivial,(principal 0 U).mp hU hq⟩,
      (principal 0 W).mp hW hq⟩,Params.isSequential_mono hsub hs⟩
  · have hn : ¬ Shallow σ 5 (0 : Fin 2) w.time := by
      rintro ⟨d,hd,hdepth,v,hE⟩
      have hdM := hsub d hd
      have hge := BudgetDepth.slow_delivery_depth hb (M.time_le_of_mem hdM)
        (ofEvent_iff.mpr ⟨hE,hdM⟩)
      change 5 ≤ worldDepth d at hge
      omega
    have hh : isHereditarilyTransitive w.time := by
      rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with h | h
      · exact M.history.hered.desc h
      · rw [h]; exact M.history.hered
    have hs := (k_iff_sequential_of_not_shallow R σ 5 (0 : Fin 2) (2 : P) (3 : P) hh hn).mp hK
    exact ⟨(2 : P),⟨⟨trivial,(principal 1 U).mp hU rfl⟩,
      (principal 1 W).mp hW rfl⟩,hs⟩

theorem stable (R : Nat → Prop) : HBB4.Local.Hiding.EnvStable T (κ R) 1 := by
  intro M he hT hκ Live H hb keep
  obtain ⟨q,hq,hs⟩ := main_witness R he hT hκ
  exact environment R hb rfl (PaddedEcho.run_corr ..) ⟨q,hq,keep q hs⟩

theorem invariant_of_none (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.Invariant (κ R) := by
  intro p h
  funext a b
  apply propext
  unfold κ correlation
  rw [propext (k_relabel_of_none R none σ 5 (0 : Fin 2) (2 : P) (3 : P)
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode_injective h)]

theorem seed (R : Nat → Prop) :
    ∃ M, FrozenRecovery.Concrete.Environment T (κ R) 0 M := by
  let M := PaddedEcho.run T (κ R) ∅ emptyHist
  have hb : BackwardRules M (symbols 1) := by
    apply Stable.Construction.backward_of_local
    intro w hw
    exact (mem_emptyHist w hw).elim
  refine ⟨M,environment R hb rfl (PaddedEcho.run_corr ..) ⟨0,Or.inl rfl,?_⟩,
    rfl,PaddedEcho.run_corr ..⟩
  intro t u ht _ _ _
  exact (mem_emptyHist t ht).elim

theorem upper_of_none (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    TopologyDepth.Synthesis.Realizable (FrozenRecovery.Concrete.Environment T (κ R) 0)
      (TopologyDepth.Synthesis.Within (T := T) 4) := by
  have allFin (k : Nat) (p : Fin k) : p ∈ List.finRange k := List.mem_ofFn.mpr ⟨p,rfl⟩
  obtain ⟨proto,correct,hide,env,net,good⟩ :=
    FrozenRecovery.Concrete.DeliveryInvariant.goodCaseProtocol T (κ R) 0
      (invariant_of_none R none) (stable R) (tickInvariant R)
      (List.finRange 5) (allFin 5) (List.finRange 2) (allFin 2) (seed R)
  refine ⟨proto,correct,hide,funext (fun M => propext (env M)),net,?_⟩
  intro x
  obtain ⟨p,hp,hn⟩ := x.other
  obtain ⟨M,hx,he,hf,_,_,hl,hh,hu,d,hd,hD,hplace,hcone,hhon,hafter,hdepth⟩ :=
    good x.learner x.value x.quorum x.quorum_ok p x.deliverer hp x.member hn
  exact ⟨M,hx,he,hf,hl,hh,hu,d,hd,hD,hplace,hcone,hhon,hafter,Nat.le_of_eq hdepth⟩

open Stable.Construction (append mem_append append_mem)

/-- Only auxiliary actor 4 appears in this null history. -/
def padding : Nat → History P Sig.EventType
  | 0 => emptyHist
  | n+1 => append (padding n) 4 †

theorem padding_labels (n : Nat) {t : World P Sig.EventType} (ht : t ∈ (padding n).val) :
    t.place = 4 ∧ t.event = † := by
  induction n with
  | zero => exact (mem_emptyHist t ht).elim
  | succ n ih =>
    rcases mem_append.mp ht with rfl | ht
    · exact ⟨rfl,rfl⟩
    · exact ih ht

theorem padding_height (n : Nat) : n+1 ≤ PreHistory.height (padding n).val := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hlt := PreHistory.height_lt_of_happensBefore
      (History.happensBefore_of_mem (append_mem (padding n) 4 († : MaybeEvent Sig.EventType)))
    change PreHistory.height (padding n).val < PreHistory.height (padding (n+1)).val at hlt
    omega

theorem padding_evidence (R : Nat → Prop) (n : Nat) (hit : R n) :
    Evidence R (padding (n+1)).val :=
  ⟨(4,†,(padding n).val),append_mem (padding n) 4 †,n,
    Nat.le_trans (Nat.le_succ n) (padding_height n),hit⟩

/-- A single successful bounded computation rules out every primary-quorum
honest delivery before depth five, for every hiding-completable protocol on
the exact standard environment. Auxiliary null worlds stay outside its cone. -/
theorem lower_bound (R : Nat → Prop) (hit : ∃ n, R n)
    (Proto : Protocol Sig P σ) (hide : Proto.HidingCompletion)
    (env : ∀ M, Proto.env M ↔ FrozenRecovery.Concrete.Environment T (κ R) 0 M)
    {M : Model Sig P} (hM : M ∈ Proto.executions)
    (hT : M.learner = T) (hκ : corrOf σ M = κ R)
    {d : World P Sig.EventType} (hd : d ∈ M.history.val) {v : Fin 2}
    (hdel : ⟪d⟫ ⊨[M] σ.deliver (0 : Fin 2) v)
    (honly : UsesOnly Q d) (hhon : HonestCone d) (hafter : AfterProposal σ d) :
    5 ≤ worldDepth d := by
  classical
  by_cases hdepth : 5 ≤ worldDepth d
  · exact hdepth
  have hshallow : worldDepth d < 5 := by omega
  obtain ⟨n,hn⟩ := hit
  let C := unionHist (coneHist M.history d hd) (padding (n+1))
  let a : World P Sig.EventType := (2, .some ⟨.propose,[(0 : Fin 2)]⟩, .mk [])
  let b : World P Sig.EventType := (2, .some ⟨.propose,[(1 : Fin 2)]⟩, .mk [])
  let H₁ := unionHist C (singleHist 2 (.some ⟨.propose,[(0 : Fin 2)]⟩))
  let H := unionHist H₁ (singleHist 2 (.some ⟨.propose,[(1 : Fin 2)]⟩))
  let F := HidingClockExclusion.model σ T (κ R) H
  have hmem (t : World P Sig.EventType) :
      t ∈ H.val ↔ t ∈ C.val ∨ t = a ∨ t = b := by
    simp only [H,H₁,mem_unionHist,mem_singleHist]
    exact or_assoc
  have hconeQ : ∀ t ∈ cone d, t.place ∈ Q := by
    intro t ht
    rcases mem_cone.mp ht with rfl | ht
    · exact honly.1
    · exact honly.2 t ht
  have Q_ne (p : P) (hp : p ∈ Q) : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 4 := by
    rcases hp with rfl | rfl <;> decide
  have hconeX : ∀ t ∈ cone d, t.place ≠ (2 : P) := fun t ht => (Q_ne _ (hconeQ t ht)).1
  have hconeZ : ∀ t ∈ cone d, t.place ≠ (3 : P) := fun t ht => (Q_ne _ (hconeQ t ht)).2.1
  have hCsource : ∀ t ∈ C.val, t.place ≠ (4 : P) → t ∈ cone d := by
    intro t ht h4
    rcases mem_unionHist.mp ht with hc | hp
    · exact hc
    · exact (h4 (padding_labels (n+1) hp).1).elim
  have hCcone : ∀ t ∈ cone d, t ∈ C.val := fun t ht => mem_unionHist.mpr (Or.inl ht)
  have hCX : ∀ t ∈ C.val, t.place ≠ (2 : P) := by
    intro t ht hx
    rcases mem_unionHist.mp ht with hc | hp
    · exact hconeX t hc hx
    · exact (by decide : (4 : P) ≠ 2) ((padding_labels (n+1) hp).1.symm.trans hx)
  have hCZ : ∀ t ∈ C.val, t.place ≠ (3 : P) := by
    intro t ht hz
    rcases mem_unionHist.mp ht with hc | hp
    · exact hconeZ t hc hz
    · exact (by decide : (4 : P) ≠ 3) ((padding_labels (n+1) hp).1.symm.trans hz)
  have hCexec : HidingClockExclusion.model σ T (κ R) C ∈ Proto.executions := by
    apply Proto.local_closure
    intro t ht E hE
    have hc : t ∈ cone d := by
      rcases mem_unionHist.mp ht with hc | hp
      · exact hc
      · have hh := (padding_labels (n+1) hp).2
        rw [hh] at hE
        cases hE
    refine ⟨M,hM,hT,hκ.trans (HidingClockExclusion.model_correlation σ T (κ R) C).symm,?_⟩
    rcases mem_cone.mp hc with rfl | htd
    · exact hd
    · exact M.history.time_subset hd t htd
  have hFexec : F ∈ Proto.executions :=
    HidingClockExclusion.add_proposal Proto T (κ R) H₁
      (HidingClockExclusion.add_proposal Proto T (κ R) C hCexec 2 (0 : Fin 2)) 2 (1 : Fin 2)
  have hFa : a ∈ F.history.val := (hmem a).mpr (Or.inr (Or.inl rfl))
  have hFb : b ∈ F.history.val := (hmem b).mpr (Or.inr (Or.inr rfl))
  have hFd : d ∈ F.history.val :=
    (hmem d).mpr (Or.inl (hCcone d (mem_cone.mpr (Or.inl rfl))))
  have hevidence : Evidence R F.history.val := by
    apply evidence_mono R (he := padding_evidence R n hn)
    intro t ht
    exact (hmem t).mpr (Or.inl (mem_unionHist.mpr (Or.inr ht)))
  have hnoz : ∀ t ∈ F.history.val, t.place ≠ (3 : P) := by
    intro t ht
    rcases (hmem t).mp ht with ht | rfl | rfl
    · exact hCZ t ht
    · decide
    · decide
  have hseqQ : ∀ p ∈ Q, isSequential (Event := Sig.EventType) p F.history.val := by
    intro p hp
    apply isSequential_of_events_in (H' := cone d) ?_ (hhon p)
    intro t ht htp
    rcases (hmem t).mp ht with ht | rfl | rfl
    · exact hCsource t ht (htp ▸ (Q_ne p hp).2.2)
    · exact ((Q_ne p hp).1 htp.symm).elim
    · exact ((Q_ne p hp).1 htp.symm).elim
  have hnotseq : ¬ isSequential (Event := Sig.EventType) (2 : P) F.history.val := by
    intro hs
    rcases hs a b hFa hFb rfl rfl with hab | hba | heq
    · exact List.not_mem_nil hab
    · exact List.not_mem_nil hba
    · have he : (⟨.propose,[(0 : Fin 2)]⟩ : Sig.EventType) = ⟨.propose,[(1 : Fin 2)]⟩ :=
        MaybeEvent.some.inj (congrArg World.event heq)
      have hargs := congrArg Signature.Event.args he
      exact (by decide : (0 : Fin 2) ≠ 1) (List.cons.inj hargs).1
  have hpastx : ∀ t ∈ F.history.val, ∀ u, u ≪ t → u.place ≠ (2 : P) := by
    intro t ht u hu
    rcases (hmem t).mp ht with ht | rfl | rfl
    · exact hCX u (C.time_subset ht u hu)
    · exact (List.not_mem_nil hu).elim
    · exact (List.not_mem_nil hu).elim
  have hFκ : corrOf σ F = κ R := HidingClockExclusion.model_correlation σ T (κ R) H
  have hFenv : Proto.env F := by
    apply (env F).mpr
    refine ⟨env_of_budget (symbols 1) (B := 1) (fun _ => Nat.le_refl _) F ?_
      (coherent R hFκ) (depth_one R hFκ),rfl,hFκ⟩
    exact envOK_of_no_z R σ 5 (0 : Fin 2) (1 : Fin 2) (by
      intro h; have hn : (0 : Nat) = 1 := congrArg Fin.val h; omega)
      (2 : P) (3 : P) Q Q_nonempty rfl hFκ hseqQ hnoz
  obtain ⟨s,hsd,hsother,value,hsprop⟩ :=
    HidingClockExclusion.other_proposer (M.time_le_of_mem hd) hafter
  have hscone : s ∈ cone d := mem_cone.mpr (Or.inr hsd)
  have hsQ := hconeQ s hscone
  have hsx := hconeX s hscone
  let Vis : Set (World P Sig.EventType) := fun t => t ≪ d
  have hseqz : isSequential (Event := Sig.EventType) (3 : P) F.history.val := by
    intro t u ht _ htz _
    exact (hnoz t ht htz).elim
  have hvisdown : ∀ t ∈ F.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis := by
    intro t _ htd u hut
    exact accessible_trans (M.time_le_of_mem hd) hut htd
  have hlivevis : ∀ t ∈ F.history.val, t.place = s.place ∨ t.place = (3 : P) → t ∈ Vis := by
    intro t ht htp
    rcases htp with htp | htz
    · rcases (hmem t).mp ht with ht | rfl | rfl
      · have hc := hCsource t ht (htp ▸ (Q_ne s.place hsQ).2.2)
        rcases mem_cone.mp hc with rfl | htd
        · exact (hsother htp.symm).elim
        · exact htd
      · exact (hsx htp.symm).elim
      · exact (hsx htp.symm).elim
    · exact (hnoz t ht htz).elim
  have hvisx : ∀ t ∈ Vis, t.place ≠ (2 : P) := fun t ht =>
    hconeX t (mem_cone.mpr (Or.inr ht))
  have hsingle : (fun p : P => p = 2) ∈ (F.learner (1 : Fin 2)).quorums :=
    (principal 1 _).mpr (fun _ hp => hp)
  have hsF : s ∈ F.history.val := (hmem s).mpr (Or.inl (hCcone s hscone))
  apply False.elim
  apply HidingClockExclusion.hiding_obstruction Proto hide
    (fun M he => ((env M).mp he).1.1.correlationSeq) F hFexec hFenv
    s.place 2 3 (1 : Fin 2) hsx (by decide) Vis (hseqQ s.place hsQ)
    hseqz hnotseq hvisdown hlivevis hvisx hpastx hsingle
    s hsF rfl ⟨.propose,[value]⟩ hsprop
  intro F' _ hκ' hsub hz hpast
  have hκF' : corrOf σ F' = κ R := hκ'.trans hFκ
  apply (correlated_iff R σ 5 (0 : Fin 2) (1 : Fin 2) (2 : P) (3 : P)
    hκF' (finalWorld F' 2) (1 : Fin 2) (1 : Fin 2)).mpr
  right
  refine ⟨rfl,rfl,k_of_activation R ?_ hz (evidence_mono R hsub hevidence) ?_⟩
  · exact ⟨d,hsub d hFd,hshallow,v,(ofEvent_iff.mp hdel).1⟩
  · intro t ht
    exact k_of_sequential R σ 5 (0 : Fin 2) (2 : P) (3 : P)
      (F'.history.time_hered ht) (hpast t ht)

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.lower_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_bound

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.upper_of_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_of_none

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.stable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stable

end ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite
