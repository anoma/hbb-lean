import ModalDistribution.LowerBound.FuseLowerBound.Histories

/-!
# A globally causal correlation sensitive to hiding

The recursive predicate `K` may hold at a new final history even when it failed
at an earlier phantom final history, provided no actual new tuple observes that
earlier whole history. It nevertheless persists to every actual predecessor.
The resulting diagonal correlation is globally coherent and has depth at most
one. This is the correlation used by the hiding-completion delay construction.
-/

namespace ModalDistribution.LowerBound.HidingClock

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4
open scoped Formula PreHistory

variable {S : Signature} {P : Type}

/-- A delivery for the designated learner below the prescribed causal depth. -/
def Shallow (σ : ProtocolSignature S) (N : Nat) (L : S.Value)
    (h : PreHistory P S.EventType) : Prop :=
  ∃ d ∈ h, worldDepth d < N ∧
    ∃ v : S.Value, d.event = .some ⟨σ.deliverSymb, [L, v]⟩

/-- There is an actual tuple, including a null tuple, at the indicated actor. -/
def HasPlace (z : P) (h : PreHistory P S.EventType) : Prop :=
  ∃ t ∈ h, t.place = z

def gate (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (h : PreHistory P S.EventType) : Prop :=
  isSequential (Event := S.EventType) x h ∨
    (Shallow σ N L h ∧ HasPlace z h)

/-- The gate holds here and recursively at every tuple's strict past. -/
noncomputable def K (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P) :
    PreHistory P S.EventType → Prop :=
  PreHistory.happensBefore_wellFounded.fix
    (fun h rec => gate σ N L x z h ∧
      ∀ h' : PreHistory P S.EventType, ∀ hb : h' ≺− h, rec h' hb)

theorem K_unfold (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (h : PreHistory P S.EventType) :
    K σ N L x z h ↔ gate σ N L x z h ∧
      ∀ h' : PreHistory P S.EventType, h' ≺− h → K σ N L x z h' := by
  classical
  unfold K
  simpa using
    (PreHistory.happensBefore_wellFounded.fix_eq
      (fun h rec => gate σ N L x z h ∧
        ∀ h' : PreHistory P S.EventType, ∀ hb : h' ≺− h, rec h' hb) h)

/-- The equivalent tuple-by-tuple form of the recursive clause. -/
theorem K_iff (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (h : PreHistory P S.EventType) :
    K σ N L x z h ↔ gate σ N L x z h ∧
      ∀ t : World P S.EventType, t ∈ h → K σ N L x z t.time := by
  rw [K_unfold]
  constructor
  · rintro ⟨hg, hh⟩
    refine ⟨hg, fun t ht => hh t.time ?_⟩
    exact History.happensBefore_of_mem ht
  · rintro ⟨hg, hh⟩
    refine ⟨hg, ?_⟩
    rintro h' ⟨p, e, ht⟩
    exact hh (p, e, h') ht

theorem k_desc {σ : ProtocolSignature S} {N : Nat} {L : S.Value} {x z : P}
    {h : PreHistory P S.EventType} (hk : K σ N L x z h)
    {t : World P S.EventType} (ht : t ∈ h) : K σ N L x z t.time :=
  ((K_iff σ N L x z h).mp hk).2 t ht

/-- Sequentiality implies `K` at hereditary histories. Heredity is necessary:
sequentiality of an arbitrary nontransitive prehistory need not restrict to a
tuple's stored past. -/
theorem k_of_sequential (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    {h : PreHistory P S.EventType} (hh : isHereditarilyTransitive h)
    (hs : isSequential (Event := S.EventType) x h) : K σ N L x z h := by
  have go : ∀ h : PreHistory P S.EventType, isHereditarilyTransitive h →
      isSequential (Event := S.EventType) x h → K σ N L x z h := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh hs
    apply (K_unfold σ N L x z h).mpr
    refine ⟨Or.inl hs, ?_⟩
    intro h' hb
    apply ih h' hb (hh.desc hb)
    have hsub : h' ⊆ h := hh.trans h' hb
    intro t u ht hu htp hup
    exact hs t u (hsub t ht) (hsub u hu) htp hup
  exact go h hh hs

theorem k_of_no_x (σ : ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    {h : PreHistory P S.EventType} (hh : isHereditarilyTransitive h)
    (hx : ∀ t : World P S.EventType, t ∈ h → t.place ≠ x) : K σ N L x z h := by
  apply k_of_sequential σ N L x z hh
  intro t u ht _ htp _
  exact False.elim (hx t ht htp)

theorem k_iff_sequential_of_not_shallow (σ : ProtocolSignature S) (N : Nat)
    (L : S.Value) (x z : P) {h : PreHistory P S.EventType}
    (hh : isHereditarilyTransitive h) (hn : ¬ Shallow σ N L h) :
    K σ N L x z h ↔ isSequential (Event := S.EventType) x h := by
  constructor
  · intro hk
    rcases ((K_unfold σ N L x z h).mp hk).1 with hs | ⟨hsh, _⟩
    · exact hs
    · exact False.elim (hn hsh)
  · exact k_of_sequential σ N L x z hh

theorem k_iff_sequential_of_no_z (σ : ProtocolSignature S) (N : Nat)
    (L : S.Value) (x z : P) {h : PreHistory P S.EventType}
    (hh : isHereditarilyTransitive h) (hn : ¬ HasPlace z h) :
    K σ N L x z h ↔ isSequential (Event := S.EventType) x h := by
  constructor
  · intro hk
    rcases ((K_unfold σ N L x z h).mp hk).1 with hs | ⟨_, hz⟩
    · exact hs
    · exact False.elim (hn hz)
  · exact k_of_sequential σ N L x z hh

theorem not_k_of_no_z {σ : ProtocolSignature S} {N : Nat} {L : S.Value} {x z : P}
    {h : PreHistory P S.EventType}
    (hs : ¬ isSequential (Event := S.EventType) x h) (hz : ¬ HasPlace z h) :
    ¬ K σ N L x z h := by
  intro hk
  rcases ((K_unfold σ N L x z h).mp hk).1 with h | ⟨_, h⟩
  · exact hs h
  · exact hz h

/-- A shallow delivery and one new actor tuple activate `K` whenever every
actual tuple's past still satisfies it. -/
theorem k_of_activation {σ : ProtocolSignature S} {N : Nat} {L : S.Value} {x z : P}
    {h : PreHistory P S.EventType} (hd : Shallow σ N L h) (hz : HasPlace z h)
    (hpast : ∀ t : World P S.EventType, t ∈ h → K σ N L x z t.time) :
    K σ N L x z h :=
  (K_iff σ N L x z h).mpr ⟨Or.inr ⟨hd, hz⟩, hpast⟩

theorem activation_of_x_free_pasts (σ : ProtocolSignature S) (N : Nat)
    (L : S.Value) (x z : P) (H : History P S.EventType)
    (hd : Shallow σ N L H.val) (hz : HasPlace z H.val)
    (hpast : ∀ t ∈ H.val, ∀ u : World P S.EventType, u ≪ t → u.place ≠ x) :
    K σ N L x z H.val := by
  apply k_of_activation hd hz
  intro t ht
  exact k_of_no_x σ N L x z
    (H.hered.desc (History.happensBefore_of_mem ht)) (hpast t ht)

/-- Learner `L` is always self-correlated; learner `O` is self-correlated
exactly when `K` holds. No distinct learners correlate. -/
def correlation (σ : ProtocolSignature S) (N : Nat) (L O : S.Value) (x z : P) :
    Correlation S P := fun _ h a b =>
  (a = L ∧ b = L) ∨ (a = O ∧ b = O ∧ K σ N L x z h)

theorem correlation_ll (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z p : P) (h : PreHistory P S.EventType) :
    correlation σ N L O x z p h L L := Or.inl ⟨rfl, rfl⟩

theorem correlation_oo (σ : ProtocolSignature S) (N : Nat) {L O : S.Value}
    (hLO : L ≠ O) (x z p : P) (h : PreHistory P S.EventType) :
    correlation σ N L O x z p h O O ↔ K σ N L x z h := by
  constructor
  · rintro (⟨ho, _⟩ | ⟨_, _, hk⟩)
    · exact False.elim (hLO ho.symm)
    · exact hk
  · exact fun hk => Or.inr ⟨rfl, rfl, hk⟩

variable [Nonempty P]

theorem correlated_iff (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z : P) {M : Model S P} (hκ : corrOf σ M = correlation σ N L O x z)
    (w : World P S.EventType) (a b : S.Value) :
    Correlated M σ.correlationSymb w a b ↔
      (a = L ∧ b = L) ∨ (a = O ∧ b = O ∧ K σ N L x z w.time) := by
  change corrOf σ M w.place w.time a b ↔ _
  rw [hκ]
  rfl

/-- The diagonal clock is causally monotone on every model interpreting it. -/
theorem causallyMonotone (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z : P) : CausallyMonotone σ (correlation σ N L O x z) := by
  intro M hκ w _ a b hc u hu
  rw [correlated_iff σ N L O x z hκ] at hc ⊢
  rcases hc with h | ⟨ha, hb, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨ha, hb, k_desc hk hu⟩

/-- Symmetry and transitivity hold at every history, not merely on the
environment-valid executions. -/
theorem coherent (σ : ProtocolSignature S) (N : Nat) (L O : S.Value) (x z : P)
    {M : Model S P} (hκ : corrOf σ M = correlation σ N L O x z) : Coherent σ M := by
  have hm : ModalDistribution.Examples.ThyHBB4.CausalMonotonicity M σ :=
    causallyMonotone σ N L O x z M hκ
  refine ⟨?_, ?_, ?_, hm⟩
  · intro w _ a b hc
    rw [correlated_iff σ N L O x z hκ] at hc ⊢
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb, hk⟩
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr ⟨hb, ha, hk⟩
  · intro w _ a b c hab hbc
    have heq : a = b := by
      rw [correlated_iff σ N L O x z hκ] at hab
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb, _⟩
      · exact ha.trans hb.symm
      · exact ha.trans hb.symm
    subst b
    exact hbc
  · intro w hw a b hc u hu _
    exact hm hw hc hu

theorem row_eq_of_k_iff (σ : ProtocolSignature S) (N : Nat) (L O : S.Value)
    (x z : P) {M : Model S P} (hκ : corrOf σ M = correlation σ N L O x z)
    {w u : World P S.EventType}
    (hk : K σ N L x z w.time ↔ K σ N L x z u.time) (a : S.Value) :
    correlationRow (Correlated M σ.correlationSymb) a w =
      correlationRow (Correlated M σ.correlationSymb) a u := by
  funext b
  apply propext
  change Correlated M σ.correlationSymb w a b ↔ Correlated M σ.correlationSymb u a b
  rw [correlated_iff σ N L O x z hκ, correlated_iff σ N L O x z hκ, hk]

/-- There are only two possible row states for any learner, so every model
interpreting this correlation has realized depth at most one. -/
theorem depthLE_one (σ : ProtocolSignature S) (N : Nat) (L O : S.Value) (x z : P)
    {M : Model S P} (hκ : corrOf σ M = correlation σ N L O x z) : DepthLE σ M 1 := by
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
        (K σ N L x z (ws s).time ↔ K σ N L x z (ws t).time) →
        correlationRow (Correlated M σ.correlationSymb) a (ws s) =
          correlationRow (Correlated M σ.correlationSymb) a (ws t) :=
      fun s t hk => row_eq_of_k_iff σ N L O x z hκ hk a
    by_cases hi : K σ N L x z (ws i).time
    · by_cases hj : K σ N L x z (ws j).time
      · exact False.elim (neq01 (eqRows i j ⟨fun _ => hj, fun _ => hi⟩))
      · by_cases hk : K σ N L x z (ws k).time
        · exact False.elim (neq02 (eqRows i k ⟨fun _ => hk, fun _ => hi⟩))
        · exact False.elim (neq12 (eqRows j k
            ⟨fun h => False.elim (hj h), fun h => False.elim (hk h)⟩))
    · by_cases hj : K σ N L x z (ws j).time
      · by_cases hk : K σ N L x z (ws k).time
        · exact False.elim (neq12 (eqRows j k ⟨fun _ => hk, fun _ => hj⟩))
        · exact False.elim (neq02 (eqRows i k
            ⟨fun h => False.elim (hi h), fun h => False.elim (hk h)⟩))
      · exact False.elim (neq01 (eqRows i j
          ⟨fun h => False.elim (hi h), fun h => False.elim (hj h)⟩))

/-- In an honest good-case history the clock has not lost its optional row.
The realized depth is then zero, even when the advertised budget is larger. -/
theorem depthLE_zero_of_sequential (σ : ProtocolSignature S) (N : Nat)
    (L O : S.Value) (x z : P) {M : Model S P}
    (hκ : corrOf σ M = correlation σ N L O x z)
    (hseq : isSequential (Event := S.EventType) x M.history.val) :
    DepthLE σ M 0 := by
  have hk : ∀ w : World P S.EventType, w.time ⪯ M.history.val → K σ N L x z w.time := by
    intro w hw
    have hh : isHereditarilyTransitive w.time := by
      rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with ht | ht
      · exact M.history.hered.desc ht
      · rw [ht]
        exact M.history.hered
    have hsub : w.time ⊆ M.history.val :=
      PreHistory.subset_of_happensBeforeEq
        (fun _ ht => History.subset_of_happensBefore ht) hw
    apply k_of_sequential σ N L x z hh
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
    have he := row_eq_of_k_iff σ N L O x z hκ ⟨fun _ => hj, fun _ => hi⟩ a
    exact False.elim (hrows i j (by change 0 < 1; omega) he)

end ModalDistribution.LowerBound.HidingClock
