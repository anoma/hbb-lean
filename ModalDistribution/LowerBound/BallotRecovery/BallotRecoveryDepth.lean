import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryRoundsProtocol
import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryQuorumsThreshold

/-!
# The rank of the ballot-recovery assumptions and the depth of the framework

`BallotRecoveryRounds.lean` bounds the number of row changes through a rank of
views that is given with the environment (`EnvK`). HBB4 bounds it through
`maxDepth`, the number of times a learner's correlation row changes along a
causal chain of the execution (`DepthLE`). This file relates the two.

* **The rank is not a parameter.** `Steps row V n` says that `V` is reached by `n`
  strict decreases of the common row through views each exposing no more than
  the next. The rank conditions of `EnvK` hold for some rank exactly when no
  view that exposes no more than the history is reached by more than `b + 1`
  steps: `EnvK.steps_bound` and `EnvK.of_steps`. The rank can be taken to be
  the largest number of steps (`rkC`).
* **The assumptions of the rules imply the depth assumption of HBB4.** In a model
  with the correlation relation of one common row, a depth chain of the
  framework is a chain of steps (`steps_of_depthChain`). So `EnvK` with
  parameter `b` gives `DepthLE` with budget `b + 1` (`depthLE_of_envK`,
  `brkProtocol_depthLE`), and the assumptions `EnvM` for several quorums give
  `DepthLE` with budget `1` (`BRM.depthLE_of_envM`, `BRM.brmProtocol_depthLE`).

The converse is not a statement about one execution. `Steps` ranges over all
views that expose no more than the history does, `maxDepth` over the views that
occur in it. An execution in which two exposures that each change the row are
only ever seen together has depth one and two steps. The two bounds agree when
the bound is a property of the topology, as on the fuse topologies
(`BRK.Fuse.envK_of`) and on `TH1` (`BRM.Threshold.envM_of_safe`).

* **On `TH1` the depth is exactly one.** The standard assumption gives `DepthLE`
  with budget `1` (`BRM.Threshold.depthLE_one`), and some model within it does
  not have `DepthLE` with budget `0` (`BRM.Threshold.not_depthLE_zero`).
-/

namespace ModalDistribution.LowerBound.BRK

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature DepthChain correlationRow maxDepth
  maxDepth_attained)
open ModalDistribution.LowerBound.BR (seq_mono rowCorr)
open scoped Formula PreHistory

set_option autoImplicit false

variable {S : Signature.{0}} {P : Type}

/-! ## Steps -/

/-- `U` exposes no more than `V`. -/
def Fewer (U V : PreHistory P S.EventType) : Prop :=
  ∀ p, isSequential (Event := S.EventType) p V → isSequential (Event := S.EventType) p U

/-- `V` is reached by `n` strict decreases of the common row, through views each
exposing no more than the next. -/
inductive Steps (row : PreHistory P S.EventType → S.Value → Prop) :
    PreHistory P S.EventType → Nat → Prop where
  | start (V : PreHistory P S.EventType) : Steps row V 0
  | next {U V : PreHistory P S.EventType} {n : Nat} : Steps row U n → Fewer U V →
      (¬ ∀ l, row U l → row V l) → Steps row V (n + 1)

section Rank

variable {row : PreHistory P S.EventType → S.Value → Prop}

/-- A view that exposes more is reached by as many steps. -/
theorem Steps.mono
    (hrowExp : ∀ {V V' : PreHistory P S.EventType} {l : S.Value},
      (∀ p, isSequential (Event := S.EventType) p V → isSequential (Event := S.EventType) p V') →
      row V l → row V' l)
    {V V' : PreHistory P S.EventType} {n : Nat} (h : Steps row V n) (hVV' : Fewer V V') :
    Steps row V' n := by
  cases h with
  | start => exact Steps.start V'
  | next hU hUV hstrict =>
    exact Steps.next hU (fun p hp => hUV p (hVV' p hp))
      (fun hsub => hstrict (fun l hl => hrowExp hVV' (hsub l hl)))

theorem max_exists (A : Nat → Prop) (c : Nat) (h0 : A 0) (hb : ∀ n, A n → n ≤ c) :
    ∃ n, A n ∧ ∀ k, A k → k ≤ n := by
  induction c with
  | zero => exact ⟨0, h0, hb⟩
  | succ c ih =>
    refine Classical.byCases (p := A (c + 1)) (fun h => ⟨c + 1, h, hb⟩) (fun h => ih ?_)
    intro n hn
    have hle := hb n hn
    have hne : n ≠ c + 1 := fun heq => h (heq ▸ hn)
    omega

theorem exists_rk (row : PreHistory P S.EventType → S.Value → Prop) (c : Nat)
    (V : PreHistory P S.EventType) :
    ∃ n, (n ≤ c ∧ Steps row V n) ∧ ∀ k, (k ≤ c ∧ Steps row V k) → k ≤ n :=
  max_exists (fun n => n ≤ c ∧ Steps row V n) c ⟨Nat.zero_le _, Steps.start V⟩ (fun _ h => h.1)

/-- **The canonical rank**: the largest number of steps by which the view is
reached, cut off at `c`. -/
noncomputable def rkC (row : PreHistory P S.EventType → S.Value → Prop) (c : Nat)
    (V : PreHistory P S.EventType) : Nat :=
  Classical.choose (exists_rk row c V)

theorem rkC_le (c : Nat) (V : PreHistory P S.EventType) : rkC row c V ≤ c :=
  (Classical.choose_spec (exists_rk row c V)).1.1

theorem rkC_steps (c : Nat) (V : PreHistory P S.EventType) : Steps row V (rkC row c V) :=
  (Classical.choose_spec (exists_rk row c V)).1.2

theorem le_rkC {c k : Nat} {V : PreHistory P S.EventType} (hk : k ≤ c) (h : Steps row V k) :
    k ≤ rkC row c V :=
  (Classical.choose_spec (exists_rk row c V)).2 k ⟨hk, h⟩

variable {b : Nat} {Q : S.Value → Set P} {rk : PreHistory P S.EventType → Nat}
  {H : History P S.EventType}

/-- Under the assumptions, a view that exposes no more than the history is
reached by at most as many steps as its rank. -/
theorem EnvK.steps_le (hE : EnvK b Q row rk H) :
    ∀ {V : PreHistory P S.EventType} {n : Nat}, Steps row V n → Fewer V H.val → n ≤ rk V := by
  intro V n h
  induction h with
  | start V => intro _; exact Nat.zero_le _
  | next hU hUV hstrict ih =>
    intro hVH
    have h1 := ih (fun p hp => hUV p (hVH p hp))
    have h2 := hE.rkMono hUV
    have h3 : rk _ ≠ rk _ := fun heq => hstrict (hE.rkRow hVH hUV heq)
    omega

/-- **Whatever the rank, the assumptions bound the steps**: no view that exposes
no more than the history is reached by more than `b + 1` steps. -/
theorem EnvK.steps_bound (hE : EnvK b Q row rk H) {V : PreHistory P S.EventType} {n : Nat}
    (hV : Fewer V H.val) (h : Steps row V n) : n ≤ b + 1 :=
  Nat.le_trans (hE.steps_le h hV) (Nat.le_trans (hE.rkMono hV) hE.rkBound)

/-- **And a bound on the steps is all the rank conditions ask.** With the
canonical rank, the assumptions hold as soon as the history is reached by at
most `b + 1` steps. -/
theorem EnvK.of_steps
    (hself : ∀ a, ∃ n, n ∈ Q a ∧ isSequential (Event := S.EventType) n H.val)
    (hmeetS : ∀ {V : PreHistory P S.EventType} {a c : S.Value},
      (∀ p, isSequential (Event := S.EventType) p H.val →
        isSequential (Event := S.EventType) p V) →
      row V a → row V c → ∃ k, k ∈ Q a ∧ k ∈ Q c ∧ isSequential (Event := S.EventType) k V)
    (hrowExp : ∀ {V V' : PreHistory P S.EventType} {l : S.Value},
      (∀ p, isSequential (Event := S.EventType) p V → isSequential (Event := S.EventType) p V') →
      row V l → row V' l)
    (hbound : ∀ n, Steps row H.val n → n ≤ b + 1) :
    EnvK b Q row (rkC row (b + 2)) H where
  self := hself
  meetS := hmeetS
  rowExp := hrowExp
  rkMono := fun {V V'} hVV' =>
    le_rkC (rkC_le _ _) ((rkC_steps (b + 2) V).mono @hrowExp hVV')
  rkRow := by
    intro V V' hV'H hVV' heq l hl
    refine Classical.byContradiction fun hnl => ?_
    -- one more step reaches `V'`
    have hlt : rkC row (b + 2) V + 1 ≤ b + 2 := by
      have h1 := hbound _ ((rkC_steps (b + 2) V).mono @hrowExp
        (fun p hp => hVV' p (hV'H p hp)))
      omega
    have h2 := le_rkC hlt (Steps.next (rkC_steps (b + 2) V) hVV'
      (fun hsub => hnl (hsub l hl)))
    omega
  rkZero := by
    intro V h0 V' l hl
    refine Classical.byContradiction fun hnl => ?_
    -- a step from the view that exposes nobody
    have hseq : ∀ p : P, isSequential (Event := S.EventType) p
        (PreHistory.mk [] : PreHistory P S.EventType) :=
      fun _ _ _ ht => absurd ht (fun h' => (nomatch h'))
    have h1 : Steps row V 1 :=
      Steps.next (Steps.start (PreHistory.mk [] : PreHistory P S.EventType)) (fun p _ => hseq p)
      (fun hsub => hnl (hsub l (hrowExp (fun p _ => hseq p) hl)))
    have h2 := le_rkC (c := b + 2) (by omega) h1
    omega
  rkBound := hbound _ (rkC_steps (b + 2) H.val)

end Rank

/-! ## Depth chains are chains of steps -/

section Depth

variable [Nonempty P] {row : PreHistory P S.EventType → S.Value → Prop}

/-- Correlation in a model that carries the relation with one common row. -/
theorem correlated_iff {τ : ProtocolSignature S} {M : Model S P}
    (hκ : corrOf τ M = rowCorr row) (w : World P S.EventType) (a c : S.Value) :
    Correlated M τ.correlationSymb w a c ↔ (a = c ∨ (row w.time a ∧ row w.time c)) := by
  have := congrFun (congrFun (congrFun (congrFun hκ w.place) w.time) a) c
  exact Iff.of_eq this

/-- **A depth chain of the framework is a chain of steps.** In a model with the
correlation relation of one common row, the times of a chain of worlds along
which the row of a learner changes `n` times end in a view reached by `n`
steps. -/
theorem steps_of_depthChain {τ : ProtocolSignature S} {M : Model S P}
    (hκ : corrOf τ M = rowCorr row)
    (hrowExp : ∀ {V V' : PreHistory P S.EventType} {l : S.Value},
      (∀ p, isSequential (Event := S.EventType) p V → isSequential (Event := S.EventType) p V') →
      row V l → row V' l)
    {a : S.Value} {n : Nat} (h : DepthChain M (Correlated M τ.correlationSymb) a n) :
    ∃ V : PreHistory P S.EventType, Fewer V M.history.val ∧ Steps row V n := by
  obtain ⟨ws, hposs, hchain, hdist⟩ := h
  have key : ∀ (k : Nat) (hk : k < n + 1), Steps row (ws ⟨k, hk⟩).time k := by
    intro k
    induction k with
    | zero => intro _; exact Steps.start _
    | succ k ih =>
      intro hk
      have hk' : k < n + 1 := by omega
      have hacc : ws ⟨k, hk'⟩ ≪ ws ⟨k + 1, hk⟩ :=
        hchain ⟨k, hk'⟩ ⟨k + 1, hk⟩ (by show k < k + 1; omega)
      have hfew : Fewer (ws ⟨k, hk'⟩).time (ws ⟨k + 1, hk⟩).time :=
        fun p hp => seq_mono (Params.time_subset_of_accessible (hposs ⟨k + 1, hk⟩) hacc) hp
      refine Steps.next (ih hk') hfew (fun hsub => ?_)
      apply hdist ⟨k, hk'⟩ ⟨k + 1, hk⟩ (by show k < k + 1; omega)
      funext c
      apply propext
      show Correlated M τ.correlationSymb (ws ⟨k, hk'⟩) a c ↔
        Correlated M τ.correlationSymb (ws ⟨k + 1, hk⟩) a c
      rw [correlated_iff hκ, correlated_iff hκ]
      constructor
      · rintro (h | ⟨h₁, h₂⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hsub a h₁, hsub c h₂⟩
      · rintro (h | ⟨h₁, h₂⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hrowExp hfew h₁, hrowExp hfew h₂⟩
  refine ⟨(ws ⟨n, by omega⟩).time, fun p hp => seq_mono ?_ hp, key n (by omega)⟩
  rcases (PreHistory.happensBeforeEq_iff _ _).1 (hposs ⟨n, by omega⟩) with hlt | heq
  · exact History.subset_of_happensBefore (H := M.history) hlt
  · rw [heq]; exact fun _ h => h

/-- A bound on the steps bounds the depth of the framework. -/
theorem depthLE_of_steps {τ : ProtocolSignature S} {M : Model S P}
    (hκ : corrOf τ M = rowCorr row)
    (hrowExp : ∀ {V V' : PreHistory P S.EventType} {l : S.Value},
      (∀ p, isSequential (Event := S.EventType) p V → isSequential (Event := S.EventType) p V') →
      row V l → row V' l)
    {B : Nat}
    (hbound : ∀ (V : PreHistory P S.EventType) (n : Nat), Fewer V M.history.val →
      Steps row V n → n ≤ B) : DepthLE τ M B := by
  intro l
  obtain ⟨V, hV, hs⟩ := steps_of_depthChain hκ hrowExp (maxDepth_attained M _ l)
  exact hbound V _ hV hs

/-- **The assumptions `EnvK` with parameter `b` give the depth assumption of HBB4
with budget `b + 1`.** -/
theorem depthLE_of_envK {τ : ProtocolSignature S} {M : Model S P} {b : Nat}
    {Q : S.Value → Set P} {rk : PreHistory P S.EventType → Nat}
    (hκ : corrOf τ M = rowCorr row) (hE : EnvK b Q row rk M.history) :
    DepthLE τ M (b + 1) :=
  depthLE_of_steps hκ hE.rowExp (fun _ _ hV hs => hE.steps_bound hV hs)

/-- The environments of the protocol for `B = b + 1` row changes satisfy the depth
assumption of HBB4 with budget `B`. -/
theorem brkProtocol_depthLE (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (rk : PreHistory P S.EventType → Nat)
    (lv cr : S.PredSymb) (hd : Distinct τ) (T : Topology S P) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List S.Value) (M : Model S P)
    (he : (brkProtocol τ b Q row rk lv cr hd T participants hall ls).env M) :
    DepthLE ((τ.base b).toBase lv cr) M (b + 1) :=
  depthLE_of_envK he.2.2 he.1

end Depth

end ModalDistribution.LowerBound.BRK

namespace ModalDistribution.LowerBound.BRM

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open ModalDistribution.LowerBound.BR (Symbols rowCorr)
open ModalDistribution.LowerBound.BRK (Fewer Steps depthLE_of_steps)
open scoped Formula PreHistory

set_option autoImplicit false

variable {S : Signature.{0}} {P : Type} [Nonempty P]
  {row : PreHistory P S.EventType → S.Value → Prop} {Qs : S.Value → Set (Set P)}

omit [Nonempty P] in
/-- Under the assumptions for several quorums, a view that exposes no more than
the history is reached by at most one step. -/
theorem EnvM.steps_le {H : History P S.EventType} (hE : EnvM Qs row H)
    {V : PreHistory P S.EventType} {n : Nat} (h : Steps row V n) (hV : Fewer V H.val) :
    n ≤ 1 := by
  cases h with
  | start => exact Nat.zero_le _
  | next hU hUV hs =>
    cases hU with
    | start => exact Nat.le_refl _
    | next hU' hU'U hs' =>
      exfalso
      rcases hE.two (fun p hp => hUV p (hV p hp)) with hfin | hfull
      · exact hs (fun l hl => hE.rowExp hV (hfin l hl))
      · exact hs' (fun l hl => hfull _ l hl)

/-- **The assumptions `EnvM` give the depth assumption of HBB4 with budget one.** -/
theorem depthLE_of_envM {τ : ProtocolSignature S} {M : Model S P}
    (hκ : corrOf τ M = rowCorr row) (hE : EnvM Qs row M.history) : DepthLE τ M 1 :=
  depthLE_of_steps hκ hE.rowExp (fun _ _ hV hs => hE.steps_le hs hV)

/-- The environments of the protocol for several quorums satisfy the depth
assumption of HBB4 with budget one. -/
theorem brmProtocol_depthLE (σ : Symbols S) (ρ : S.EventSymb)
    (row : PreHistory P S.EventType → S.Value → Prop) (lv cr : S.PredSymb)
    (hd : BRF.Distinct σ ρ) (T : Topology S P) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List S.Value) (M : Model S P)
    (he : (brmProtocol σ ρ row lv cr hd T participants hall ls).env M) :
    DepthLE (σ.toBase lv cr) M 1 :=
  depthLE_of_envM he.2.2 he.1

end ModalDistribution.LowerBound.BRM

namespace ModalDistribution.LowerBound.BRM.Threshold

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature DepthChain correlationRow maxDepth
  le_maxDepth)
open ModalDistribution.LowerBound.BR (rowCorr mkModel mkModel_corrOf)
open ModalDistribution.LowerBound.BRF.Fuse (sig syms τ not_seq_of_two)
open scoped Formula PreHistory

set_option autoImplicit false

/-- On `TH1` the standard assumption gives the depth assumption of HBB4 with
budget one. -/
theorem depthLE_one (M : Model (sig Lrn) Acc) (hT : M.learner = T)
    (hκ : corrOf τ M = rowCorr row) (hEnv : EnvOK τ M) : DepthLE τ M 1 :=
  depthLE_of_envM hκ (envM_of_safe (safe_of_envOK hT hκ hEnv))

/-- **Budget zero does not cover `TH1`.** A model on `TH1` within the standard
assumption in which the row of `M` changes along a causal chain: `z` is exposed,
and a world that sees nothing is followed by one that sees it. -/
theorem not_depthLE_zero :
    ∃ M : Model (sig Lrn) Acc, M.learner = T ∧ corrOf τ M = rowCorr row ∧ EnvOK τ M ∧
      ¬ DepthLE τ M 0 := by
  have hab : Lrn.M ≠ Lrn.du := by decide
  have hz : ¬ isSequential (Event := Ev) Acc.z twoHist.val := not_seq_of_two (p := Acc.z) hab
    (mem_twoHist.mpr (Or.inl (Or.inl rfl))) (mem_twoHist.mpr (Or.inl (Or.inr rfl)))
  have hother : ∀ q : Acc, q ≠ Acc.z → q ≠ Acc.c3 →
      isSequential (Event := Ev) q twoHist.val := by
    intro q hqz hq3 t u ht _ htp _
    exfalso
    rcases mem_twoHist.mp ht with (rfl | rfl) | (rfl | rfl)
    · exact hqz htp.symm
    · exact hqz htp.symm
    · exact hq3 htp.symm
    · exact hq3 htp.symm
  have hsafe : Safe twoHist.val :=
    ⟨hother Acc.c1 (by decide) (by decide), hother Acc.c2 (by decide) (by decide),
      Or.inr (hother Acc.c4 (by decide) (by decide))⟩
  have hκ : corrOf τ (mkModel τ T row twoHist (fun _ => False)) = rowCorr row :=
    mkModel_corrOf _ _ _ _ _
  refine ⟨mkModel τ T row twoHist (fun _ => False), rfl, hκ,
    envOK_of_envM rfl hκ (envM_of_safe hsafe), fun hD => ?_⟩
  have hw₀ : ((Acc.z, .some (syms.propose Lrn.M), .mk []) : World Acc Ev) ∈ twoHist.val :=
    mem_twoHist.mpr (Or.inl (Or.inl rfl))
  have hempty : ∀ p : Acc, isSequential (Event := Ev) p (PreHistory.mk [] : PreHistory Acc Ev) :=
    fun _ _ _ ht => absurd ht (fun h' => (nomatch h'))
  -- a chain of two worlds along which the row of `M` changes
  have hchain : DepthChain (mkModel τ T row twoHist (fun _ => False))
      (Correlated (mkModel τ T row twoHist (fun _ => False)) τ.correlationSymb) Lrn.M 1 := by
    refine ⟨fun i => if i.val = 0 then (Acc.z, .some (syms.propose Lrn.M), .mk [])
      else (Acc.z, MaybeEvent.none, twoHist.val), ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · show World.time (if i.val = 0 then _ else _) ⪯ twoHist.val
        rw [ite_eq_left hi]
        exact Or.inl ⟨Acc.z, _, hw₀⟩
      · show World.time (if i.val = 0 then _ else _) ⪯ twoHist.val
        rw [ite_eq_right hi]
        exact PreHistory.happensBeforeEq_refl _
    · intro i j hij
      have hlt : i.val < j.val := hij
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : ¬ j.val = 0 := by omega
      show (if i.val = 0 then _ else _) ≪ (if j.val = 0 then _ else _)
      rw [ite_eq_left hi, ite_eq_right hj]
      exact hw₀
    · intro i j hij heq
      have hlt : i.val < j.val := hij
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : ¬ j.val = 0 := by omega
      have h := congrFun heq Lrn.dy
      simp only [ite_eq_left hi, ite_eq_right hj] at h
      have hl : Correlated (mkModel τ T row twoHist (fun _ => False)) τ.correlationSymb
          ((Acc.z, .some (syms.propose Lrn.M), .mk []) : World Acc Ev) Lrn.M Lrn.dy :=
        (correlated_iff hκ _ _ _).mpr (Or.inr ⟨trivial, hempty _, hempty _, hempty _⟩)
      have hr : Correlated (mkModel τ T row twoHist (fun _ => False)) τ.correlationSymb
          ((Acc.z, MaybeEvent.none, twoHist.val) : World Acc Ev) Lrn.M Lrn.dy := cast h hl
      rcases (correlated_iff hκ _ _ _).mp hr with h' | ⟨_, h'⟩
      · exact (nomatch h')
      · exact hz h'.1
  have h1 := le_maxDepth hchain
  have h2 := hD Lrn.M
  omega

end ModalDistribution.LowerBound.BRM.Threshold
