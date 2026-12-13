import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryQuorumsProtocol
import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryFreeFuse

/-!
# A threshold learner with a row change

The protocol of `BallotRecoveryQuorumsProtocol.lean` on the topology `TH1` of
`docs/depth-gap.md`, Section 11.11. Five participants `z, c1, c2, c3, c4` and
three learners:

```
M   any three of c1, c2, c3, c4
du  {z, c1, c2}
dy  {z, c3, c4}
```

`M` has four minimal quorums. The common row has all three learners as long as
`z`, `c3` and `c4` are sequential, and `M` and `du` afterwards: `dy` leaves, and
it has one minimal quorum. The environment may expose `z` and one of `c3`, `c4`
(`Safe`); that is exactly what the standard assumption `EnvOK` allows on this
topology (`safe_of_envOK`).

* `envM_of_safe`: the assumptions `EnvM` hold.
* `protocol_correct`, `protocol_hidingCompletion`, `protocol_covers`,
  `protocol_envOK`.
* `exact_witness`: a fair execution with a delivery for `M` of depth `4`.
* `two_exposed`: a history within the assumptions in which `z` and `c3` are
  both exposed and `dy` has left the row.
* `summary`: the three facts together.

No lower bound for this topology is proved. The last-tuple rules of HBB4 with
budget one deliver slowly at depth `5` or more on every topology
(`BudgetDepth.slow_delivery_depth`).
-/

namespace ModalDistribution.LowerBound.BRM.Threshold

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open ModalDistribution.LowerBound.BR
  (Symbols Has seq_mono rowCorr mkModel mkModel_corrOf mkModel_isLive EchoRule)
open ModalDistribution.LowerBound.BRF (prelim)
open ModalDistribution.LowerBound.BRF.Fuse (ESym PSym sig syms rho distinct τ not_seq_of_two)
open scoped Formula PreHistory

set_option autoImplicit false

/-- The participants. -/
inductive Acc where
  | z | c1 | c2 | c3 | c4
  deriving DecidableEq

/-- The learners. They are also the values. -/
inductive Lrn where
  | M | du | dy
  deriving DecidableEq

instance : Nonempty Acc := ⟨Acc.z⟩

/-- The events. -/
abbrev Ev : Type := (sig Lrn).EventType

/-! ## The topology -/

/-- At least three of `c1, c2, c3, c4`: of any two of them, one is there. -/
def three (O : Set Acc) : Prop :=
  (Acc.c1 ∈ O ∨ Acc.c2 ∈ O) ∧ (Acc.c1 ∈ O ∨ Acc.c3 ∈ O) ∧ (Acc.c1 ∈ O ∨ Acc.c4 ∈ O) ∧
    (Acc.c2 ∈ O ∨ Acc.c3 ∈ O) ∧ (Acc.c2 ∈ O ∨ Acc.c4 ∈ O) ∧ (Acc.c3 ∈ O ∨ Acc.c4 ∈ O)

/-- The quorums of each learner. -/
def quorum : Lrn → Set Acc → Prop
  | .M, O => three O
  | .du, O => Acc.z ∈ O ∧ Acc.c1 ∈ O ∧ Acc.c2 ∈ O
  | .dy, O => Acc.z ∈ O ∧ Acc.c3 ∈ O ∧ Acc.c4 ∈ O

/-- Two sets with three of the four share `c1`, or `c2`, or both `c3` and `c4`. -/
theorem three_meet {O O' : Set Acc} (h : three O) (h' : three O') :
    (Acc.c1 ∈ O ∧ Acc.c1 ∈ O') ∨ (Acc.c2 ∈ O ∧ Acc.c2 ∈ O') ∨
      ((Acc.c3 ∈ O ∧ Acc.c3 ∈ O') ∧ (Acc.c4 ∈ O ∧ Acc.c4 ∈ O')) := by
  obtain ⟨h12, h13, h14, h23, h24, _⟩ := h
  obtain ⟨k12, k13, k14, k23, k24, _⟩ := h'
  refine Classical.byCases (p := Acc.c1 ∈ O) (fun a1 => ?_) (fun a1 => ?_)
  · refine Classical.byCases (p := Acc.c1 ∈ O') (fun b1 => Or.inl ⟨a1, b1⟩) (fun b1 => ?_)
    have b2 := k12.resolve_left b1
    have b3 := k13.resolve_left b1
    have b4 := k14.resolve_left b1
    refine Classical.byCases (p := Acc.c2 ∈ O) (fun a2 => Or.inr (Or.inl ⟨a2, b2⟩))
      (fun a2 => ?_)
    exact Or.inr (Or.inr ⟨⟨h23.resolve_left a2, b3⟩, ⟨h24.resolve_left a2, b4⟩⟩)
  · have a2 := h12.resolve_left a1
    have a3 := h13.resolve_left a1
    have a4 := h14.resolve_left a1
    refine Classical.byCases (p := Acc.c2 ∈ O') (fun b2 => Or.inr (Or.inl ⟨a2, b2⟩))
      (fun b2 => ?_)
    exact Or.inr (Or.inr ⟨⟨a3, k23.resolve_left b2⟩, ⟨a4, k24.resolve_left b2⟩⟩)

theorem quorum_univ (l : Lrn) : quorum l Set.univ := by
  cases l
  · exact ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial,
      Or.inl trivial⟩
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩

theorem quorum_mono {l : Lrn} {O O' : Set Acc} (h : quorum l O) (hsub : O ⊆ O') :
    quorum l O' := by
  cases l
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1.imp (fun x => hsub x) (fun x => hsub x), h2.imp (fun x => hsub x) (fun x => hsub x),
      h3.imp (fun x => hsub x) (fun x => hsub x), h4.imp (fun x => hsub x) (fun x => hsub x),
      h5.imp (fun x => hsub x) (fun x => hsub x), h6.imp (fun x => hsub x) (fun x => hsub x)⟩
  · exact ⟨hsub h.1, hsub h.2.1, hsub h.2.2⟩
  · exact ⟨hsub h.1, hsub h.2.1, hsub h.2.2⟩

theorem quorum_inter {l : Lrn} {O O' : Set Acc} (h : quorum l O) (h' : quorum l O') :
    Semifilter.intersects O O' := by
  cases l
  · rcases three_meet h h' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨⟨a, b⟩, _⟩
    · exact ⟨Acc.c1, a, b⟩
    · exact ⟨Acc.c2, a, b⟩
    · exact ⟨Acc.c3, a, b⟩
  · exact ⟨Acc.z, h.1, h'.1⟩
  · exact ⟨Acc.z, h.1, h'.1⟩

/-- The topology `TH1`. -/
def T : Topology (sig Lrn) Acc := fun (l : Lrn) =>
  { quorums := quorum l
    nonempty := ⟨Set.univ, quorum_univ l⟩
    upwardClosed := fun {_ _} hO hsub => quorum_mono hO hsub
    pairwiseInter := fun {_ _} hO hO' => quorum_inter hO hO' }

/-- The common row: `dy` is in it while `z`, `c3` and `c4` are sequential. -/
def row (V : PreHistory Acc Ev) : Lrn → Prop
  | .dy => isSequential (Event := Ev) Acc.z V ∧ isSequential (Event := Ev) Acc.c3 V ∧
      isSequential (Event := Ev) Acc.c4 V
  | _ => True

/-- What the environment guarantees: `c1` and `c2` are never exposed, and not
both of `c3` and `c4`. -/
def Safe (V : PreHistory Acc Ev) : Prop :=
  isSequential (Event := Ev) Acc.c1 V ∧ isSequential (Event := Ev) Acc.c2 V ∧
    (isSequential (Event := Ev) Acc.c3 V ∨ isSequential (Event := Ev) Acc.c4 V)

/-! ## The assumptions of the rules -/

/-- The assumptions of the rules hold in every history that is `Safe`. -/
theorem envM_of_safe {H : History Acc Ev} (h : Safe H.val) : EnvM (quo T) row H where
  ne := by
    intro a O hO
    cases a
    · have h1 : three O := hO
      rcases h1.1 with x | x
      · exact ⟨Acc.c1, x⟩
      · exact ⟨Acc.c2, x⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c1 ∈ O ∧ Acc.c2 ∈ O := hO
      exact ⟨Acc.z, h1.1⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c3 ∈ O ∧ Acc.c4 ∈ O := hO
      exact ⟨Acc.z, h1.1⟩
  meetS := by
    intro V a b hV ha hb O O' hO hO'
    obtain ⟨s1, s2, s34⟩ := h
    cases a <;> cases b
    · have h1 : three O := hO
      have h2 : three O' := hO'
      rcases three_meet h1 h2 with ⟨x, y⟩ | ⟨x, y⟩ | ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩
      · exact ⟨Acc.c1, x, y, hV _ s1⟩
      · exact ⟨Acc.c2, x, y, hV _ s2⟩
      · rcases s34 with s | s
        · exact ⟨Acc.c3, x3, y3, hV _ s⟩
        · exact ⟨Acc.c4, x4, y4, hV _ s⟩
    · have h1 : three O := hO
      have h2 : Acc.z ∈ O' ∧ Acc.c1 ∈ O' ∧ Acc.c2 ∈ O' := hO'
      rcases h1.1 with x | x
      · exact ⟨Acc.c1, x, h2.2.1, hV _ s1⟩
      · exact ⟨Acc.c2, x, h2.2.2, hV _ s2⟩
    · have h1 : three O := hO
      have h2 : Acc.z ∈ O' ∧ Acc.c3 ∈ O' ∧ Acc.c4 ∈ O' := hO'
      have hb' : isSequential (Event := Ev) Acc.z V ∧ isSequential (Event := Ev) Acc.c3 V ∧
          isSequential (Event := Ev) Acc.c4 V := hb
      rcases h1.2.2.2.2.2 with x | x
      · exact ⟨Acc.c3, x, h2.2.1, hb'.2.1⟩
      · exact ⟨Acc.c4, x, h2.2.2, hb'.2.2⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c1 ∈ O ∧ Acc.c2 ∈ O := hO
      have h2 : three O' := hO'
      rcases h2.1 with x | x
      · exact ⟨Acc.c1, h1.2.1, x, hV _ s1⟩
      · exact ⟨Acc.c2, h1.2.2, x, hV _ s2⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c1 ∈ O ∧ Acc.c2 ∈ O := hO
      have h2 : Acc.z ∈ O' ∧ Acc.c1 ∈ O' ∧ Acc.c2 ∈ O' := hO'
      exact ⟨Acc.c1, h1.2.1, h2.2.1, hV _ s1⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c1 ∈ O ∧ Acc.c2 ∈ O := hO
      have h2 : Acc.z ∈ O' ∧ Acc.c3 ∈ O' ∧ Acc.c4 ∈ O' := hO'
      have hb' : isSequential (Event := Ev) Acc.z V ∧ isSequential (Event := Ev) Acc.c3 V ∧
          isSequential (Event := Ev) Acc.c4 V := hb
      exact ⟨Acc.z, h1.1, h2.1, hb'.1⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c3 ∈ O ∧ Acc.c4 ∈ O := hO
      have h2 : three O' := hO'
      have ha' : isSequential (Event := Ev) Acc.z V ∧ isSequential (Event := Ev) Acc.c3 V ∧
          isSequential (Event := Ev) Acc.c4 V := ha
      rcases h2.2.2.2.2.2 with x | x
      · exact ⟨Acc.c3, h1.2.1, x, ha'.2.1⟩
      · exact ⟨Acc.c4, h1.2.2, x, ha'.2.2⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c3 ∈ O ∧ Acc.c4 ∈ O := hO
      have h2 : Acc.z ∈ O' ∧ Acc.c1 ∈ O' ∧ Acc.c2 ∈ O' := hO'
      have ha' : isSequential (Event := Ev) Acc.z V ∧ isSequential (Event := Ev) Acc.c3 V ∧
          isSequential (Event := Ev) Acc.c4 V := ha
      exact ⟨Acc.z, h1.1, h2.1, ha'.1⟩
    · have h1 : Acc.z ∈ O ∧ Acc.c3 ∈ O ∧ Acc.c4 ∈ O := hO
      have h2 : Acc.z ∈ O' ∧ Acc.c3 ∈ O' ∧ Acc.c4 ∈ O' := hO'
      have ha' : isSequential (Event := Ev) Acc.z V ∧ isSequential (Event := Ev) Acc.c3 V ∧
          isSequential (Event := Ev) Acc.c4 V := ha
      exact ⟨Acc.z, h1.1, h2.1, ha'.1⟩
  rowExp := by
    intro V V' l hVV' hr
    cases l
    · exact trivial
    · exact trivial
    · have hr' : isSequential (Event := Ev) Acc.z V ∧ isSequential (Event := Ev) Acc.c3 V ∧
          isSequential (Event := Ev) Acc.c4 V := hr
      exact ⟨hVV' _ hr'.1, hVV' _ hr'.2.1, hVV' _ hr'.2.2⟩
  two := by
    intro V _
    refine Classical.byCases (p := row V Lrn.dy) (fun hall => Or.inr fun V' l _ => ?_)
      (fun hnall => Or.inl fun l hl => ?_)
    · cases l
      · exact trivial
      · exact trivial
      · exact hall
    · cases l
      · exact trivial
      · exact trivial
      · exact absurd hl hnall
  least := by
    intro a hna
    cases a
    · exact absurd trivial hna
    · exact absurd trivial hna
    · refine ⟨fun p => p = Acc.z ∨ p = Acc.c3 ∨ p = Acc.c4,
        ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, fun O hO m hm => ?_, ?_⟩
      · have h1 : Acc.z ∈ O ∧ Acc.c3 ∈ O ∧ Acc.c4 ∈ O := hO
        rcases hm with rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2
      · rcases h.2.2 with s | s
        · exact ⟨Acc.c3, Or.inr (Or.inl rfl), s⟩
        · exact ⟨Acc.c4, Or.inr (Or.inr rfl), s⟩

/-- **`Safe` is what the standard assumption allows on this topology.** In a model
on `TH1` with the correlation relation of one common row, `EnvOK` gives `Safe`:
`c1` is the only participant common to `{c1, c3, c4}` and `{z, c1, c2}`, `c2` the
only one common to `{c2, c3, c4}` and `{z, c1, c2}`, and `{c1, c3, c4}` and
`{c2, c3, c4}` share `c3` and `c4`. -/
theorem safe_of_envOK {M : Model (sig Lrn) Acc} (hT : M.learner = T)
    (hκ : corrOf τ M = rowCorr row) (hEnv : EnvOK τ M) : Safe M.history.val := by
  have key : ∀ (a b : Lrn), (a = b ∨ (row M.history.val a ∧ row M.history.val b)) →
      ∀ O O' : Set Acc, quorum a O → quorum b O' →
      ∃ p, p ∈ O ∧ p ∈ O' ∧ isSequential (Event := Ev) p M.history.val := by
    intro a b hab O O' hO hO'
    have hcorr : Correlated M τ.correlationSymb
        ((Acc.z, MaybeEvent.none, M.history.val) : World Acc Ev) a b :=
      (correlated_iff hκ _ a b).mpr hab
    have hseq := hEnv (w := ((Acc.z, MaybeEvent.none, M.history.val) : World Acc Ev))
      (PreHistory.happensBeforeEq_refl _) hcorr
    change Sat.check M (fun p => isSequential (Event := Ev) p M.history.val) [a, b] Set.univ
      at hseq
    have hO₁ : O ∈ (M.learner a).quorums := by rw [hT]; exact hO
    have hO₂ : O' ∈ (M.learner b).quorums := by rw [hT]; exact hO'
    obtain ⟨p, ⟨⟨_, hp⟩, hp'⟩, hps⟩ := hseq O hO₁ O' hO₂
    exact ⟨p, hp, hp', hps⟩
  have q134 : quorum Lrn.M (fun p => p = Acc.c1 ∨ p = Acc.c3 ∨ p = Acc.c4) :=
    ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inl rfl),
      Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)), Or.inl (Or.inr (Or.inl rfl))⟩
  have q234 : quorum Lrn.M (fun p => p = Acc.c2 ∨ p = Acc.c3 ∨ p = Acc.c4) :=
    ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)),
      Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl rfl))⟩
  have qdu : quorum Lrn.du (fun p => p = Acc.z ∨ p = Acc.c1 ∨ p = Acc.c2) :=
    ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp, hp', hps⟩ := key Lrn.M Lrn.du (Or.inr ⟨trivial, trivial⟩) _ _ q134 qdu
    rcases hp with rfl | rfl | rfl <;> rcases hp' with h | h | h <;>
      first | exact hps | exact absurd h (by decide)
  · obtain ⟨p, hp, hp', hps⟩ := key Lrn.M Lrn.du (Or.inr ⟨trivial, trivial⟩) _ _ q234 qdu
    rcases hp with rfl | rfl | rfl <;> rcases hp' with h | h | h <;>
      first | exact hps | exact absurd h (by decide)
  · obtain ⟨p, hp, hp', hps⟩ := key Lrn.M Lrn.M (Or.inl rfl) _ _ q134 q234
    rcases hp with rfl | rfl | rfl
    · rcases hp' with h | h | h <;> exact absurd h (by decide)
    · exact Or.inl hps
    · exact Or.inr hps

/-! ## The protocol -/

/-- All participants. -/
def accs : List Acc := [Acc.z, Acc.c1, Acc.c2, Acc.c3, Acc.c4]

theorem accs_all (p : Acc) : p ∈ accs := by
  cases p <;> simp [accs]

/-- All learners. -/
def lrns : List Lrn := [Lrn.M, Lrn.du, Lrn.dy]

theorem lrns_all (l : Lrn) : l ∈ lrns := by
  cases l <;> simp [lrns]

/-- The rules on `TH1`, every learner a learner of the protocol. -/
def protocol : Protocol (sig Lrn) Acc τ :=
  brmProtocol syms rho row PSym.live PSym.corr distinct T accs accs_all lrns

theorem protocol_correct : protocol.Correct :=
  brmProtocol_correct (σ := syms) (ρ := rho) (row := row) PSym.live PSym.corr distinct T accs
    accs_all lrns lrns_all

theorem protocol_hidingCompletion : protocol.HidingCompletion :=
  brmProtocol_hidingCompletion (σ := syms) (ρ := rho) (row := row) PSym.live PSym.corr distinct T
    accs accs_all lrns

/-- The protocol covers every environment the standard assumption allows on
`TH1`. -/
theorem protocol_covers (M : Model (sig Lrn) Acc) (hT : M.learner = T)
    (hκ : corrOf τ M = rowCorr row) (hEnv : EnvOK τ M) : protocol.env M :=
  ⟨envM_of_safe (safe_of_envOK hT hκ hEnv), hT, hκ⟩

/-- And it assumes no more than the standard assumption about quorums of
correlated learners. -/
theorem protocol_envOK (M : Model (sig Lrn) Acc) (he : protocol.env M) : EnvOK τ M :=
  envOK_of_envM he.2.1 he.2.2 he.1

/-! ## A delivery of depth four -/

section Witness

/-- The quorum `{c1, c2, c3}` of `M`. -/
def Q₀ : Set Acc := fun p => p = Acc.c1 ∨ p = Acc.c2 ∨ p = Acc.c3

theorem Q₀_quorum : Q₀ ∈ quo T Lrn.M :=
  show three Q₀ from
    ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inl rfl),
      Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr rfl))⟩

/-- `c1` proposes; then `c1`, `c2`, `c3` act in every layer. -/
def actors (k : Nat) : List Acc := if k = 0 then [Acc.c1] else [Acc.c1, Acc.c2, Acc.c3]

/-- Proposal, echoes, direct votes, deliveries. -/
def label : Nat → MaybeEvent Ev
  | 0 => .some (syms.propose Lrn.M)
  | 1 => .some (syms.echo Lrn.M)
  | 2 => .some (syms.direct Lrn.M Lrn.M)
  | 3 => .some (syms.deliver Lrn.M Lrn.M)
  | _ => .none

abbrev time (n : Nat) : PreHistory Acc Ev := Layers.time actors label n

abbrev ev (k : Nat) (p : Acc) : World Acc Ev := Layers.event actors label k p

/-- Four layers. -/
def history : History Acc Ev := ⟨time 4, Layers.hered _ _ 4⟩

/-- The model: nobody is marked live. -/
def model : Model (sig Lrn) Acc := mkModel τ T row history (fun _ => False)

attribute [local simp] syms rho prelim BR.Symbols.propose BR.Symbols.echo BR.Symbols.direct
  BR.Symbols.promise BR.Symbols.decisive BR.Symbols.deliver

theorem label_cases {k : Nat} {E : Ev} (h : label k = MaybeEvent.some E) :
    (k = 0 ∧ E = syms.propose Lrn.M) ∨ (k = 1 ∧ E = syms.echo Lrn.M) ∨
      (k = 2 ∧ E = syms.direct Lrn.M Lrn.M) ∨ (k = 3 ∧ E = syms.deliver Lrn.M Lrn.M) := by
  match k, h with
  | 0, h => exact Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩)
  | 2, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, (MaybeEvent.some.inj h).symm⟩))
  | 3, h => exact Or.inr (Or.inr (Or.inr ⟨rfl, (MaybeEvent.some.inj h).symm⟩))
  | k + 4, h => exact (nomatch h)

theorem echo_inv {k : Nat} {x : Lrn} (h : label k = MaybeEvent.some (syms.echo x)) :
    k = 1 ∧ x = Lrn.M := by
  rcases label_cases h with ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

theorem direct_inv {k : Nat} {l x : Lrn} (h : label k = MaybeEvent.some (syms.direct l x)) :
    k = 2 ∧ l = Lrn.M ∧ x = Lrn.M := by
  rcases label_cases h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

theorem deliver_inv {k : Nat} {l x : Lrn} (h : label k = MaybeEvent.some (syms.deliver l x)) :
    k = 3 ∧ l = Lrn.M ∧ x = Lrn.M := by
  rcases label_cases h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hk, h'⟩ <;> simp at h'
  exact ⟨hk, h'⟩

theorem promise_inv {k : Nat} {x : Lrn} (h : label k = MaybeEvent.some (syms.promise x)) :
    False := by
  rcases label_cases h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'

theorem prelim_inv {k : Nat} {l x : Lrn} (h : label k = MaybeEvent.some (prelim rho l x)) :
    False := by
  rcases label_cases h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'

theorem decisive_inv {k : Nat} {l x : Lrn}
    (h : label k = MaybeEvent.some (syms.decisive l x)) : False := by
  rcases label_cases h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'

theorem mem_inv {n : Nat} {t : World Acc Ev} (ht : t ∈ time n) :
    ∃ k, k < n ∧ ∃ p, p ∈ actors k ∧ t = ev k p :=
  (Layers.mem_time actors label t n).mp ht

theorem ev_mem {k n : Nat} {p : Acc} (hk : k < n) (hp : p ∈ actors k) : ev k p ∈ time n :=
  Layers.event_mem actors label hk hp

theorem seq (n : Nat) (p : Acc) : isSequential (Event := Ev) p (time n) :=
  Layers.sequential actors label n p

theorem first_actor (k : Nat) : Acc.c1 ∈ actors k := by
  unfold actors
  split <;> simp

theorem mem_actors_pos {k : Nat} (hk : 0 < k) {p : Acc} : p ∈ actors k ↔ p ∈ Q₀ := by
  unfold actors
  rw [ite_eq_right (by omega)]
  show p ∈ [Acc.c1, Acc.c2, Acc.c3] ↔ (p = Acc.c1 ∨ p = Acc.c2 ∨ p = Acc.c3)
  simp

theorem actor_in_Q {k : Nat} {p : Acc} (hp : p ∈ actors k) : p ∈ Q₀ := by
  by_cases hk : k = 0
  · subst hk
    have : p = Acc.c1 := by simpa [actors] using hp
    exact Or.inl this
  · exact (mem_actors_pos (by omega)).mp hp

/-- The four layers satisfy the rules. -/
theorem rules : Rules syms rho (quo T) row history where
  echoNE := by
    intro t u x y ht hev hu _ huev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ht
    obtain ⟨rfl, _⟩ := echo_inv hev
    obtain ⟨j, hj, q, _, rfl⟩ := mem_inv (n := 1) hu
    have := (echo_inv huev).1
    omega
  direct? := by
    intro t l x ht hev
    obtain ⟨k, _, p, hp, rfl⟩ := mem_inv ht
    obtain ⟨rfl, rfl, rfl⟩ := direct_inv hev
    refine ⟨⟨Q₀, Q₀_quorum, fun m hm => ⟨ev 1 m, ev_mem (by omega)
      ((mem_actors_pos (by omega)).mpr hm), rfl, rfl⟩⟩, ?_⟩
    rintro ⟨y, _, t', ht', _, hev'⟩
    obtain ⟨j, _, q, _, rfl⟩ := mem_inv (n := 2) ht'
    exact promise_inv hev'
  promise? := by
    intro t x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ht
    exact (promise_inv hev).elim
  prelim? := by
    intro t l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ht
    exact (prelim_inv hev).elim
  decisive? := by
    intro t l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ht
    exact (decisive_inv hev).elim
  deliver? := by
    intro t l x ht hev
    obtain ⟨k, _, p, _, rfl⟩ := mem_inv ht
    obtain ⟨rfl, rfl, rfl⟩ := deliver_inv hev
    exact ⟨Q₀, Q₀_quorum, Or.inl fun m hm => ⟨ev 2 m, ev_mem (by omega)
      ((mem_actors_pos (by omega)).mpr hm), rfl, rfl⟩⟩

theorem echoRule : EchoRule syms history := by
  intro t x ht hev
  obtain ⟨k, _, p, _, rfl⟩ := mem_inv ht
  obtain ⟨rfl, rfl⟩ := echo_inv hev
  exact ⟨ev 0 Acc.c1, ev_mem (by omega) (first_actor 0), rfl⟩

theorem safe : Safe history.val := ⟨seq 4 _, seq 4 _, Or.inl (seq 4 _)⟩

/-- The delivery by `c2`. -/
abbrev delivery : World Acc Ev := ev 3 Acc.c2

theorem delivery_mem : delivery ∈ history.val :=
  ev_mem (by omega) ((mem_actors_pos (by omega)).mpr (Or.inr (Or.inl rfl)))

theorem cone_subset : cone delivery ⊆ time 4 := by
  intro t ht
  rcases mem_cone.mp ht with rfl | ht
  · exact delivery_mem
  · exact Layers.time_subset actors label (by omega) t ht

theorem honest_cone : HonestCone delivery := by
  intro q t u ht hu htp hup
  exact seq 4 q t u (cone_subset t ht) (cone_subset u hu) htp hup

theorem uses_only : UsesOnly Q₀ delivery := by
  refine ⟨Or.inr (Or.inl rfl), ?_⟩
  intro t ht
  obtain ⟨k, _, q, hq, rfl⟩ := mem_inv ht
  exact actor_in_Q hq

/-- The deliverer is not the proposer: everything it does comes after the
proposal. -/
theorem after_proposal : AfterProposal τ delivery := by
  intro t ht htp
  obtain ⟨k, _, q, hq, rfl⟩ := mem_inv (cone_subset t ht)
  have hq2 : q = Acc.c2 := htp
  have hk : 0 < k := by
    by_cases hk0 : k = 0
    · subst hk0
      have hq1 : q = Acc.c1 := by simpa [actors] using hq
      exact absurd (hq2.symm.trans hq1) (by decide)
    · omega
  exact ⟨ev 0 Acc.c1, ev_mem hk (first_actor 0), Lrn.M, rfl⟩

theorem depth_delivery : worldDepth delivery = 4 :=
  Layers.height_time actors label (fun k => ⟨Acc.c1, first_actor k⟩) 3

/-- **Depth four is attained.** A fair execution of the protocol, within its
environment assumptions, with exactly the quorum `{c1, c2, c3}` of `M` live, in
which a delivery for `M` by that quorum, with an honest cone and after a
proposal, has depth exactly `4`. -/
theorem exact_witness :
    ∃ M ∈ protocol.executions, protocol.env M ∧ protocol.fair M ∧
      (∀ p h, IsLive τ M p h ↔ p ∈ Q₀) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] τ.deliver Lrn.M Lrn.M) ∧
        UsesOnly Q₀ d ∧ HonestCone d ∧ AfterProposal τ d ∧ worldDepth d = 4 := by
  have hM₀ : model ∈ protocol.executions := ⟨rules, echoRule⟩
  have henv₀ : protocol.env model := ⟨envM_of_safe safe, rfl, mkModel_corrOf _ _ _ _ _⟩
  obtain ⟨M, hM, hfair, henv, _, _, hlive, hsub, _⟩ :=
    protocol.fair_completion model hM₀ henv₀ Q₀ (fun p _ => seq 4 p)
  exact ⟨M, hM, henv, hfair, hlive, delivery, hsub _ delivery_mem,
    ofEvent_iff.mpr ⟨rfl, hsub _ delivery_mem⟩, uses_only, honest_cone, after_proposal,
    depth_delivery⟩

end Witness

/-! ## Two exposures and a row change -/

/-- `z` and `c3` each propose two values, on two branches. -/
def twoHist : History Acc Ev :=
  unionHist
    (unionHist (singleHist Acc.z (.some (syms.propose Lrn.M)))
      (singleHist Acc.z (.some (syms.propose Lrn.du))))
    (unionHist (singleHist Acc.c3 (.some (syms.propose Lrn.M)))
      (singleHist Acc.c3 (.some (syms.propose Lrn.du))))

theorem mem_twoHist {t : World Acc Ev} :
    t ∈ twoHist.val ↔
      (t = (Acc.z, .some (syms.propose Lrn.M), .mk []) ∨
        t = (Acc.z, .some (syms.propose Lrn.du), .mk [])) ∨
      (t = (Acc.c3, .some (syms.propose Lrn.M), .mk []) ∨
        t = (Acc.c3, .some (syms.propose Lrn.du), .mk [])) := by
  unfold twoHist
  rw [mem_unionHist, mem_unionHist, mem_unionHist, mem_singleHist, mem_singleHist,
    mem_singleHist, mem_singleHist]

/-- **Within the assumptions: two exposures, and a row change.** A history that
satisfies the rules and `EnvM` in which `z` and `c3` are both exposed and `dy`
has left the common row. -/
theorem two_exposed :
    ∃ H : History Acc Ev, Rules syms rho (quo T) row H ∧ EnvM (quo T) row H ∧
      ¬ isSequential (Event := Ev) Acc.z H.val ∧ ¬ isSequential (Event := Ev) Acc.c3 H.val ∧
      ¬ row H.val Lrn.dy ∧ row H.val Lrn.M := by
  have hab : Lrn.M ≠ Lrn.du := by decide
  have hz := not_seq_of_two (p := Acc.z) hab
    (mem_twoHist.mpr (Or.inl (Or.inl rfl))) (mem_twoHist.mpr (Or.inl (Or.inr rfl)))
  have h3 := not_seq_of_two (p := Acc.c3) hab
    (mem_twoHist.mpr (Or.inr (Or.inl rfl))) (mem_twoHist.mpr (Or.inr (Or.inr rfl)))
  -- nobody else acts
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
  refine ⟨twoHist, ?_, envM_of_safe hsafe, hz, h3, fun hr => hz hr.1, trivial⟩
  -- every tuple is a proposal, and the rules ask nothing of a proposal
  apply rules_of_ok
  intro t ht
  rcases mem_twoHist.mp ht with (rfl | rfl) | (rfl | rfl)
  · exact ok_propose distinct rfl
  · exact ok_propose distinct rfl
  · exact ok_propose distinct rfl
  · exact ok_propose distinct rfl

/-! ## Summary -/

/-- **A threshold learner with a row change.** On `TH1`:

1. the protocol is correct, has the scheduling property, covers every
   environment the standard assumption allows, and assumes no more than it does
   about quorums of correlated learners;
2. it has a fair execution, with exactly the quorum `{c1, c2, c3}` of `M` live,
   in which a delivery for `M` by that quorum, with an honest cone and after a
   proposal, has depth `4`;
3. its assumptions admit a history in which two participants are exposed and a
   learner has left the common row. -/
theorem summary :
    (protocol.Correct ∧ protocol.HidingCompletion ∧
      (∀ M : Model (sig Lrn) Acc, M.learner = T → corrOf τ M = rowCorr row → EnvOK τ M →
        protocol.env M) ∧
      ∀ M : Model (sig Lrn) Acc, protocol.env M → EnvOK τ M) ∧
    (∃ M ∈ protocol.executions, protocol.env M ∧ protocol.fair M ∧
      (∀ p h, IsLive τ M p h ↔ p ∈ Q₀) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] τ.deliver Lrn.M Lrn.M) ∧
        UsesOnly Q₀ d ∧ HonestCone d ∧ AfterProposal τ d ∧ worldDepth d = 4) ∧
    (∃ H : History Acc Ev, Rules syms rho (quo T) row H ∧ EnvM (quo T) row H ∧
      ¬ isSequential (Event := Ev) Acc.z H.val ∧ ¬ isSequential (Event := Ev) Acc.c3 H.val ∧
      ¬ row H.val Lrn.dy ∧ row H.val Lrn.M) :=
  ⟨⟨protocol_correct, protocol_hidingCompletion, protocol_covers, protocol_envOK⟩,
    exact_witness, two_exposed⟩

end ModalDistribution.LowerBound.BRM.Threshold
