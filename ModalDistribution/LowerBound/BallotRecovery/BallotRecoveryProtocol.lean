import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryCompletion
import ModalDistribution.LowerBound.HBB4Analysis.LocalCompletion
import ModalDistribution.LowerBound.FuseLowerBound.OneRound
import ModalDistribution.LowerBound.FuseLowerBound.Theorem

/-!
# Ballot recovery with budget one as a protocol of the framework

`Statement.lean` says what a protocol is: a set of executions closed under
grafting and under adding proposals, environment assumptions, a notion of
fairness, and fair completion. This file shows that the BR rules of
`BallotRecovery.lean` are one, so that the correctness properties, the depth
vocabulary and the lower-bound theorems of the framework speak about them.

* `brProtocol`: the protocol, for quorums `Q`, a common row `row`, and a
  topology `T`. Its executions are the models whose history satisfies the rules
  (`Rules`, and `EchoRule`: an echo has its proposal in its past). Its
  environment assumptions are `EnvC` for the history, the topology `T`, and the
  correlation relation with one common row, `rowCorr row`. A model is fair when
  its history is fair and meets the obligations, for the participants it marks
  live (`FairModel`).
* `brProtocol_hidingCompletion`: it has the scheduling property of
  `OneRound.lean`.
* `brProtocol_correctOn`, `brProtocol_correct`: Agreement, and both liveness
  properties for the learners of a given list; `Protocol.Correct` when the list
  has every value.

The participants are given as a list, as in the other protocol constructions of
this development: a fair history has an observation by every live participant.

`BallotRecoveryFuse.lean` instantiates this on the fuse topology with two fuses.
-/

namespace ModalDistribution.LowerBound.BR

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open scoped Formula PreHistory

set_option autoImplicit false

variable {S : Signature.{0}} {P : Type} [Nonempty P]

/-! ## Vocabulary and models -/

/-- The vocabulary of the framework read off the BR symbols and two predicate
symbols. The framework's `voteSymb` is not used by `Protocol`; it lists the
direct vote, the promise and the decisive vote. -/
def Symbols.toBase (σ : Symbols S) (lv cr : S.PredSymb) : ProtocolSignature S where
  liveSymb := lv
  correlationSymb := cr
  proposeSymb := σ.proposeSymb
  echoSymb := σ.echoSymb
  voteSymb := fun n =>
    match n with
    | 0 => σ.directSymb
    | 1 => σ.promiseSymb
    | _ => σ.decisiveSymb
  deliverSymb := σ.deliverSymb

/-- The correlation relation with one common row: two learners are correlated
when they are equal or both in the row. -/
def rowCorr (row : PreHistory P S.EventType → S.Value → Prop) : Correlation S P :=
  fun _ h a b => a = b ∨ (row h a ∧ row h b)

/-- The model with a given history and live set, on the topology `T` with the
correlation relation `rowCorr row`. -/
def mkModel (τ : ProtocolSignature S) (T : Topology S P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H : History P S.EventType)
    (Live : Set P) : Model S P where
  history := H
  predInterp := fun p h => fun x =>
    (x = ⟨τ.liveSymb, []⟩ ∧ p ∈ Live) ∨
      ∃ a b, x = ⟨τ.correlationSymb, [a, b]⟩ ∧ rowCorr row p h a b
  learner := T

theorem mkModel_corrOf (τ : ProtocolSignature S) (T : Topology S P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H : History P S.EventType)
    (Live : Set P) : corrOf τ (mkModel τ T row H Live) = rowCorr row := by
  funext p h a b
  apply propext
  change ((⟨τ.correlationSymb, [a, b]⟩ : S.AtomicPredType) = ⟨τ.liveSymb, []⟩ ∧ p ∈ Live) ∨
    (∃ a' b', (⟨τ.correlationSymb, [a, b]⟩ : S.AtomicPredType) = ⟨τ.correlationSymb, [a', b']⟩ ∧
      rowCorr row p h a' b') ↔ rowCorr row p h a b
  constructor
  · rintro (⟨h1, _⟩ | ⟨a', b', h1, h2⟩)
    · exact absurd (congrArg Signature.AtomicPred.args h1) (by simp)
    · have := congrArg Signature.AtomicPred.args h1
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      exact h2
  · intro h1; exact Or.inr ⟨a, b, rfl, h1⟩

theorem mkModel_isLive (τ : ProtocolSignature S) (T : Topology S P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H : History P S.EventType)
    (Live : Set P) (p : P) (h : PreHistory P S.EventType) :
    IsLive τ (mkModel τ T row H Live) p h ↔ p ∈ Live := by
  change ((⟨τ.liveSymb, []⟩ : S.AtomicPredType) = ⟨τ.liveSymb, []⟩ ∧ p ∈ Live) ∨
    (∃ a' b', (⟨τ.liveSymb, []⟩ : S.AtomicPredType) = ⟨τ.correlationSymb, [a', b']⟩ ∧
      rowCorr row p h a' b') ↔ p ∈ Live
  constructor
  · rintro (⟨_, h1⟩ | ⟨a', b', h1, _⟩)
    · exact h1
    · exact absurd (congrArg Signature.AtomicPred.args h1) (by simp)
  · intro h1; exact Or.inl ⟨rfl, h1⟩

/-! ## Executions and fairness -/

section Defs

variable (σ : Symbols S) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- An echo has its proposal in its past. -/
def EchoRule (H : History P S.EventType) : Prop :=
  ∀ (t : World P S.EventType) (x : S.Value), t ∈ H.val →
    t.event = MaybeEvent.some (σ.echo x) →
    ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x)

/-- The participants a model marks live at the end. -/
def LiveSet (τ : ProtocolSignature S) (M : Model S P) : Set P :=
  fun p => IsLive τ M p M.history.val

/-- A fair model: who is marked live at some time is marked live at the end, the
history is fair for those participants, and they have met their obligations for
the learners in `Λ`. -/
def FairModel (τ : ProtocolSignature S) (Λ : Set S.Value) (M : Model S P) : Prop :=
  (∀ p h, IsLive τ M p h → IsLive τ M p M.history.val) ∧
    Fair M.history (LiveSet τ M) ∧ Forward σ Q row M.history (LiveSet τ M) Λ

end Defs

section Protocol

variable {σ : Symbols S} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop}

omit [Nonempty P] in
/-- A proposal satisfies the rules: they ask nothing of it. -/
theorem ok_propose (hd : Distinct σ) {t : World P S.EventType} {v : S.Value}
    (h : t.event = MaybeEvent.some (σ.propose v)) : Ok σ Q row t where
  echoNE := fun {_ x _} hev _ _ _ =>
    (Act.ev_ne_propose hd (a := Act.echo x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  direct? := fun {l x} hev =>
    (Act.ev_ne_propose hd (a := Act.direct l x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  promise? := fun {x} hev =>
    (Act.ev_ne_propose hd (a := Act.promise x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  decisive? := fun {l x} hev =>
    (Act.ev_ne_propose hd (a := Act.decisive l x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  deliver? := fun {l x} hev =>
    (Act.ev_ne_propose hd (a := Act.deliver l x) (MaybeEvent.some.inj (hev.symm.trans h))).elim

/-- **The fair extension, for models.** A history that satisfies the rules and
the assumptions extends to one whose model, with a prescribed live set, is fair.
The new tuples are by live participants, are not proposals, and see of the given
history only tuples in `Vis`. -/
theorem fair_extension (hd : Distinct σ) (lv cr : S.PredSymb) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List S.Value) (T : Topology S P)
    {H₀ : History P S.EventType} (hR : Rules σ Q row H₀) (hE : EchoRule σ H₀)
    (hC : EnvC Q row H₀) (Live : Set P) (Vis : Set (World P S.EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := S.EventType) p H₀.val)
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ H₀.val, t.place ∈ Live → t ∈ Vis) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules σ Q row H' ∧ EchoRule σ H' ∧
      EnvC Q row H' ∧
      FairModel σ Q row (σ.toBase lv cr) (fun l => l ∈ ls)
        (mkModel (σ.toBase lv cr) T row H' Live) ∧
      ∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ MaybeEvent.some (σ.propose v)) ∧
        ∀ u : World P S.EventType, u ≪ w → u ∈ H₀.val → u ∈ Vis := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hall p, h⟩⟩
  obtain ⟨H', hsub, hR', hC', hF, hFw, _, hnew⟩ := completion hd hR hC ps
    (fun p hp => hlive p ((hps p).mp hp)) ls Vis hdown
    (fun t ht htp => hvis t ht ((hps _).mp htp))
  have hLS : LiveSet (σ.toBase lv cr) (mkModel (σ.toBase lv cr) T row H' Live) =
      (fun p => p ∈ ps) :=
    funext fun p => propext ((mkModel_isLive _ T row H' Live p _).trans (hps p).symm)
  refine ⟨H', hsub, hR', ?_, hC', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t x ht hev
    exact Classical.byCases (fun h0 : t ∈ H₀.val => hE t x h0 hev)
      (fun hn => (hnew t ht hn).2.2.1 x hev)
  · exact fun p h hl =>
      (mkModel_isLive _ T row H' Live p _).mpr ((mkModel_isLive _ T row H' Live p h).mp hl)
  · show Fair H' (LiveSet (σ.toBase lv cr) (mkModel (σ.toBase lv cr) T row H' Live))
    rw [hLS]
    exact hF
  · show Forward σ Q row H' (LiveSet (σ.toBase lv cr) (mkModel (σ.toBase lv cr) T row H' Live))
      (fun l => l ∈ ls)
    rw [hLS]
    exact hFw
  · exact fun w hw hw0 =>
      ⟨(hps _).mp (hnew w hw hw0).1, (hnew w hw hw0).2.1, (hnew w hw hw0).2.2.2⟩

variable (σ) (Q) (row)

/-- **The BR rules as a protocol.** -/
def brProtocol (lv cr : S.PredSymb) (hd : Distinct σ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    Protocol S P (σ.toBase lv cr) where
  executions := fun M => Rules σ Q row M.history ∧ EchoRule σ M.history
  env := fun M => EnvC Q row M.history ∧ M.learner = T ∧
    corrOf (σ.toBase lv cr) M = rowCorr row
  fair := FairModel σ Q row (σ.toBase lv cr) (fun l => l ∈ ls)
  fair_sequential := fun _ hf p hl => hf.2.1.seq p hl
  fair_observes := by
    intro M hf p hl w hw E hE hlw
    obtain ⟨t, ht, htp⟩ := hf.2.1.terminal p hl
    have hwt : w ≪ t := hf.2.1.sees ht (by rw [htp]; exact hl) hw (hf.1 _ _ hlw) ⟨E, hE⟩
    exact ⟨t, ht.1, htp, w, hwt, ofEvent_iff.mpr ⟨hE, hw⟩⟩
  local_closure := by
    intro M h
    refine ⟨rules_of_ok fun t ht => ?_, fun t x ht hev => ?_⟩
    · cases hte : t.event with
      | none => exact ok_null hte
      | some e =>
        obtain ⟨M', hM', _, _, htM'⟩ := h t ht e hte
        have hM'' : Rules σ Q row M'.history ∧ EchoRule σ M'.history := hM'
        exact hM''.1.ok htM'
    · obtain ⟨M', hM', _, _, htM'⟩ := h t ht _ hev
      have hM'' : Rules σ Q row M'.history ∧ EchoRule σ M'.history := hM'
      exact hM''.2 t x htM' hev
  propose_free := by
    intro M M' hM _ _ w v hev hiff
    have hM₀ : Rules σ Q row M.history ∧ EchoRule σ M.history := hM
    refine ⟨rules_of_ok fun t ht => ?_, fun t x ht hte => ?_⟩
    · rcases (hiff t).mp ht with h | rfl
      · exact hM₀.1.ok h
      · exact ok_propose hd hev
    · rcases (hiff t).mp ht with h | rfl
      · exact hM₀.2 t x h hte
      · exact (Act.ev_ne_propose hd (a := Act.echo x)
          (MaybeEvent.some.inj (hte.symm.trans hev))).elim
  fair_completion := by
    intro M hM henv Live hLive
    have hM₀ : Rules σ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨H', hsub, hR', hE', hC', hF, hnew⟩ := fair_extension hd lv cr participants hall ls T
      hM₀.1 hM₀.2 henv.1 Live (fun _ => True) hLive (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial)
    exact ⟨mkModel (σ.toBase lv cr) T row H' Live, ⟨hR', hE'⟩, hF,
      ⟨hC', rfl, mkModel_corrOf _ T row H' Live⟩, henv.2.1.symm,
      (mkModel_corrOf _ T row H' Live).trans henv.2.2.symm,
      fun p h => mkModel_isLive _ T row H' Live p h, hsub,
      fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩⟩

variable {σ Q row}

/-- The protocol has the scheduling property of `OneRound.lean`: the live
participants can finish while seeing of the given execution only a prescribed
part. -/
theorem brProtocol_hidingCompletion (lv cr : S.PredSymb) (hd : Distinct σ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    (brProtocol σ Q row lv cr hd T participants hall ls).HidingCompletion := by
  intro M hM henv Live Vis hLive hdown hvis
  have hM₀ : Rules σ Q row M.history ∧ EchoRule σ M.history := hM
  obtain ⟨H', hsub, hR', hE', hC', hF, hnew⟩ := fair_extension hd lv cr participants hall ls T
    hM₀.1 hM₀.2 henv.1 Live Vis hLive hdown hvis
  exact ⟨mkModel (σ.toBase lv cr) T row H' Live, ⟨hR', hE'⟩, hF,
    ⟨hC', rfl, mkModel_corrOf _ T row H' Live⟩, henv.2.1.symm,
    (mkModel_corrOf _ T row H' Live).trans henv.2.2.symm,
    fun p h => mkModel_isLive _ T row H' Live p h, hsub,
    fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.2⟩⟩

/-! ## Correctness -/

/-- Agreement, and both liveness properties for the learners in `ls`, when every
quorum of `l` in the topology contains `Q l`. -/
theorem brProtocol_correctOn (lv cr : S.PredSymb) (hd : Distinct σ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value)
    (hTQ : ∀ (l : S.Value) (O : Set P), O ∈ (T l).quorums → ∀ m, m ∈ Q l → m ∈ O) :
    HBB4.Local.CorrectOn (brProtocol σ Q row lv cr hd T participants hall ls)
      (fun l => l ∈ ls) := by
  -- correlation at the end is "equal, or both in the common row"
  have corr_end : ∀ {M : Model S P}, corrOf (σ.toBase lv cr) M = rowCorr row → ∀ {a b : S.Value},
      (∀ p, Correlated M (σ.toBase lv cr).correlationSymb (finalWorld M p) a b) →
      a = b ∨ (row M.history.val a ∧ row M.history.val b) := by
    intro M hκ a b hab
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    have h2 : corrOf (σ.toBase lv cr) M p M.history.val a b := hab p
    rw [hκ] at h2
    exact h2
  -- a live quorum of the topology makes the quorum of the rules live
  have live_quorum : ∀ {M : Model S P}, M.learner = T → ∀ {l : S.Value},
      (∃ O ∈ (M.learner l).quorums, ∀ p ∈ O, ⟪finalWorld M p⟫ ⊨[M] (σ.toBase lv cr).live) →
      ∀ m, m ∈ Q l → m ∈ LiveSet (σ.toBase lv cr) M := by
    intro M hT l ⟨O, hO, hOl⟩ m hm
    rw [hT] at hO
    exact hOl m (hTQ l O hO m hm)
  refine ⟨?_, ?_, ?_⟩
  · intro M hM henv a b v u hab hv hu
    have hM₀ : Rules σ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨t, ht, hsat⟩ := hv
    obtain ⟨t', ht', hsat'⟩ := hu
    exact agreement_events hM₀.1 henv.1.toEnv (corr_end henv.2.2 hab) ht ht'
      (ofEvent_iff.mp hsat).1 (ofEvent_iff.mp hsat').1
  · intro M hM henv hfair l v hl hQ hU hO p hp
    have hM₀ : Rules σ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨v₀, _, huniq₀⟩ := hU
    obtain ⟨e, he, hel, s, hs, hsat⟩ := hO
    have hsM : s ∈ M.history.val := (ofEvent_iff.mp hsat).2
    have hvv₀ : v = v₀ := huniq₀ v ⟨s, hsM, hsat⟩
    have huniq : ∀ {s' : World P S.EventType} {y : S.Value}, s' ∈ M.history.val →
        s'.event = MaybeEvent.some (σ.propose y) → y = v := by
      intro s' y hs' hev'
      rw [hvv₀]
      exact huniq₀ y ⟨s', hs', ofEvent_iff.mpr ⟨hev', hs'⟩⟩
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessOne hM₀.1 henv.1.toEnv
      (fun ht hev => hM₀.2 _ _ ht hev) hfair.2.1 hfair.2.2 @huniq
      ⟨e, s, he, hfair.1 _ _ hel, hs, (ofEvent_iff.mp hsat).1⟩ hl
      (live_quorum henv.2.1 hQ) (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩
  · intro M hM henv hfair a b v hb hab hQ hD p hp
    have hM₀ : Rules σ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨t, ht, hsat⟩ := hD
    have hdel : Delivered σ Q M.history.val a v :=
      (hM₀.1.deliver? ht (ofEvent_iff.mp hsat).1).mono (time_sub ht)
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessTwo hM₀.1 henv.1.toEnv henv.1.toEnvL hfair.2.1
      hfair.2.2 (corr_end henv.2.2 hab) hdel hb (live_quorum henv.2.1 hQ) (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩

/-- When the list has every value, the protocol is correct in the sense of
`Statement.lean`. -/
theorem brProtocol_correct (lv cr : S.PredSymb) (hd : Distinct σ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value)
    (hls : ∀ l, l ∈ ls)
    (hTQ : ∀ (l : S.Value) (O : Set P), O ∈ (T l).quorums → ∀ m, m ∈ Q l → m ∈ O) :
    (brProtocol σ Q row lv cr hd T participants hall ls).Correct := by
  obtain ⟨h₁, h₂, h₃⟩ := brProtocol_correctOn (σ := σ) (Q := Q) (row := row) lv cr hd T
    participants hall ls hTQ
  exact ⟨h₁, fun M hM he hf l v => h₂ M hM he hf l v (hls l),
    fun M hM he hf a b v => h₃ M hM he hf a b v (hls b)⟩

end Protocol

end ModalDistribution.LowerBound.BR
