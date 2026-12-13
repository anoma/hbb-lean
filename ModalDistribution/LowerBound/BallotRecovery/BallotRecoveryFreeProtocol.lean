import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryFreeCompletion
import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryProtocol

/-!
# Ballot recovery with exposures that change no row, as a protocol of the framework

`BallotRecoveryProtocol.lean`, for the rules of `BallotRecoveryFree.lean` and the
assumptions `EnvF`: any number of exposed participants, a common row that
changes at most once.

* `brfProtocol`: the protocol, for quorums `Q`, a common row `row`, and a
  topology `T`. Executions: `Rules` and `BR.EchoRule`. Environment: `EnvF`, the
  topology `T`, the correlation relation `BR.rowCorr row`. Fairness:
  `FairModel`.
* `brfProtocol_hidingCompletion`.
* `brfProtocol_correctOn`, `brfProtocol_correct`.

The vocabulary of the framework is `BR.Symbols.toBase`; the symbol of the
preliminary vote does not appear in it, and `Protocol` does not need it.
-/

namespace ModalDistribution.LowerBound.BRF

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows Delivered time_sub mem_of_acc Terminal IsReal Fair
    rowCorr mkModel mkModel_corrOf mkModel_isLive EchoRule LiveSet)
open scoped Formula PreHistory

set_option autoImplicit false

variable {S : Signature.{0}} {P : Type} [Nonempty P]

/-- A fair model: who is marked live at some time is marked live at the end, the
history is fair for those participants, and they have met their obligations for
the learners in `Λ`. -/
def FairModel (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (τ : ProtocolSignature S)
    (Λ : Set S.Value) (M : Model S P) : Prop :=
  (∀ p h, IsLive τ M p h → IsLive τ M p M.history.val) ∧
    Fair M.history (LiveSet τ M) ∧ Forward σ ρ Q row M.history (LiveSet τ M) Λ

section Protocol

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop}

omit [Nonempty P] in
/-- A proposal satisfies the rules: they ask nothing of it. -/
theorem ok_propose (hd : Distinct σ ρ) {t : World P S.EventType} {v : S.Value}
    (h : t.event = MaybeEvent.some (σ.propose v)) : Ok σ ρ Q row t where
  echoNE := fun {_ x _} hev _ _ _ =>
    (Act.ev_ne_propose hd (a := Act.echo x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  direct? := fun {l x} hev =>
    (Act.ev_ne_propose hd (a := Act.direct l x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  promise? := fun {x} hev =>
    (Act.ev_ne_propose hd (a := Act.promise x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  prelim? := fun {l x} hev =>
    (Act.ev_ne_propose hd (a := Act.prelim l x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  decisive? := fun {l x} hev =>
    (Act.ev_ne_propose hd (a := Act.decisive l x) (MaybeEvent.some.inj (hev.symm.trans h))).elim
  deliver? := fun {l x} hev =>
    (Act.ev_ne_propose hd (a := Act.deliver l x) (MaybeEvent.some.inj (hev.symm.trans h))).elim

/-- **The fair extension, for models.** A history that satisfies the rules and
the assumptions extends to one whose model, with a prescribed live set, is fair.
The new tuples are by live participants, are not proposals, and see of the given
history only tuples in `Vis`. -/
theorem fair_extension (hd : Distinct σ ρ) (lv cr : S.PredSymb) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List S.Value) (T : Topology S P)
    {H₀ : History P S.EventType} (hR : Rules σ ρ Q row H₀) (hE : EchoRule σ H₀)
    (hC : EnvF Q row H₀) (Live : Set P) (Vis : Set (World P S.EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := S.EventType) p H₀.val)
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ H₀.val, t.place ∈ Live → t ∈ Vis) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules σ ρ Q row H' ∧ EchoRule σ H' ∧
      EnvF Q row H' ∧
      FairModel σ ρ Q row (σ.toBase lv cr) (fun l => l ∈ ls)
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
  · show Forward σ ρ Q row H' (LiveSet (σ.toBase lv cr) (mkModel (σ.toBase lv cr) T row H' Live))
      (fun l => l ∈ ls)
    rw [hLS]
    exact hFw
  · exact fun w hw hw0 =>
      ⟨(hps _).mp (hnew w hw hw0).1, (hnew w hw hw0).2.1, (hnew w hw hw0).2.2.2⟩

variable (σ) (ρ) (Q) (row)

/-- **The rules as a protocol.** -/
def brfProtocol (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    Protocol S P (σ.toBase lv cr) where
  executions := fun M => Rules σ ρ Q row M.history ∧ EchoRule σ M.history
  env := fun M => EnvF Q row M.history ∧ M.learner = T ∧
    corrOf (σ.toBase lv cr) M = rowCorr row
  fair := FairModel σ ρ Q row (σ.toBase lv cr) (fun l => l ∈ ls)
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
        have hM'' : Rules σ ρ Q row M'.history ∧ EchoRule σ M'.history := hM'
        exact hM''.1.ok htM'
    · obtain ⟨M', hM', _, _, htM'⟩ := h t ht _ hev
      have hM'' : Rules σ ρ Q row M'.history ∧ EchoRule σ M'.history := hM'
      exact hM''.2 t x htM' hev
  propose_free := by
    intro M M' hM _ _ w v hev hiff
    have hM₀ : Rules σ ρ Q row M.history ∧ EchoRule σ M.history := hM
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
    have hM₀ : Rules σ ρ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨H', hsub, hR', hE', hC', hF, hnew⟩ := fair_extension hd lv cr participants hall ls T
      hM₀.1 hM₀.2 henv.1 Live (fun _ => True) hLive (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial)
    exact ⟨mkModel (σ.toBase lv cr) T row H' Live, ⟨hR', hE'⟩, hF,
      ⟨hC', rfl, mkModel_corrOf _ T row H' Live⟩, henv.2.1.symm,
      (mkModel_corrOf _ T row H' Live).trans henv.2.2.symm,
      fun p h => mkModel_isLive _ T row H' Live p h, hsub,
      fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩⟩

variable {σ ρ Q row}

/-- The protocol has the scheduling property of `OneRound.lean`: the live
participants can finish while seeing of the given execution only a prescribed
part. -/
theorem brfProtocol_hidingCompletion (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    (brfProtocol σ ρ Q row lv cr hd T participants hall ls).HidingCompletion := by
  intro M hM henv Live Vis hLive hdown hvis
  have hM₀ : Rules σ ρ Q row M.history ∧ EchoRule σ M.history := hM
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
theorem brfProtocol_correctOn (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value)
    (hTQ : ∀ (l : S.Value) (O : Set P), O ∈ (T l).quorums → ∀ m, m ∈ Q l → m ∈ O) :
    HBB4.Local.CorrectOn (brfProtocol σ ρ Q row lv cr hd T participants hall ls)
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
    have hM₀ : Rules σ ρ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨t, ht, hsat⟩ := hv
    obtain ⟨t', ht', hsat'⟩ := hu
    exact agreement_events hM₀.1 henv.1 (corr_end henv.2.2 hab) ht ht'
      (ofEvent_iff.mp hsat).1 (ofEvent_iff.mp hsat').1
  · intro M hM henv hfair l v hl hQ hU hO p hp
    have hM₀ : Rules σ ρ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨v₀, _, huniq₀⟩ := hU
    obtain ⟨e, he, hel, s, hs, hsat⟩ := hO
    have hsM : s ∈ M.history.val := (ofEvent_iff.mp hsat).2
    have hvv₀ : v = v₀ := huniq₀ v ⟨s, hsM, hsat⟩
    have huniq : ∀ {s' : World P S.EventType} {y : S.Value}, s' ∈ M.history.val →
        s'.event = MaybeEvent.some (σ.propose y) → y = v := by
      intro s' y hs' hev'
      rw [hvv₀]
      exact huniq₀ y ⟨s', hs', ofEvent_iff.mpr ⟨hev', hs'⟩⟩
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessOne hM₀.1 henv.1
      (fun ht hev => hM₀.2 _ _ ht hev) hfair.2.1 hfair.2.2 @huniq
      ⟨e, s, he, hfair.1 _ _ hel, hs, (ofEvent_iff.mp hsat).1⟩ hl
      (live_quorum henv.2.1 hQ) (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩
  · intro M hM henv hfair a b v hb hab hQ hD p hp
    have hM₀ : Rules σ ρ Q row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨t, ht, hsat⟩ := hD
    have hdel : Delivered σ Q M.history.val a v :=
      (hM₀.1.deliver? ht (ofEvent_iff.mp hsat).1).mono (time_sub ht)
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessTwo hM₀.1 henv.1 hfair.2.1
      hfair.2.2 (corr_end henv.2.2 hab) hdel hb (live_quorum henv.2.1 hQ) (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩

/-- When the list has every value, the protocol is correct in the sense of
`Statement.lean`. -/
theorem brfProtocol_correct (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value)
    (hls : ∀ l, l ∈ ls)
    (hTQ : ∀ (l : S.Value) (O : Set P), O ∈ (T l).quorums → ∀ m, m ∈ Q l → m ∈ O) :
    (brfProtocol σ ρ Q row lv cr hd T participants hall ls).Correct := by
  obtain ⟨h₁, h₂, h₃⟩ := brfProtocol_correctOn (σ := σ) (ρ := ρ) (Q := Q) (row := row) lv cr hd T
    participants hall ls hTQ
  exact ⟨h₁, fun M hM he hf l v => h₂ M hM he hf l v (hls l),
    fun M hM he hf a b v => h₃ M hM he hf a b v (hls b)⟩

end Protocol

end ModalDistribution.LowerBound.BRF
