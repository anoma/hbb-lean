import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryRoundsCompletion
import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryProtocol

/-!
# Ballot recovery for `B` row changes, as a protocol of the framework

`BallotRecoveryFreeProtocol.lean`, for the rules of `BallotRecoveryRounds.lean`
and the assumptions `EnvK`: any number of exposed participants, a common row
that changes at most `b + 1` times.

* `brkProtocol`: the protocol, for a number of rounds, quorums `Q`, a common
  row `row` with its rank `rk`, and a topology `T`. Executions: `Rules` and
  `BR.EchoRule`. Environment: `EnvK`, the topology `T`, the correlation relation
  `BR.rowCorr row`. Fairness: `FairModel`.
* `brkProtocol_hidingCompletion`.
* `brkProtocol_correctOn`, `brkProtocol_correct`.

The vocabulary of the framework is `BR.Symbols.toBase` of `Syms.base`.
-/

namespace ModalDistribution.LowerBound.BRK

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
def FairModel (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (ψ : ProtocolSignature S)
    (Λ : Set S.Value) (M : Model S P) : Prop :=
  (∀ p h, IsLive ψ M p h → IsLive ψ M p M.history.val) ∧
    Fair M.history (LiveSet ψ M) ∧ Forward τ b Q row M.history (LiveSet ψ M) Λ

section Protocol

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}

omit [Nonempty P] in
/-- A proposal satisfies the rules: they ask nothing of it. -/
theorem ok_propose (hd : Distinct τ) {t : World P S.EventType} {v : S.Value}
    (h : t.event = MaybeEvent.some ((τ.base b).propose v)) : Ok τ b Q row t where
  echoNE := fun {_ x _} hev _ _ _ =>
    (Act.ev_ne_propose hd (b := b) (a := Act.echo x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim
  dirNP := fun {i l x} hev =>
    (Act.ev_ne_propose hd (b := b) (a := Act.dir i l x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim
  dir0? := fun {l x} hev =>
    (Act.ev_ne_propose hd (b := b) (a := Act.dir 0 l x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim
  dirS? := fun {i l x} hev =>
    (Act.ev_ne_propose hd (b := b) (a := Act.dir (i + 1) l x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim
  promise? := fun {x} hev =>
    (Act.ev_ne_propose hd (b := b) (a := Act.promise x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim
  rcvAll := fun {j l x} hev =>
    (Act.ev_ne_propose hd (b := b) (a := Act.rcv j l x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim
  rcvS? := fun {j l x} hev =>
    (Act.ev_ne_propose hd (b := b) (a := Act.rcv (j + 1) l x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim
  deliver? := fun {l x} hev =>
    (Act.ev_ne_propose hd (b := b) (a := Act.deliver l x)
      (MaybeEvent.some.inj (hev.symm.trans h))).elim

/-- **The fair extension, for models.** A history that satisfies the rules and
the assumptions extends to one whose model, with a prescribed live set, is fair.
The new tuples are by live participants, are not proposals, and see of the given
history only tuples in `Vis`. -/
theorem fair_extension (hd : Distinct τ) (lv cr : S.PredSymb) (participants : List P)
    (hall : ∀ p, p ∈ participants) (ls : List S.Value) (T : Topology S P)
    {H₀ : History P S.EventType} (hR : Rules τ b Q row H₀) (hE : EchoRule (τ.base b) H₀)
    (hC : EnvK b Q row rk H₀) (Live : Set P) (Vis : Set (World P S.EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := S.EventType) p H₀.val)
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ H₀.val, t.place ∈ Live → t ∈ Vis) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules τ b Q row H' ∧ EchoRule (τ.base b) H' ∧
      EnvK b Q row rk H' ∧
      FairModel τ b Q row ((τ.base b).toBase lv cr) (fun l => l ∈ ls)
        (mkModel ((τ.base b).toBase lv cr) T row H' Live) ∧
      ∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ MaybeEvent.some ((τ.base b).propose v)) ∧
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
  have hLS : LiveSet ((τ.base b).toBase lv cr) (mkModel ((τ.base b).toBase lv cr) T row H' Live) =
      (fun p => p ∈ ps) :=
    funext fun p => propext ((mkModel_isLive _ T row H' Live p _).trans (hps p).symm)
  refine ⟨H', hsub, hR', ?_, hC', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t x ht hev
    exact Classical.byCases (fun h0 : t ∈ H₀.val => hE t x h0 hev)
      (fun hn => (hnew t ht hn).2.2.1 x hev)
  · exact fun p h hl =>
      (mkModel_isLive _ T row H' Live p _).mpr ((mkModel_isLive _ T row H' Live p h).mp hl)
  · show Fair H' (LiveSet ((τ.base b).toBase lv cr) (mkModel ((τ.base b).toBase lv cr) T row H' Live))
    rw [hLS]
    exact hF
  · show Forward τ b Q row H' (LiveSet ((τ.base b).toBase lv cr) (mkModel ((τ.base b).toBase lv cr) T row H' Live))
      (fun l => l ∈ ls)
    rw [hLS]
    exact hFw
  · exact fun w hw hw0 =>
      ⟨(hps _).mp (hnew w hw hw0).1, (hnew w hw hw0).2.1, (hnew w hw hw0).2.2.2⟩

variable (τ) (b) (Q) (row) (rk)

/-- **The rules as a protocol.** -/
def brkProtocol (lv cr : S.PredSymb) (hd : Distinct τ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    Protocol S P ((τ.base b).toBase lv cr) where
  executions := fun M => Rules τ b Q row M.history ∧ EchoRule (τ.base b) M.history
  env := fun M => EnvK b Q row rk M.history ∧ M.learner = T ∧
    corrOf ((τ.base b).toBase lv cr) M = rowCorr row
  fair := FairModel τ b Q row ((τ.base b).toBase lv cr) (fun l => l ∈ ls)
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
        have hM'' : Rules τ b Q row M'.history ∧ EchoRule (τ.base b) M'.history := hM'
        exact hM''.1.ok htM'
    · obtain ⟨M', hM', _, _, htM'⟩ := h t ht _ hev
      have hM'' : Rules τ b Q row M'.history ∧ EchoRule (τ.base b) M'.history := hM'
      exact hM''.2 t x htM' hev
  propose_free := by
    intro M M' hM _ _ w v hev hiff
    have hM₀ : Rules τ b Q row M.history ∧ EchoRule (τ.base b) M.history := hM
    refine ⟨rules_of_ok fun t ht => ?_, fun t x ht hte => ?_⟩
    · rcases (hiff t).mp ht with h | rfl
      · exact hM₀.1.ok h
      · exact ok_propose hd hev
    · rcases (hiff t).mp ht with h | rfl
      · exact hM₀.2 t x h hte
      · exact (Act.ev_ne_propose hd (b := b) (a := Act.echo x)
          (MaybeEvent.some.inj (hte.symm.trans hev))).elim
  fair_completion := by
    intro M hM henv Live hLive
    have hM₀ : Rules τ b Q row M.history ∧ EchoRule (τ.base b) M.history := hM
    obtain ⟨H', hsub, hR', hE', hC', hF, hnew⟩ := fair_extension hd lv cr participants hall ls T
      hM₀.1 hM₀.2 henv.1 Live (fun _ => True) hLive (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial)
    exact ⟨mkModel ((τ.base b).toBase lv cr) T row H' Live, ⟨hR', hE'⟩, hF,
      ⟨hC', rfl, mkModel_corrOf _ T row H' Live⟩, henv.2.1.symm,
      (mkModel_corrOf _ T row H' Live).trans henv.2.2.symm,
      fun p h => mkModel_isLive _ T row H' Live p h, hsub,
      fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩⟩

variable {τ b Q row rk}

/-- The protocol has the scheduling property of `OneRound.lean`: the live
participants can finish while seeing of the given execution only a prescribed
part. -/
theorem brkProtocol_hidingCompletion (lv cr : S.PredSymb) (hd : Distinct τ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    (brkProtocol τ b Q row rk lv cr hd T participants hall ls).HidingCompletion := by
  intro M hM henv Live Vis hLive hdown hvis
  have hM₀ : Rules τ b Q row M.history ∧ EchoRule (τ.base b) M.history := hM
  obtain ⟨H', hsub, hR', hE', hC', hF, hnew⟩ := fair_extension hd lv cr participants hall ls T
    hM₀.1 hM₀.2 henv.1 Live Vis hLive hdown hvis
  exact ⟨mkModel ((τ.base b).toBase lv cr) T row H' Live, ⟨hR', hE'⟩, hF,
    ⟨hC', rfl, mkModel_corrOf _ T row H' Live⟩, henv.2.1.symm,
    (mkModel_corrOf _ T row H' Live).trans henv.2.2.symm,
    fun p h => mkModel_isLive _ T row H' Live p h, hsub,
    fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.2⟩⟩

/-! ## Correctness -/

/-- Agreement, and both liveness properties for the learners in `ls`, when every
quorum of `l` in the topology contains `Q l`. -/
theorem brkProtocol_correctOn (lv cr : S.PredSymb) (hd : Distinct τ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value)
    (hTQ : ∀ (l : S.Value) (O : Set P), O ∈ (T l).quorums → ∀ m, m ∈ Q l → m ∈ O) :
    HBB4.Local.CorrectOn (brkProtocol τ b Q row rk lv cr hd T participants hall ls)
      (fun l => l ∈ ls) := by
  -- correlation at the end is "equal, or both in the common row"
  have corr_end : ∀ {M : Model S P}, corrOf ((τ.base b).toBase lv cr) M = rowCorr row → ∀ {a c : S.Value},
      (∀ p, Correlated M ((τ.base b).toBase lv cr).correlationSymb (finalWorld M p) a c) →
      a = c ∨ (row M.history.val a ∧ row M.history.val c) := by
    intro M hκ a c hab
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    have h2 : corrOf ((τ.base b).toBase lv cr) M p M.history.val a c := hab p
    rw [hκ] at h2
    exact h2
  -- a live quorum of the topology makes the quorum of the rules live
  have live_quorum : ∀ {M : Model S P}, M.learner = T → ∀ {l : S.Value},
      (∃ O ∈ (M.learner l).quorums, ∀ p ∈ O, ⟪finalWorld M p⟫ ⊨[M] ((τ.base b).toBase lv cr).live) →
      ∀ m, m ∈ Q l → m ∈ LiveSet ((τ.base b).toBase lv cr) M := by
    intro M hT l ⟨O, hO, hOl⟩ m hm
    rw [hT] at hO
    exact hOl m (hTQ l O hO m hm)
  refine ⟨?_, ?_, ?_⟩
  · intro M hM henv a c v u hab hv hu
    have hM₀ : Rules τ b Q row M.history ∧ EchoRule (τ.base b) M.history := hM
    obtain ⟨t, ht, hsat⟩ := hv
    obtain ⟨t', ht', hsat'⟩ := hu
    exact agreement_events hM₀.1 henv.1 (corr_end henv.2.2 hab) ht ht'
      (ofEvent_iff.mp hsat).1 (ofEvent_iff.mp hsat').1
  · intro M hM henv hfair l v hl hQ hU hO p hp
    have hM₀ : Rules τ b Q row M.history ∧ EchoRule (τ.base b) M.history := hM
    obtain ⟨v₀, _, huniq₀⟩ := hU
    obtain ⟨e, he, hel, s, hs, hsat⟩ := hO
    have hsM : s ∈ M.history.val := (ofEvent_iff.mp hsat).2
    have hvv₀ : v = v₀ := huniq₀ v ⟨s, hsM, hsat⟩
    have huniq : ∀ {s' : World P S.EventType} {y : S.Value}, s' ∈ M.history.val →
        s'.event = MaybeEvent.some ((τ.base b).propose y) → y = v := by
      intro s' y hs' hev'
      rw [hvv₀]
      exact huniq₀ y ⟨s', hs', ofEvent_iff.mpr ⟨hev', hs'⟩⟩
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessOne hM₀.1 henv.1
      (fun ht hev => hM₀.2 _ _ ht hev) hfair.2.1 hfair.2.2 @huniq
      ⟨e, s, he, hfair.1 _ _ hel, hs, (ofEvent_iff.mp hsat).1⟩ hl
      (live_quorum henv.2.1 hQ) (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩
  · intro M hM henv hfair a c v hc hab hQ hD p hp
    have hM₀ : Rules τ b Q row M.history ∧ EchoRule (τ.base b) M.history := hM
    obtain ⟨t, ht, hsat⟩ := hD
    have hdel : Delivered (τ.base b) Q M.history.val a v :=
      (hM₀.1.deliver? ht (ofEvent_iff.mp hsat).1).mono (time_sub ht)
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessTwo hM₀.1 henv.1 hfair.2.1
      hfair.2.2 (corr_end henv.2.2 hab) hdel hc (live_quorum henv.2.1 hQ) (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩

/-- When the list has every value, the protocol is correct in the sense of
`Statement.lean`. -/
theorem brkProtocol_correct (lv cr : S.PredSymb) (hd : Distinct τ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value)
    (hls : ∀ l, l ∈ ls)
    (hTQ : ∀ (l : S.Value) (O : Set P), O ∈ (T l).quorums → ∀ m, m ∈ Q l → m ∈ O) :
    (brkProtocol τ b Q row rk lv cr hd T participants hall ls).Correct := by
  obtain ⟨h₁, h₂, h₃⟩ := brkProtocol_correctOn (τ := τ) (b := b) (Q := Q) (row := row) (rk := rk) lv cr hd T
    participants hall ls hTQ
  exact ⟨h₁, fun M hM he hf l v => h₂ M hM he hf l v (hls l),
    fun M hM he hf a c v => h₃ M hM he hf a c v (hls c)⟩

end Protocol

end ModalDistribution.LowerBound.BRK
