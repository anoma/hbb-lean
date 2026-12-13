import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryQuorumsCompletion
import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryFreeProtocol

/-!
# Ballot recovery for learners with several quorums, as a protocol of the framework

`BallotRecoveryFreeProtocol.lean`, for the rules of `BallotRecoveryQuorums.lean`
and the assumptions `EnvM`. The quorums of the rules are the quorums of the
topology, `quo T`: nothing relates a learner to one distinguished quorum.

* `brmProtocol`: the protocol, for a common row `row` and a topology `T`.
  Executions: `Rules` and `BR.EchoRule`. Environment: `EnvM`, the topology `T`,
  the correlation relation `BR.rowCorr row`. Fairness: `FairModel`.
* `brmProtocol_hidingCompletion`.
* `brmProtocol_correctOn`, `brmProtocol_correct`: liveness is for learners with
  some live quorum of the topology, as `Protocol.Correct` states it.
-/

namespace ModalDistribution.LowerBound.BRM

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows time_sub mem_of_acc seq_mono Terminal IsReal Fair
    rowCorr mkModel mkModel_corrOf mkModel_isLive EchoRule LiveSet)
open ModalDistribution.LowerBound.BRF (Distinct Act)
open scoped Formula PreHistory

set_option autoImplicit false

variable {S : Signature.{0}} {P : Type} [Nonempty P]

/-- The quorums of a topology, as the rules take them. -/
def quo (T : Topology S P) : S.Value → Set (Set P) := fun l => (T l).quorums

/-- A fair model: who is marked live at some time is marked live at the end, the
history is fair for those participants, and they have met their obligations for
the learners in `Λ`. -/
def FairModel (σ : Symbols S) (ρ : S.EventSymb) (Qs : S.Value → Set (Set P))
    (row : PreHistory P S.EventType → S.Value → Prop) (τ : ProtocolSignature S)
    (Λ : Set S.Value) (M : Model S P) : Prop :=
  (∀ p h, IsLive τ M p h → IsLive τ M p M.history.val) ∧
    Fair M.history (LiveSet τ M) ∧ Forward σ ρ Qs row M.history (LiveSet τ M) Λ

section Protocol

variable {σ : Symbols S} {ρ : S.EventSymb} {Qs : S.Value → Set (Set P)}
  {row : PreHistory P S.EventType → S.Value → Prop}

omit [Nonempty P] in
/-- A proposal satisfies the rules: they ask nothing of it. -/
theorem ok_propose (hd : Distinct σ ρ) {t : World P S.EventType} {v : S.Value}
    (h : t.event = MaybeEvent.some (σ.propose v)) : Ok σ ρ Qs row t where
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
    {H₀ : History P S.EventType} (hR : Rules σ ρ (quo T) row H₀) (hE : EchoRule σ H₀)
    (hC : EnvM (quo T) row H₀) (Live : Set P) (Vis : Set (World P S.EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := S.EventType) p H₀.val)
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ H₀.val, t.place ∈ Live → t ∈ Vis) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules σ ρ (quo T) row H' ∧ EchoRule σ H' ∧
      EnvM (quo T) row H' ∧
      FairModel σ ρ (quo T) row (σ.toBase lv cr) (fun l => l ∈ ls)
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
  · show Forward σ ρ (quo T) row H' (LiveSet (σ.toBase lv cr) (mkModel (σ.toBase lv cr) T row H' Live))
      (fun l => l ∈ ls)
    rw [hLS]
    exact hFw
  · exact fun w hw hw0 =>
      ⟨(hps _).mp (hnew w hw hw0).1, (hnew w hw hw0).2.1, (hnew w hw hw0).2.2.2⟩

variable (σ) (ρ) (row)

/-- **The rules as a protocol.** -/
def brmProtocol (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    Protocol S P (σ.toBase lv cr) where
  executions := fun M => Rules σ ρ (quo T) row M.history ∧ EchoRule σ M.history
  env := fun M => EnvM (quo T) row M.history ∧ M.learner = T ∧
    corrOf (σ.toBase lv cr) M = rowCorr row
  fair := FairModel σ ρ (quo T) row (σ.toBase lv cr) (fun l => l ∈ ls)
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
        have hM'' : Rules σ ρ (quo T) row M'.history ∧ EchoRule σ M'.history := hM'
        exact hM''.1.ok htM'
    · obtain ⟨M', hM', _, _, htM'⟩ := h t ht _ hev
      have hM'' : Rules σ ρ (quo T) row M'.history ∧ EchoRule σ M'.history := hM'
      exact hM''.2 t x htM' hev
  propose_free := by
    intro M M' hM _ _ w v hev hiff
    have hM₀ : Rules σ ρ (quo T) row M.history ∧ EchoRule σ M.history := hM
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
    have hM₀ : Rules σ ρ (quo T) row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨H', hsub, hR', hE', hC', hF, hnew⟩ := fair_extension hd lv cr participants hall ls T
      hM₀.1 hM₀.2 henv.1 Live (fun _ => True) hLive (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial)
    exact ⟨mkModel (σ.toBase lv cr) T row H' Live, ⟨hR', hE'⟩, hF,
      ⟨hC', rfl, mkModel_corrOf _ T row H' Live⟩, henv.2.1.symm,
      (mkModel_corrOf _ T row H' Live).trans henv.2.2.symm,
      fun p h => mkModel_isLive _ T row H' Live p h, hsub,
      fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩⟩

variable {σ ρ row}

/-- The protocol has the scheduling property of `OneRound.lean`: the live
participants can finish while seeing of the given execution only a prescribed
part. -/
theorem brmProtocol_hidingCompletion (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    (brmProtocol σ ρ row lv cr hd T participants hall ls).HidingCompletion := by
  intro M hM henv Live Vis hLive hdown hvis
  have hM₀ : Rules σ ρ (quo T) row M.history ∧ EchoRule σ M.history := hM
  obtain ⟨H', hsub, hR', hE', hC', hF, hnew⟩ := fair_extension hd lv cr participants hall ls T
    hM₀.1 hM₀.2 henv.1 Live Vis hLive hdown hvis
  exact ⟨mkModel (σ.toBase lv cr) T row H' Live, ⟨hR', hE'⟩, hF,
    ⟨hC', rfl, mkModel_corrOf _ T row H' Live⟩, henv.2.1.symm,
    (mkModel_corrOf _ T row H' Live).trans henv.2.2.symm,
    fun p h => mkModel_isLive _ T row H' Live p h, hsub,
    fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.2⟩⟩

/-! ## Correctness -/

/-- Agreement, and both liveness properties for the learners in `ls` that have a
live quorum of the topology. -/
theorem brmProtocol_correctOn (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value) :
    HBB4.Local.CorrectOn (brmProtocol σ ρ row lv cr hd T participants hall ls)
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
  -- a live quorum of the topology is a live quorum of the rules
  have live_quorum : ∀ {M : Model S P}, M.learner = T → ∀ {l : S.Value},
      (∃ O ∈ (M.learner l).quorums, ∀ p ∈ O, ⟪finalWorld M p⟫ ⊨[M] (σ.toBase lv cr).live) →
      ∃ O : Set P, O ∈ quo T l ∧ ∀ m, m ∈ O → m ∈ LiveSet (σ.toBase lv cr) M := by
    intro M hT l ⟨O, hO, hOl⟩
    rw [hT] at hO
    exact ⟨O, hO, fun m hm => hOl m hm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro M hM henv a b v u hab hv hu
    have hM₀ : Rules σ ρ (quo T) row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨t, ht, hsat⟩ := hv
    obtain ⟨t', ht', hsat'⟩ := hu
    exact agreement_events hM₀.1 henv.1 (corr_end henv.2.2 hab) ht ht'
      (ofEvent_iff.mp hsat).1 (ofEvent_iff.mp hsat').1
  · intro M hM henv hfair l v hl hQ hU hO p hp
    have hM₀ : Rules σ ρ (quo T) row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨v₀, _, huniq₀⟩ := hU
    obtain ⟨e, he, hel, s, hs, hsat⟩ := hO
    have hsM : s ∈ M.history.val := (ofEvent_iff.mp hsat).2
    have hvv₀ : v = v₀ := huniq₀ v ⟨s, hsM, hsat⟩
    have huniq : ∀ {s' : World P S.EventType} {y : S.Value}, s' ∈ M.history.val →
        s'.event = MaybeEvent.some (σ.propose y) → y = v := by
      intro s' y hs' hev'
      rw [hvv₀]
      exact huniq₀ y ⟨s', hs', ofEvent_iff.mpr ⟨hev', hs'⟩⟩
    obtain ⟨O, hOq, hOlive⟩ := live_quorum henv.2.1 hQ
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessOne hM₀.1 henv.1
      (fun ht hev => hM₀.2 _ _ ht hev) hfair.2.1 hfair.2.2 @huniq
      ⟨e, s, he, hfair.1 _ _ hel, hs, (ofEvent_iff.mp hsat).1⟩ hl hOq hOlive (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩
  · intro M hM henv hfair a b v hb hab hQ hD p hp
    have hM₀ : Rules σ ρ (quo T) row M.history ∧ EchoRule σ M.history := hM
    obtain ⟨t, ht, hsat⟩ := hD
    have hdel : Delivered σ ρ (quo T) row M.history.val a v :=
      (hM₀.1.deliver? ht (ofEvent_iff.mp hsat).1).mono (time_sub ht)
    obtain ⟨O, hOq, hOlive⟩ := live_quorum henv.2.1 hQ
    obtain ⟨d, hdM, hdp, hdev⟩ := livenessTwo hM₀.1 henv.1 hfair.2.1
      hfair.2.2 (corr_end henv.2.2 hab) hdel hb hOq hOlive (p := p) hp
    exact ⟨d, hdM, hdp, ofEvent_iff.mpr ⟨hdev, hdM⟩⟩

/-- When the list has every value, the protocol is correct in the sense of
`Statement.lean`. -/
theorem brmProtocol_correct (lv cr : S.PredSymb) (hd : Distinct σ ρ) (T : Topology S P)
    (participants : List P) (hall : ∀ p, p ∈ participants) (ls : List S.Value)
    (hls : ∀ l, l ∈ ls) :
    (brmProtocol σ ρ row lv cr hd T participants hall ls).Correct := by
  obtain ⟨h₁, h₂, h₃⟩ := brmProtocol_correctOn (σ := σ) (ρ := ρ) (row := row) lv cr hd T
    participants hall ls
  exact ⟨h₁, fun M hM he hf l v => h₂ M hM he hf l v (hls l),
    fun M hM he hf a b v => h₃ M hM he hf a b v (hls b)⟩

/-! ## The standard environment assumption -/

/-- Correlation in a model that carries the relation with one common row. -/
theorem correlated_iff {τ : ProtocolSignature S} {M : Model S P}
    (hκ : corrOf τ M = rowCorr row) (w : World P S.EventType) (a b : S.Value) :
    Correlated M τ.correlationSymb w a b ↔ (a = b ∨ (row w.time a ∧ row w.time b)) := by
  have := congrFun (congrFun (congrFun (congrFun hκ w.place) w.time) a) b
  exact Iff.of_eq this

/-- **The assumptions of the rules give the standard assumption `EnvOK`**: at
every possible world, any two quorums of correlated learners share a participant
sequential there. -/
theorem envOK_of_envM {τ : ProtocolSignature S} {T : Topology S P} {M : Model S P}
    (hT : M.learner = T) (hκ : corrOf τ M = rowCorr row)
    (hC : EnvM (quo T) row M.history) : EnvOK τ M := by
  intro w hw a b hab
  rw [correlated_iff hκ] at hab
  have hsub : w.time ⊆ M.history.val := by
    rcases (PreHistory.happensBeforeEq_iff _ _).1 hw with hlt | heq
    · exact History.subset_of_happensBefore (H := M.history) hlt
    · rw [heq]; exact fun _ h => h
  have hV : ∀ p, isSequential (Event := S.EventType) p M.history.val →
      isSequential (Event := S.EventType) p w.time := fun p hp => seq_mono hsub hp
  have key : ∀ O O' : Set P, O ∈ quo T a → O' ∈ quo T b →
      ∃ p, p ∈ O ∧ p ∈ O' ∧ isSequential (Event := S.EventType) p w.time := by
    intro O O' hO hO'
    rcases hab with rfl | ⟨ha, hb⟩
    · refine Classical.byCases (p := row w.time a)
        (fun ha => hC.meetS hV ha ha O O' hO hO') (fun hna => ?_)
      obtain ⟨O₀, _, hleast, n, hn, hs⟩ := hC.least a (fun hr => hna (hC.rowAnti hsub hr))
      exact ⟨n, hleast O hO n hn, hleast O' hO' n hn, hV n hs⟩
    · exact hC.meetS hV ha hb O O' hO hO'
  change Sat.check M (fun p => isSequential (Event := S.EventType) p w.time) [a, b] Set.univ
  intro O hO O' hO'
  rw [hT] at hO hO'
  obtain ⟨p, hp, hp', hps⟩ := key O O' hO hO'
  exact ⟨p, ⟨⟨trivial, hp⟩, hp'⟩, hps⟩

end Protocol

end ModalDistribution.LowerBound.BRM
