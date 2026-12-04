import ModalDistribution.LowerBound.FuseLowerBound.OneRound
import ModalDistribution.LowerBound.Clocks.HidingClock
import ModalDistribution.LowerBound.HBB4Analysis.BudgetDepth

/-!
# A hidden equivocation and a newly required observer

The generic obstruction below uses only the abstract protocol's locality,
free proposals, fairness projection, and hiding completion. The concrete
globally causal correlation function is supplied by `HidingClock`.
-/

namespace ModalDistribution.LowerBound.HidingClockExclusion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {σ : ProtocolSignature S}

/-- A proposal strictly before an `AfterProposal` world has an author other
than its deliverer. Choose a causally minimal proposal in its strict past. -/
theorem other_proposer {M : Model S P} {d : World P S.EventType}
    (hd : d.time ⪯ M.history.val) (ha : AfterProposal σ d) :
    ∃ s, s ≪ d ∧ s.place ≠ d.place ∧
      ∃ v : S.Value, s.event = .some ⟨σ.proposeSymb, [v]⟩ := by
  obtain ⟨s₀, hs₀, hv₀⟩ := ha d (mem_cone.mpr (Or.inl rfl)) rfl
  obtain ⟨s, hs, hmin⟩ := exists_causally_minimal
    (fun t : World P S.EventType => t ≪ d ∧
      ∃ v : S.Value, t.event = .some ⟨σ.proposeSymb, [v]⟩)
    ⟨s₀, hs₀, hv₀⟩
  refine ⟨s, hs.1, ?_, hs.2⟩
  intro hplace
  obtain ⟨t, hts, hv⟩ := ha s (mem_cone.mpr (Or.inr hs.1)) hplace
  exact hmin t hts ⟨accessible_trans hd hts hs.1, hv⟩

/-- If all old and newly permitted visible pasts omit `x`, hiding completion
cannot activate an `x`-singleton learner while retaining an old equivocation
by `x`. An old live event forces the otherwise silent observer `z` to act. -/
theorem hiding_obstruction (Proto : Protocol S P σ) (hHide : Proto.HidingCompletion)
    (henv : ∀ M, Proto.env M → EnvOK σ M)
    (M : Model S P) (hexec : M ∈ Proto.executions) (hMenv : Proto.env M)
    (p x z : P) (O : S.Value) (hpx : p ≠ x) (hzx : z ≠ x)
    (Vis : Set (World P S.EventType))
    (hseqp : isSequential (Event := S.EventType) p M.history.val)
    (hseqz : isSequential (Event := S.EventType) z M.history.val)
    (hnotseq : ¬ isSequential (Event := S.EventType) x M.history.val)
    (hdown : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvisible : ∀ t ∈ M.history.val, t.place = p ∨ t.place = z → t ∈ Vis)
    (hvisx : ∀ t ∈ Vis, t.place ≠ x)
    (hpastx : ∀ t ∈ M.history.val, ∀ u, u ≪ t → u.place ≠ x)
    (hsingle : (fun q : P => q = x) ∈ (M.learner O).quorums)
    (s : World P S.EventType) (hs : s ∈ M.history.val) (hsp : s.place = p)
    (E : S.EventType) (hsE : s.event = .some E)
    (hactivate : ∀ N : Model S P, N.learner = M.learner → corrOf σ N = corrOf σ M →
      M.history.val ⊆ N.history.val →
      (∃ t ∈ N.history.val, t.place = z) →
      (∀ t ∈ N.history.val, isSequential (Event := S.EventType) x t.time) →
      Correlated N σ.correlationSymb (finalWorld N x) O O) : False := by
  let Live : Set P := fun q => q = p ∨ q = z
  have hLiveSeq : ∀ q ∈ Live, isSequential (Event := S.EventType) q M.history.val := by
    intro q hq
    rcases hq with rfl | rfl
    · exact hseqp
    · exact hseqz
  obtain ⟨N, _, hf, he, hT, hκ, hlive, hsub, hnew⟩ :=
    hHide M hexec hMenv Live Vis hLiveSeq hdown hvisible
  have hzs : IsLive σ N z N.history.val := (hlive _ _).mpr (Or.inr rfl)
  have hss : IsLive σ N s.place s.time := (hlive _ _).mpr (Or.inl hsp)
  obtain ⟨t, ht, htz, _⟩ := Proto.fair_observes N hf z hzs s (hsub _ hs) E hsE hss
  have hpast : ∀ w ∈ N.history.val, isSequential (Event := S.EventType) x w.time := by
    intro w hw
    have hno : ∀ u, u ≪ w → u.place ≠ x := by
      intro u hu hux
      by_cases hwold : w ∈ M.history.val
      · exact hpastx w hwold u hu hux
      · have huN := N.history.time_subset hw u hu
        by_cases huold : u ∈ M.history.val
        · exact hvisx u ((hnew w hw hwold).2 u hu huold) hux
        · rcases (hnew u huN huold).1 with hup | huz
          · exact hpx (hup.symm.trans hux)
          · exact hzx (huz.symm.trans hux)
    intro u v hu _ hux _
    exact (hno u hu hux).elim
  have hc := hactivate N hT hκ hsub ⟨t, ht, htz⟩ hpast
  have hQ : (fun q : P => q = x) ∈ (N.learner O).quorums := by
    rw [hT]
    exact hsingle
  obtain ⟨q, hq, hseq⟩ :=
    (sat_diamond_pair_iff (M := N) (w := finalWorld N x) (l := O) (l' := O)
      (φ := Formula.seq)).mp ((henv N he) (PreHistory.happensBeforeEq_refl _) hc)
      (fun q => q = x) hQ (fun q => q = x) hQ
  have hqx : q = x := hq.1
  subst q
  exact hnotseq (Params.isSequential_mono hsub hseq)

/-- The principal quorum system with a given nonempty base. -/
def principal (Q : Set P) (hQ : ∃ p, p ∈ Q) : Semifilter P where
  quorums := fun U => ∀ p ∈ Q, p ∈ U
  nonempty := ⟨Set.univ, fun _ _ => trivial⟩
  upwardClosed := fun {_ _} hU hUV p hp => hUV (hU p hp)
  pairwiseInter := fun {_ _} hU hV => by
    obtain ⟨p, hp⟩ := hQ
    exact ⟨p, hU p hp, hV p hp⟩

noncomputable def topology (Q : Set P) (hQ : ∃ p, p ∈ Q) (O : S.Value) (x : P) :
    Topology S P := by
  classical
  exact fun a => if a = O then principal (fun p => p = x) ⟨x, rfl⟩ else principal Q hQ

/-- A model with the chosen correlation and no live designation. -/
def model (σ : ProtocolSignature S) (T : Topology S P) (κ : Correlation S P)
    (H : History P S.EventType) : Model S P where
  history := H
  learner := T
  predInterp := fun p h atom =>
    ∃ a b, atom = ⟨σ.correlationSymb, [a,b]⟩ ∧ κ p h a b

theorem model_correlation (σ : ProtocolSignature S) (T : Topology S P)
    (κ : Correlation S P) (H : History P S.EventType) :
    corrOf σ (model σ T κ H) = κ := by
  funext p h a b
  apply propext
  constructor
  · rintro ⟨a', b', heq, hc⟩
    have ha := congrArg Signature.AtomicPred.args heq
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact hc
  · intro hc
    exact ⟨a, b, rfl, hc⟩

theorem add_proposal (Proto : Protocol S P σ) (T : Topology S P) (κ : Correlation S P)
    (H : History P S.EventType) (hH : model σ T κ H ∈ Proto.executions)
    (p : P) (v : S.Value) :
    model σ T κ (unionHist H (singleHist p (.some ⟨σ.proposeSymb, [v]⟩))) ∈
      Proto.executions := by
  apply Proto.propose_free (model σ T κ H)
    (model σ T κ (unionHist H (singleHist p (.some ⟨σ.proposeSymb, [v]⟩)))) hH rfl rfl
    (p, .some ⟨σ.proposeSymb, [v]⟩, .mk []) v rfl
  intro t
  exact mem_unionHist.trans (or_congr Iff.rfl mem_singleHist)

theorem envOK_of_no_z (σ : ProtocolSignature S) (N : Nat)
    (L O : S.Value) (hLO : L ≠ O) (x z : P) (Q : Set P) (hQ : ∃ p, p ∈ Q)
    {M : Model S P} (hT : M.learner = topology Q hQ O x)
    (hκ : corrOf σ M = HidingClock.correlation σ N L O x z)
    (hseq : ∀ p ∈ Q, isSequential (Event := S.EventType) p M.history.val)
    (hnoz : ∀ t ∈ M.history.val, t.place ≠ z) : EnvOK σ M := by
  classical
  intro w hw a b hc
  have hsub : w.time ⊆ M.history.val :=
    PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh) hw
  rw [HidingClock.correlated_iff σ N L O x z hκ] at hc
  rcases hc with ⟨ha, hb⟩ | ⟨ha, hb, hk⟩
  · subst a
    subst b
    obtain ⟨p, hp⟩ := hQ
    have hs := Params.isSequential_mono hsub (hseq p hp)
    change Sat.check M (fun q => isSequential (Event := S.EventType) q w.time) [L,L] Set.univ
    intro U hU V hV
    have hU' : ∀ p ∈ Q, p ∈ U := by simp [hT, topology, hLO, principal] at hU; exact hU
    have hV' : ∀ p ∈ Q, p ∈ V := by simp [hT, topology, hLO, principal] at hV; exact hV
    exact ⟨p, ⟨⟨trivial, hU' p hp⟩, hV' p hp⟩, hs⟩
  · subst a
    subst b
    have hs : isSequential (Event := S.EventType) x w.time := by
      rcases ((HidingClock.K_iff σ N L x z w.time).mp hk).1 with hs | ⟨_, hz⟩
      · exact hs
      · obtain ⟨t, ht, htz⟩ := hz
        exact (hnoz t (hsub t ht) htz).elim
    change Sat.check M (fun q => isSequential (Event := S.EventType) q w.time) [O,O] Set.univ
    intro U hU V hV
    have hU' : x ∈ U := by
      have : ∀ p, p = x → p ∈ U := by
        rw [hT] at hU
        simp only [topology] at hU
        exact hU
      exact this x rfl
    have hV' : x ∈ V := by
      have : ∀ p, p = x → p ∈ V := by
        rw [hT] at hV
        simp only [topology] at hV
        exact hV
      exact this x rfl
    exact ⟨x, ⟨⟨trivial, hU'⟩, hV'⟩, hs⟩

/-- Every hiding-completable protocol covering this depth-one environment must
respect the prescribed delivery threshold. Correctness is not assumed. The
measured execution need not itself satisfy the protocol's environment: its
honest quorum-only cone supplies a standard prefix by locality. -/
theorem delivery_depth (σ : ProtocolSignature S) (N B : Nat) (hB : 1 ≤ B)
    (L O : S.Value) (hLO : L ≠ O) (x z : P) (hxz : x ≠ z)
    (Q : Set P) (hQ : ∃ p, p ∈ Q) (hxQ : x ∉ Q) (hzQ : z ∉ Q)
    (Proto : Protocol S P σ) (hHide : Proto.HidingCompletion)
    (henv : ∀ M : Model S P, M.learner = topology Q hQ O x →
      corrOf σ M = HidingClock.correlation σ N L O x z →
      EnvOK σ M → Coherent σ M → DepthLE σ M B → Proto.env M)
    (henv' : ∀ M : Model S P, Proto.env M → EnvOK σ M)
    {M : Model S P} (hM : M ∈ Proto.executions)
    (hT : M.learner = topology Q hQ O x)
    (hκ : corrOf σ M = HidingClock.correlation σ N L O x z)
    {d : World P S.EventType} (hd : d ∈ M.history.val) {v : S.Value}
    (hdel : ⟪d⟫ ⊨[M] σ.deliver L v)
    (honly : UsesOnly Q d) (hhon : HonestCone d) (hafter : AfterProposal σ d) :
    N ≤ worldDepth d := by
  classical
  by_cases hdepth : N ≤ worldDepth d
  · exact hdepth
  · have hshallow : worldDepth d < N := by omega
    let T := topology Q hQ O x
    let κ := HidingClock.correlation σ N L O x z
    let C := coneHist M.history d hd
    let a : World P S.EventType := (x, .some ⟨σ.proposeSymb, [L]⟩, .mk [])
    let b : World P S.EventType := (x, .some ⟨σ.proposeSymb, [O]⟩, .mk [])
    let H₁ := unionHist C (singleHist x (.some ⟨σ.proposeSymb, [L]⟩))
    let H := unionHist H₁ (singleHist x (.some ⟨σ.proposeSymb, [O]⟩))
    let F := model σ T κ H
    have hmem : ∀ t, t ∈ H.val ↔ t ∈ cone d ∨ t = a ∨ t = b := by
      intro t
      simp only [H, H₁, C, mem_unionHist, mem_singleHist, coneHist_val]
      exact or_assoc
    have hconeQ : ∀ t ∈ cone d, t.place ∈ Q := by
      intro t ht
      rcases mem_cone.mp ht with rfl | ht
      · exact honly.1
      · exact honly.2 t ht
    have hconeX : ∀ t ∈ cone d, t.place ≠ x := by
      intro t ht htx
      exact hxQ (htx ▸ hconeQ t ht)
    have hconeZ : ∀ t ∈ cone d, t.place ≠ z := by
      intro t ht htz
      exact hzQ (htz ▸ hconeQ t ht)
    have hCexec : model σ T κ C ∈ Proto.executions := by
      apply Proto.local_closure
      intro t ht E hE
      refine ⟨M, hM, hT, hκ.trans (model_correlation σ T κ C).symm, ?_⟩
      rcases mem_cone.mp ht with rfl | htd
      · exact hd
      · exact M.history.time_subset hd t htd
    have hFexec : F ∈ Proto.executions :=
      add_proposal Proto T κ H₁ (add_proposal Proto T κ C hCexec x L) x O
    have hFa : a ∈ F.history.val := (hmem a).mpr (Or.inr (Or.inl rfl))
    have hFb : b ∈ F.history.val := (hmem b).mpr (Or.inr (Or.inr rfl))
    have hFd : d ∈ F.history.val := (hmem d).mpr (Or.inl (mem_cone.mpr (Or.inl rfl)))
    have hnoz : ∀ t ∈ F.history.val, t.place ≠ z := by
      intro t ht
      rcases (hmem t).mp ht with ht | rfl | rfl
      · exact hconeZ t ht
      · exact hxz
      · exact hxz
    have hseqQ : ∀ p ∈ Q, isSequential (Event := S.EventType) p F.history.val := by
      intro p hp
      apply isSequential_of_events_in (H' := cone d) ?_ (hhon p)
      intro t ht htp
      rcases (hmem t).mp ht with ht | rfl | rfl
      · exact ht
      · have hxp : x = p := htp
        exact (hxQ (hxp.symm ▸ hp)).elim
      · have hxp : x = p := htp
        exact (hxQ (hxp.symm ▸ hp)).elim
    have hnotseq : ¬ isSequential (Event := S.EventType) x F.history.val := by
      intro hs
      rcases hs a b hFa hFb rfl rfl with hab | hba | heq
      · exact List.not_mem_nil hab
      · exact List.not_mem_nil hba
      · have he : (⟨σ.proposeSymb, [L]⟩ : S.EventType) = ⟨σ.proposeSymb, [O]⟩ :=
          MaybeEvent.some.inj (congrArg World.event heq)
        have hargs := congrArg Signature.Event.args he
        exact hLO (List.cons.inj hargs).1
    have hpastx : ∀ t ∈ F.history.val, ∀ u, u ≪ t → u.place ≠ x := by
      intro t ht u hu
      rcases (hmem t).mp ht with ht | rfl | rfl
      · exact hconeX u (C.time_subset ht u hu)
      · exact (List.not_mem_nil hu).elim
      · exact (List.not_mem_nil hu).elim
    have hFκ : corrOf σ F = κ := model_correlation σ T κ H
    have hFenv : Proto.env F := by
      apply henv F rfl hFκ
      · exact envOK_of_no_z σ N L O hLO x z Q hQ rfl hFκ hseqQ hnoz
      · exact HidingClock.coherent σ N L O x z hFκ
      · intro l
        exact Nat.le_trans (HidingClock.depthLE_one σ N L O x z hFκ l) hB
    obtain ⟨s, hsd, hsother, value, hsprop⟩ := other_proposer (M.time_le_of_mem hd) hafter
    have hscone : s ∈ cone d := mem_cone.mpr (Or.inr hsd)
    have hsQ := hconeQ s hscone
    have hsx := hconeX s hscone
    let Vis : Set (World P S.EventType) := fun t => t ≪ d
    have hseqz : isSequential (Event := S.EventType) z F.history.val := by
      intro t u ht _ htz _
      exact (hnoz t ht htz).elim
    have hvisdown : ∀ t ∈ F.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis := by
      intro t _ htd u hut
      exact accessible_trans (M.time_le_of_mem hd) hut htd
    have hlivevis : ∀ t ∈ F.history.val, t.place = s.place ∨ t.place = z → t ∈ Vis := by
      intro t ht htp
      rcases htp with htp | htz
      · rcases (hmem t).mp ht with ht | rfl | rfl
        · rcases mem_cone.mp ht with rfl | htd
          · exact (hsother htp.symm).elim
          · exact htd
        · exact (hsx htp.symm).elim
        · exact (hsx htp.symm).elim
      · exact (hnoz t ht htz).elim
    have hvisx : ∀ t ∈ Vis, t.place ≠ x := fun t ht =>
      hconeX t (mem_cone.mpr (Or.inr ht))
    have hsingle : (fun p : P => p = x) ∈ (F.learner O).quorums := by
      change (fun p : P => p = x) ∈ (topology Q hQ O x O).quorums
      simp only [topology]
      exact fun _ hp => hp
    have hsF : s ∈ F.history.val := (hmem s).mpr (Or.inl hscone)
    apply False.elim
    apply hiding_obstruction Proto hHide henv' F hFexec hFenv s.place x z O hsx
      (Ne.symm hxz) Vis (hseqQ s.place hsQ) hseqz hnotseq hvisdown hlivevis hvisx
      hpastx hsingle s hsF rfl ⟨σ.proposeSymb, [value]⟩ hsprop
    intro F' _ hκ' hsub hz hpast
    have hκF' : corrOf σ F' = HidingClock.correlation σ N L O x z := hκ'.trans hFκ
    apply (HidingClock.correlated_iff σ N L O x z hκF' (finalWorld F' x) O O).mpr
    right
    refine ⟨rfl, rfl, HidingClock.k_of_activation ?_ hz ?_⟩
    · exact ⟨d, hsub d hFd, hshallow, v, (ofEvent_iff.mp hdel).1⟩
    · intro t ht
      exact HidingClock.k_of_sequential σ N L x z (F'.history.time_hered ht) (hpast t ht)

namespace Finite

abbrev Sig := BudgetDepth.Rounds.signature (Fin 2)

def symbols : ProtocolSignature Sig := (BudgetDepth.Rounds.symbols 0).toBase

def Q : Set (Fin 4) := fun p => p = 0 ∨ p = 1

theorem Q_nonempty : ∃ p, p ∈ Q := ⟨0, Or.inl rfl⟩

noncomputable def T : Topology Sig (Fin 4) := topology Q Q_nonempty (1 : Fin 2) (2 : Fin 4)

def κ (N : Nat) : Correlation Sig (Fin 4) :=
  HidingClock.correlation symbols N (0 : Fin 2) (1 : Fin 2) (2 : Fin 4) (3 : Fin 4)

theorem globally_causal (N : Nat) : CausallyMonotone symbols (κ N) :=
  HidingClock.causallyMonotone symbols N (0 : Fin 2) (1 : Fin 2) (2 : Fin 4) (3 : Fin 4)

theorem coherent {N : Nat} {M : Model Sig (Fin 4)} (hκ : corrOf symbols M = κ N) :
    Coherent symbols M :=
  HidingClock.coherent symbols N (0 : Fin 2) (1 : Fin 2) (2 : Fin 4) (3 : Fin 4) hκ

theorem depth_one {N : Nat} {M : Model Sig (Fin 4)} (hκ : corrOf symbols M = κ N) :
    DepthLE symbols M 1 :=
  HidingClock.depthLE_one symbols N (0 : Fin 2) (1 : Fin 2) (2 : Fin 4) (3 : Fin 4) hκ

/-- The universal arbitrary-threshold exclusion already uses exactly four
participants and two values/learners. -/
theorem delivery_depth (N B : Nat) (hB : 1 ≤ B)
    (Proto : Protocol Sig (Fin 4) symbols) (hHide : Proto.HidingCompletion)
    (henv : ∀ M : Model Sig (Fin 4), M.learner = T → corrOf symbols M = κ N →
      EnvOK symbols M → Coherent symbols M → DepthLE symbols M B → Proto.env M)
    (henv' : ∀ M : Model Sig (Fin 4), Proto.env M → EnvOK symbols M)
    {M : Model Sig (Fin 4)} (hM : M ∈ Proto.executions)
    (hT : M.learner = T) (hκ : corrOf symbols M = κ N)
    {d : World (Fin 4) Sig.EventType} (hd : d ∈ M.history.val) {v : Fin 2}
    (hdel : ⟪d⟫ ⊨[M] symbols.deliver (0 : Fin 2) v)
    (honly : UsesOnly Q d) (hhon : HonestCone d) (hafter : AfterProposal symbols d) :
    N ≤ worldDepth d := by
  exact HidingClockExclusion.delivery_depth symbols N B hB (0 : Fin 2) (1 : Fin 2)
    (by change (0 : Fin 2) ≠ 1; decide)
    (2 : Fin 4) (3 : Fin 4) (by decide) Q Q_nonempty
    (by rintro (h | h) <;> contradiction)
    (by rintro (h | h) <;> contradiction)
    Proto hHide henv henv' hM hT hκ hd hdel honly hhon hafter

end Finite

end ModalDistribution.LowerBound.HidingClockExclusion
