import ModalDistribution.LowerBound.EarlyDelivery.EncodedCausalSemantics
import ModalDistribution.LowerBound.EarlyDelivery.EncodedCausalProtocol
import ModalDistribution.LowerBound.EarlyDelivery.CausalWitness

/-! # Exact-depth witnesses in an arbitrary fixed abstract signature -/

namespace ModalDistribution.LowerBound.EncodedCausal.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable (σ : ThyHBB4.ProtocolSignature S)

theorem source_environment_exists (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (hCM : CausallyMonotone σ κ)
    (hExists : ∃ M₀ : Model S P, M₀.learner = T ∧ corrOf σ M₀ = κ ∧ EnvOK σ M₀) :
    ∃ M₀ : Model (Canonical S) P, M₀.learner = T ∧
      corrOf (symbols B).toBase M₀ = (context σ T κ).κ ∧ EnvOK (symbols B).toBase M₀ := by
  let N := EnvironmentOperations.model σ T κ (fun _ => False) emptyHist
  have hκN : corrOf σ N = κ := EnvironmentOperations.model_correlation _ _ _ _ _
  have heN : EnvOK σ N := GlobalCausalEnvironment.envOK_of_globally_causal hCM hExists N rfl hκN
    (by intro p s t hs; exact (mem_emptyHist s hs).elim)
  have hWF : FixedSignatureEncoding.WellFormed σ N.history := by
    intro t ht; exact (mem_emptyHist t ht).elim
  exact ⟨sourceModel σ T κ B N,rfl,source_corr σ T κ B N,
    envOK_decode σ T κ B N hWF rfl hκN heN⟩

omit [Nonempty P] in
theorem usesOnly_encode {Q : Set P} {d : World P (Canonical S).EventType}
    (hu : UsesOnly Q d) : UsesOnly Q (HistoryRelabel.world (encodeLabel σ) d) := by
  refine ⟨hu.1,?_⟩
  intro t ht
  obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) d.time t).mp ht
  exact hu.2 s hs

omit [Nonempty P] in
theorem honest_encode {d : World P (Canonical S).EventType} (hh : HonestCone d) :
    HonestCone (HistoryRelabel.world (encodeLabel σ) d) := by
  have hcone : cone (HistoryRelabel.world (encodeLabel σ) d) =
      HistoryRelabel.history (encodeLabel σ) (cone d) := by
    rcases d with ⟨p,e,h⟩
    cases h with
    | mk xs => simp [cone,HistoryRelabel.world,HistoryRelabel.history]
  intro p
  rw [hcone]
  exact HistoryRelabel.sequential_forward (encodeLabel σ) (hh p)

omit [Nonempty P] in
theorem afterProposal_encode (B : Nat) {d : World P (Canonical S).EventType}
    (ha : AfterProposal (symbols B).toBase d) :
    AfterProposal σ (HistoryRelabel.world (encodeLabel σ) d) := by
  intro t ht htp
  have source : ∃ s ∈ cone d, t = HistoryRelabel.world (encodeLabel σ) s := by
    rcases mem_cone.mp ht with rfl | ht
    · exact ⟨d,mem_cone.mpr (Or.inl rfl),rfl⟩
    · obtain ⟨s,hs,he⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) d.time t).mp ht
      exact ⟨s,mem_cone.mpr (Or.inr hs),he⟩
  obtain ⟨s,hs,rfl⟩ := source
  obtain ⟨u,hu,v,hev⟩ := ha s hs htp
  refine ⟨HistoryRelabel.world (encodeLabel σ) u,
    HistoryRelabel.accessible_forward _ hu,v,?_⟩
  change encodeLabel σ u.event = _
  rw [hev]
  exact encode_atom σ (.propose v)

def HappyCase (M : Model S P) (l v : S.Value) : Prop :=
  (∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, IsLive σ M p M.history.val) ∧
    UniqueOccurrence M σ.propose ∧
    ∃ e ∈ M.history.val, IsLive σ M e.place e.time ∧ ObservedAt M e (σ.propose v)

/-- The complete good-case result, over the caller's original event signature. -/
def ExactWitness (Proto : Protocol S P σ) (Q : Set P) (l v : S.Value) (N : Nat) : Prop :=
  ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ HappyCase σ M l v ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] σ.deliver l v) ∧
      IsLive σ M d.place d.time ∧ UsesOnly Q d ∧ HonestCone d ∧
      AfterProposal σ d ∧ worldDepth d = N

theorem fair_exact (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (hCM : CausallyMonotone σ κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List S.Value) (hvalues : ∀ v, v ∈ values)
    (hExists : ∃ M₀ : Model S P, M₀.learner = T ∧ corrOf σ M₀ = κ ∧ EnvOK σ M₀)
    (l v : S.Value) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (q₀ q₁ : P) (hq₀ : q₀ ∈ Q) (hq₁ : q₁ ∈ Q) (hne : q₀ ≠ q₁) :
    ExactWitness σ (protocol σ T κ B hCM participants hparticipants values hvalues) Q l v (B+3) := by
  let C := context σ T κ
  have hCM' : CausallyMonotone (symbols B).toBase C.κ := causallyMonotone σ T κ hCM B
  have hExists' := source_environment_exists σ T κ B hCM hExists
  obtain ⟨M,hM,henv,hfair,hHappy,hlive,d,hd,hdel,hdlive,hu,hh,ha,hdepth⟩ :=
    Causal.Witness.fair_exact C B hCM' participants hparticipants values hvalues
      hExists' l v Q hQ q₀ q₁ hq₀ hq₁ hne
  let N := EnvironmentOperations.model σ T κ Q (encodeHistory σ M.history)
  have hRange := source_range_of_executions (S := S) C B hM
  have hN := model_encode σ T κ B M hM henv Q
  have hNFair := fair_encode σ T κ B M henv.1 henv.2.1 Q hlive hRange hfair
  have hLiveN := EnvironmentOperations.model_live σ T κ Q (encodeHistory σ M.history)
  have hHappyN : HappyCase σ N l v := by
    refine ⟨⟨Q,hQ,fun p hp => (hLiveN p _).mpr hp⟩,?_,?_⟩
    · obtain ⟨u,hu,honly⟩ := hHappy.2.1
      exact ⟨u,(occurs_encode σ M N rfl hRange (.propose u)).mpr hu,
        fun z hz => honly z ((occurs_encode σ M N rfl hRange (.propose z)).mp hz)⟩
    · obtain ⟨e,he,hl,ho⟩ := hHappy.2.2
      refine ⟨HistoryRelabel.world (encodeLabel σ) e,HistoryRelabel.mem_map _ he,
        (hLiveN e.place _).mpr ((hlive e.place e.time).mp hl),?_⟩
      exact (observed_encode σ M N rfl hRange e he (.propose v)).mpr ho
  have hdN : HistoryRelabel.world (encodeLabel σ) d ∈ N.history.val :=
    HistoryRelabel.mem_map _ hd
  refine ⟨N,hN.1,hN.2,hNFair,hHappyN,HistoryRelabel.world (encodeLabel σ) d,hdN,
    ofEvent_iff.mpr ⟨?_,hdN⟩,(hLiveN d.place _).mpr ((hlive d.place d.time).mp hdlive),
    usesOnly_encode σ hu,honest_encode σ hh,afterProposal_encode σ B ha,?_⟩
  · change encodeLabel σ d.event = .some (FixedSignatureEncoding.encode σ (.deliver l v))
    rw [(ofEvent_iff.mp hdel).1]
    exact encode_atom σ (.deliver l v)
  · exact (HistoryRelabel.height (encodeLabel σ) d.time).trans hdepth

/-- No admitted globally causal topology forces `B + 4`: a correct protocol in
the fixed signature covers every standard budget-`B` environment and has a
fair depth-`B + 3` witness for every value and every nonsingleton quorum. -/
theorem exists_protocol (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (hCM : CausallyMonotone σ κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List S.Value) (hvalues : ∀ v, v ∈ values)
    (hExists : ∃ M₀ : Model S P, M₀.learner = T ∧ corrOf σ M₀ = κ ∧ EnvOK σ M₀) :
    ∃ Proto : Protocol S P σ, Proto.Correct ∧
      (∀ M : Model S P, M.learner = T → corrOf σ M = κ → EnvOK σ M →
        Coherent σ M → DepthLE σ M B → Proto.env M) ∧
      (∀ M : Model S P, Proto.env M → EnvOK σ M) ∧
      ∀ (l : S.Value) (Q : Set P), Q ∈ (T l).quorums →
        (∃ q₀ ∈ Q, ∃ q₁ ∈ Q, q₀ ≠ q₁) →
        ∀ v : S.Value, ExactWitness σ Proto Q l v (B+3) := by
  let Proto := protocol σ T κ B hCM participants hparticipants values hvalues
  refine ⟨Proto,protocol_correct σ T κ B hCM participants hparticipants values hvalues,
    protocol_covers σ T κ B hCM participants hparticipants values hvalues,
    (fun M he => he.2.2.1),?_⟩
  intro l Q hQ ⟨q₀,hq₀,q₁,hq₁,hne⟩ v
  exact fair_exact σ T κ B hCM participants hparticipants values hvalues hExists
    l v Q hQ q₀ q₁ hq₀ hq₁ hne

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.Witness.fair_exact' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_exact

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.Witness.exists_protocol' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol

end ModalDistribution.LowerBound.EncodedCausal.Witness
