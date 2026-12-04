import ModalDistribution.LowerBound.EarlyDelivery.EncodedCausalSemantics

/-! # The globally causal compiler in an arbitrary fixed abstract signature -/
namespace ModalDistribution.LowerBound.EncodedCausal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {S : Signature} {P : Type} [Nonempty P]
variable (σ : ThyHBB4.ProtocolSignature S)

noncomputable def Executions (T : Topology S P) (κ : Correlation S P) (B : Nat) (M : Model S P) : Prop :=
  FixedSignatureEncoding.WellFormed σ M.history ∧ (context σ T κ).Executions B (sourceModel σ T κ B M)

noncomputable def Environment (T : Topology S P) (κ : Correlation S P) (B : Nat) (M : Model S P) : Prop :=
  M.learner = T ∧ corrOf σ M = κ ∧ EnvOK σ M ∧
    ((Coherent σ M ∧ DepthLE σ M B) ∨ (context σ T κ).Admissible B (decodeHistory σ M.history))

 theorem source_environment (T : Topology S P) (κ : Correlation S P) (B : Nat) (M : Model S P)
    (hWF : FixedSignatureEncoding.WellFormed σ M.history) (he : Environment σ T κ B M) :
    (context σ T κ).Environment B (sourceModel σ T κ B M) := by
  refine ⟨rfl,source_corr σ T κ B M,envOK_decode σ T κ B M hWF he.1 he.2.1 he.2.2.1,?_⟩
  rcases he.2.2.2 with ⟨hc,hd⟩ | ha
  · exact .standard (standard_decode σ T κ B M hWF he.1 he.2.1 he.2.2.1 hc hd)
  · exact ha

 theorem model_encode (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (M : Model (Canonical S) P) (hb : (context σ T κ).Executions B M)
    (he : (context σ T κ).Environment B M) (Live : Set P) :
    Executions σ T κ B (EnvironmentOperations.model σ T κ Live (encodeHistory σ M.history)) ∧
      Environment σ T κ B (EnvironmentOperations.model σ T κ Live (encodeHistory σ M.history)) := by
  let N := EnvironmentOperations.model σ T κ Live (encodeHistory σ M.history)
  have hr := source_range_of_executions (S := S) (context σ T κ) B hb
  have hround := source_roundtrip σ M.history hr
  have he' : EnvOK (symbols B).toBase ((context σ T κ).run B (fun _ => False) M.history) := by
    intro w hw a b hc
    exact EnvironmentOperations.envOK_transfer (σ := (symbols B).toBase)
      (M := M) (N := (context σ T κ).run B (fun _ => False) M.history)
      he.1.symm ((run_corr σ T κ B _ _).trans he.2.1.symm) rfl he.2.2.1 hw hc
  refine ⟨⟨encoding_wellFormed σ M.history hr,?_⟩,
    rfl,EnvironmentOperations.model_correlation _ _ _ _ _,envOK_encode σ T κ B Live M.history he',Or.inr ?_⟩
  · intro w hw
    change w ∈ (decodeHistory σ (encodeHistory σ M.history)).val at hw
    rw [hround] at hw
    exact hb w hw
  · have hh : decodeHistory σ (encodeHistory σ M.history) = M.history := History.ext hround
    change (context σ T κ).Admissible B (decodeHistory σ (encodeHistory σ M.history))
    rw [hh]
    exact he.2.2.2

/-- Completion transports whole histories, retaining their literal causal pasts. -/
theorem completion (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (hCM : CausallyMonotone σ κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List S.Value) (hvalues : ∀ v, v ∈ values)
    (M : Model S P) (hb : Executions σ T κ B M) (he : Environment σ T κ B M)
    (Live : Set P) (hlive : ∀ p ∈ Live, isSequential (Event := S.EventType) p M.history.val) :
    ∃ N, Executions σ T κ B N ∧ Fair σ N ∧ Environment σ T κ B N ∧
      N.learner = M.learner ∧ corrOf σ N = corrOf σ M ∧
      (∀ p h, IsLive σ N p h ↔ p ∈ Live) ∧ M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val →
        w.place ∈ Live ∧ ∀ v, w.event ≠ .some ⟨σ.proposeSymb,[v]⟩ := by
  let C := context σ T κ
  let M₀ := sourceModel σ T κ B M
  have hsenv : C.Environment B M₀ := source_environment σ T κ B M hb.1 he
  have hsseq : ∀ p ∈ Live, isSequential (Event := (Canonical S).EventType) p M₀.history.val :=
    fun p hp => HistoryRelabel.sequential_forward (decodeLabel σ) (hlive p hp)
  obtain ⟨A,hA,hfair,hEA,hTA,hκA,hLA,hsub,hnew⟩ := Causal.completion C B
    (causallyMonotone σ T κ hCM B) participants hparticipants values hvalues M₀ hb.2 hsenv Live hsseq
  let N := EnvironmentOperations.model σ T κ Live (encodeHistory σ A.history)
  have hTA' : A.learner = T := hTA
  have hκA' : corrOf (symbols B).toBase A = C.κ := hκA.trans (source_corr σ T κ B M)
  have hr := source_range_of_executions (S := S) C B hA
  have ht := model_encode σ T κ B A hA hEA Live
  have hround := target_roundtrip σ M.history hb.1
  refine ⟨N,ht.1,fair_encode σ T κ B A hTA' hκA' Live hLA hr hfair,ht.2,
    he.1.symm,(EnvironmentOperations.model_correlation _ _ _ _ _).trans he.2.1.symm,
    EnvironmentOperations.model_live _ _ _ _ _,?_,?_⟩
  · intro t ht
    rw [←hround] at ht
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) M₀.history.val t).mp ht
    exact HistoryRelabel.mem_map (encodeLabel σ) (hsub s hs)
  · intro t ht hn
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) A.history.val t).mp ht
    have hs₀ : s ∉ M₀.history.val := by
      intro hs₀
      apply hn
      rw [←hround]
      exact HistoryRelabel.mem_map (encodeLabel σ) hs₀
    obtain ⟨hp,hprop⟩ := hnew s hs hs₀
    refine ⟨hp,?_⟩
    intro v hE
    exact hprop v (event_decode σ A.history hr hs (.propose v) hE)

noncomputable def protocol (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (hCM : CausallyMonotone σ κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List S.Value) (hvalues : ∀ v, v ∈ values) : Protocol S P σ where
  executions := Executions σ T κ B
  env := Environment σ T κ B
  fair := Fair σ
  fair_sequential := by intro M hf; exact hf.1
  fair_observes := by
    intro M hf p hp w hw E hE _
    obtain ⟨u,hu,hup,hwu⟩ := hf.2.1 p hp w hw E hE
    exact ⟨u,hu,hup,w,hwu,ofEvent_iff.mpr ⟨hE,hw⟩⟩
  local_closure := by
    intro M hcover
    constructor
    · intro w hw E hE
      obtain ⟨N,hN,_,_,hwN⟩ := hcover w hw E hE
      exact hN.1 w hwN E hE
    · intro u hu F hF
      obtain ⟨w,hw,heq⟩ := (HistoryRelabel.mem_iff (decodeLabel σ) M.history.val u).mp hu
      subst u
      cases hwe : w.event with
      | none => change decodeLabel σ w.event = .some F at hF; rw [hwe,decode_null] at hF; cases hF
      | some E =>
        obtain ⟨N,hN,_,_,hwN⟩ := hcover w hw E hwe
        exact hN.2 _ (HistoryRelabel.mem_map (decodeLabel σ) hwN) F hF
  propose_free := by
    intro M N hM _ _ w v hev hmem
    constructor
    · intro t ht E hE
      rcases (hmem t).mp ht with ht | rfl
      · exact hM.1 t ht E hE
      · exact ⟨.propose v,MaybeEvent.some.inj (hev.symm.trans hE)⟩
    · intro u hu
      obtain ⟨t,ht,rfl⟩ := (HistoryRelabel.mem_iff (decodeLabel σ) N.history.val u).mp hu
      rcases (hmem t).mp ht with ht | heq
      · exact hM.2 _ (HistoryRelabel.mem_map (decodeLabel σ) ht)
      · subst t
        have hD : (HistoryRelabel.world (decodeLabel σ) w).event = .some ⟨.propose,[v]⟩ := by
          change decodeLabel σ w.event = _
          rw [hev]
          exact decode_atom σ (.propose v)
        rcases w with ⟨p,e,h⟩
        change decodeLabel σ e = .some ⟨.propose,[v]⟩ at hD
        change (context σ T κ).Allowed B (p,decodeLabel σ e,HistoryRelabel.history (decodeLabel σ) h)
        rw [hD]
        exact Causal.proposal_allowed (context σ T κ) B p _ v
  fair_completion := completion σ T κ B hCM participants hparticipants values hvalues

 theorem protocol_covers (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (hCM : CausallyMonotone σ κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List S.Value) (hvalues : ∀ v, v ∈ values)
    (M : Model S P) (hT : M.learner = T) (hκ : corrOf σ M = κ)
    (he : EnvOK σ M) (hc : Coherent σ M) (hd : DepthLE σ M B) :
    (protocol σ T κ B hCM participants hparticipants values hvalues).env M :=
  ⟨hT,hκ,he,Or.inl ⟨hc,hd⟩⟩

 theorem protocol_correct (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (hCM : CausallyMonotone σ κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List S.Value) (hvalues : ∀ v, v ∈ values) :
    (protocol σ T κ B hCM participants hparticipants values hvalues).Correct := by
  refine ⟨?_,?_,?_⟩
  · intro M hb he a b v u hc hv hu
    let C := context σ T κ
    let N := sourceModel σ T κ B M
    have henv : C.Environment B N := source_environment σ T κ B M hb.1 he
    have hround := target_roundtrip σ M.history hb.1
    have hH : M.history.val = (encodeHistory σ N.history).val := hround.symm
    have hr : SourceRange (S := S) N.history := decoded_range σ M.history
    have hV : Occurs N ((symbols B).deliverSlow a v) :=
      (occurs_encode σ N M hH hr (.deliver a v)).mp hv
    have hU : Occurs N ((symbols B).deliverSlow b u) :=
      (occurs_encode σ N M hH hr (.deliver b u)).mp hu
    have hcN : ∀ p, Correlated N (symbols B).correlationSymb (finalWorld N p) a b := by
      intro p
      have h := hc p
      change corrOf σ M p M.history.val a b at h
      rw [he.2.1,←hround] at h
      change corrOf (symbols B).toBase N p N.history.val a b
      rw [source_corr]
      exact h
    exact (Causal.protocol_correct C B (causallyMonotone σ T κ hCM B)
      participants hparticipants values hvalues).1 N hb.2 henv a b v u hcN hV hU
  · intro M _ _ hf
    exact hf.2.2.1
  · intro M _ _ hf
    exact hf.2.2.2

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.completion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completion

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.protocol_correct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.protocol_covers' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_covers

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.model_encode' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_encode

end ModalDistribution.LowerBound.EncodedCausal
