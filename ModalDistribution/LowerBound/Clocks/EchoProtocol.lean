import ModalDistribution.LowerBound.Clocks.HidingClockExclusion
import ModalDistribution.LowerBound.Clocks.EnvironmentFilter
import ModalDistribution.LowerBound.HBB4Analysis.StableCompletion
import ModalDistribution.LowerBound.FiniteHistories.FiniteSaturation
import ModalDistribution.LowerBound.FiniteHistories.HiddenObservation

/-! # Echo certificates with a prescribed delivery depth

The local rules and progress obligations are shared by the clock and filter
constructions. Progress uses only the restricted `ThyLive` theory.
-/

namespace ModalDistribution.LowerBound.PaddedEcho

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev symbols : ThyHBB4.ProtocolSignature (signature V) := (BudgetDepth.Rounds.symbols 0).toBase

def echo (v : V) : Formula (signature V) := .ofEvent ⟨.echo, [v]⟩

def Proposed (h : PreHistory P (signature V).EventType) (v : V) : Prop :=
  ∃ t ∈ h, t.event = .some ⟨.propose, [v]⟩

def EchoNE (w : World P (signature V).EventType) (v : V) : Prop :=
  ∀ t ∈ w.time, t.place = w.place → ∀ u : V, t.event = .some ⟨.echo, [u]⟩ → u = v

/-- The three premises of Happy Termination, including an actual live observation. -/
def HappyCase (M : Model (signature V) P) (l v : V) : Prop :=
  (∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, IsLive symbols M p M.history.val) ∧
  UniqueOccurrence M symbols.propose ∧
  ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] symbols.live) ∧ ObservedAt M e (symbols.propose v)

/-- All permitted non-null actions, including their complete local tests. -/
def Permitted (T : Topology (signature V) P) (N : Nat)
    (w : World P (signature V).EventType) : Prop :=
  (∃ v, w.event = .some ⟨.propose, [v]⟩) ∨
  (∃ v, w.event = .some ⟨.echo, [v]⟩ ∧ Proposed w.time v ∧ EchoNE w v) ∨
  (∃ l v, w.event = .some ⟨.deliverSlow, [l,v]⟩ ∧
    HBB4.HasCert T l w ⟨.echo, [v]⟩ ∧ N ≤ worldDepth w)

def Rules (T : Topology (signature V) P) (N : Nat)
    (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E → Permitted T N w

/-- Positive obligations at actual live worlds, with existential performances. -/
def Fair (M : Model (signature V) P) : Prop :=
  (M ⊨ᵀ ThyLive symbols.liveSymb) ∧
  (∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] symbols.live) → ∀ v,
    Proposed t.time v → ∃ u, OccursAt M t.place (echo u)) ∧
  (∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] symbols.live) → ∀ l v,
    HBB4.HasCert M.learner l t ⟨.echo,[v]⟩ → OccursAt M t.place (symbols.deliver l v))

omit [Nonempty P] in
 theorem echo_rule {T : Topology (signature V) P} {N : Nat}
    {H : History P (signature V).EventType} (hr : Rules T N H)
    {w : World P (signature V).EventType} (hw : w ∈ H.val) {v : V}
    (he : w.event = .some ⟨.echo,[v]⟩) : Proposed w.time v ∧ EchoNE w v := by
  rcases hr w hw _ he with ⟨u, hu⟩ | ⟨u, hu, hp, hn⟩ | ⟨l,u,hu,_⟩
  · cases he.symm.trans hu
  · have hv : v = u := by
      have ha := congrArg Signature.Event.args (MaybeEvent.some.inj (he.symm.trans hu))
      simp at ha; exact ha
    subst u
    exact ⟨hp,hn⟩
  · cases he.symm.trans hu

omit [Nonempty P] in
 theorem delivery_rule {T : Topology (signature V) P} {N : Nat}
    {H : History P (signature V).EventType} (hr : Rules T N H)
    {w : World P (signature V).EventType} (hw : w ∈ H.val) {l v : V}
    (he : w.event = .some ⟨.deliverSlow,[l,v]⟩) :
    HBB4.HasCert T l w ⟨.echo,[v]⟩ ∧ N ≤ worldDepth w := by
  rcases hr w hw _ he with ⟨u, hu⟩ | ⟨u, hu,_⟩ | ⟨a,u,hu,hc,hd⟩
  · cases he.symm.trans hu
  · cases he.symm.trans hu
  · have hv : l = a ∧ v = u := by
      have ha := congrArg Signature.Event.args (MaybeEvent.some.inj (he.symm.trans hu))
      simp at ha; exact ha
    obtain ⟨rfl,rfl⟩ := hv
    exact ⟨hc,hd⟩

omit [Nonempty P] in
 theorem rules_topology {T U : Topology (signature V) P} {N : Nat}
    {H : History P (signature V).EventType} (hT : T = U) (hr : Rules T N H) : Rules U N H :=
  hT ▸ hr

 theorem fair_sequential {M : Model (signature V) P} (hf : Fair M) (p : P)
    (hp : IsLive symbols M p M.history.val) :
    isSequential (Event := (signature V).EventType) p M.history.val := by
  exact thyLive_liveSeq hf.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) hp

 theorem fair_observes {M : Model (signature V) P} (hf : Fair M) (p : P)
    (hp : IsLive symbols M p M.history.val) (w : World P (signature V).EventType)
    (hw : w ∈ M.history.val) (E : (signature V).EventType) (he : w.event = .some E)
    (hl : IsLive symbols M w.place w.time) :
    ∃ e ∈ M.history.val, e.place = p ∧ ObservedAt M e (.ofEvent E) := by
  have ha := thyLive_knowledgeDiamond hf.1 [] (.ofEvent E) (.event E)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have hpre : ⟪finalWorld M p⟫ ⊨[M] ⤒ᶠ (♢ᶠ↓[[]] (symbols.live ∧ᶠ .ofEvent E)) := by
    apply (Sat.atEnd ..).mpr
    exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w hl (ofEvent_iff.mpr ⟨he,hw⟩)⟩
  obtain ⟨e,he,hep,ho⟩ := (Sat.sometime ..).mp (ha hpre hp)
  exact ⟨e,he,hep,observedAt_iff.mpr ho⟩

/-- Agreement of certificates needs only the shared sequential signer. -/
theorem certificates_agree {M : Model (signature V) P} {N : Nat}
    (hr : Rules M.learner N M.history) (hE : EnvOK symbols M)
    {a b v u : V} (hc : ∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b)
    {d e : World P (signature V).EventType} (hd : d ∈ M.history.val) (he : e ∈ M.history.val)
    (hcd : HBB4.HasCert M.learner a d ⟨.echo,[v]⟩)
    (hce : HBB4.HasCert M.learner b e ⟨.echo,[u]⟩) : v = u := by
  obtain ⟨Q,hQ,hq⟩ := hcd
  obtain ⟨R,hR,hr'⟩ := hce
  let p : P := Classical.ofNonempty
  obtain ⟨q,hqQR,hseq⟩ := (sat_diamond_pair_iff (M := M)
    (w := finalWorld M p) (l := a) (l' := b) (φ := Formula.seq)).mp
      (hE (PreHistory.happensBeforeEq_refl _) (hc p)) Q hQ R hR
  obtain ⟨s,hs,hsp,hsv⟩ := hq q hqQR.1
  obtain ⟨t,ht,htp,htu⟩ := hr' q hqQR.2
  have hsM := M.history.time_subset hd s hs
  have htM := M.history.time_subset he t ht
  rcases hseq s t hsM htM hsp htp with hst | hts | hst
  · exact (echo_rule hr htM htu).2 s hst (hsp.trans htp.symm) v hsv
  · exact ((echo_rule hr hsM hsv).2 t hts (htp.trans hsp.symm) u htu).symm
  · subst t
    have ha := congrArg Signature.Event.args (MaybeEvent.some.inj (hsv.symm.trans htu))
    simp at ha; exact ha

 theorem live_echoes_unique {M : Model (signature V) P} {N : Nat}
    (hr : Rules M.learner N M.history) (hf : Fair M)
    (hU : UniqueOccurrence M symbols.propose) {v : V}
    (hO : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] symbols.live) ∧ ObservedAt M e (symbols.propose v))
    (p : P) (hp : IsLive symbols M p M.history.val) : OccursAt M p (echo v) := by
  obtain ⟨e,he,hl,hobs⟩ := hO
  have hknown : ⟪finalWorld M p⟫ ⊨[M]
      ⤒ᶠ (♢ᶠ↓[[]] (symbols.live ∧ᶠ ♢ᶠ↓[[]] (symbols.propose v))) := by
    apply (Sat.atEnd ..).mpr
    exact observedAt_iff.mp ⟨e,he,Sat.and_intro M e hl (observedAt_iff.mp hobs)⟩
  have ha := thyLive_knowledgeDiamond hf.1 [] (♢ᶠ↓[[]] (symbols.propose v))
    (.known _) (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  obtain ⟨t,ht,htp,hprop⟩ := (Sat.sometime ..).mp (ha hknown hp)
  obtain ⟨s,hs,hse⟩ := observedAt_iff.mpr hprop
  obtain ⟨z₀,hz₀,hz₀e⟩ := observedAt_iff.mpr hse
  obtain ⟨u,hu⟩ := hf.2.1 t ht (live_at_event hf.1 hp ht htp) v
    ⟨z₀,accessible_trans (M.time_le_of_mem ht) hz₀ hs,(ofEvent_iff.mp hz₀e).1⟩
  obtain ⟨q,hq,hqp,hqe⟩ := hu
  obtain ⟨z,hz,hze⟩ := (echo_rule hr hq (ofEvent_iff.mp hqe).1).1
  obtain ⟨value,_,honly⟩ := hU
  obtain ⟨s₀,hs₀,hs₀e⟩ := hobs
  have hv := honly v ⟨s₀,M.history.time_subset he s₀ hs₀,hs₀e⟩
  have hu := honly u ⟨z,M.history.time_subset hq z hz,ofEvent_iff.mpr
    ⟨hze,M.history.time_subset hq z hz⟩⟩
  have huv : u = v := hu.trans hv.symm
  rw [huv] at hqe
  exact ⟨q,hq,hqp.trans htp,hqe⟩

 theorem deliver_of_live_echo_quorum {M : Model (signature V) P} (hf : Fair M)
    {l v : V} (hQ : ⊨[M] □ᶠ↓[[l]] (symbols.live ∧ᶠ echo v))
    (p : P) (hp : IsLive symbols M p M.history.val) : OccursAt M p (symbols.deliver l v) := by
  have hk := live_eventually_knows_box (M := M) (hTheory := hf.1)
    (hAllowed := KnowledgeBody.event _) (hQuorum := hQ)
  obtain ⟨t,ht,htp,hcert⟩ := (Sat.sometime ..).mp ((hk p) hp)
  have ho := hf.2.2 t ht (live_at_event hf.1 hp ht htp) l v
    ((HBB4.cert_iff (M.time_le_of_mem ht) l ⟨.echo,[v]⟩).mp hcert)
  obtain ⟨e,he,hep,hs⟩ := ho
  exact ⟨e,he,hep.trans htp,hs⟩


/-- Interpretation used by completion; local permissions never inspect live. -/
def run (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (Live : Set P) (H : History P (signature V).EventType) : Model (signature V) P where
  history := H
  learner := T
  predInterp := fun p h atom =>
    (atom = ⟨symbols.liveSymb,[]⟩ ∧ p ∈ Live) ∨
    ∃ a b, atom = ⟨symbols.correlationSymb,[a,b]⟩ ∧ κ p h a b

 theorem run_live (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (Live : Set P) (H : History P (signature V).EventType) (w : World P (signature V).EventType) :
    (⟪w⟫ ⊨[run T κ Live H] symbols.live) ↔ w.place ∈ Live := by
  constructor
  · rintro (⟨_,hp⟩ | ⟨a,b,he,_⟩)
    · exact hp
    · have := congrArg Signature.AtomicPred.args he
      simp at this
  · exact fun hp => Or.inl ⟨rfl,hp⟩

 theorem run_corr (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (Live : Set P) (H : History P (signature V).EventType) :
    corrOf symbols (run T κ Live H) = κ := by
  funext p h a b
  apply propext
  constructor
  · rintro (⟨he,_⟩ | ⟨a',b',he,hc⟩)
    · have := congrArg Signature.AtomicPred.args he
      simp at this
    · have hv : a = a' ∧ b = b' := by simpa using congrArg Signature.AtomicPred.args he
      obtain ⟨rfl,rfl⟩ := hv
      exact hc
  · exact fun hc => Or.inr ⟨a,b,rfl,hc⟩

/-- Diagonal correlation is environment-valid when every participant is sequential. -/
theorem envOK_of_diagonal {M : Model (signature V) P}
    (hdiag : ∀ (w : World P (signature V).EventType), w.time ⪯ M.history.val →
      ∀ a b, Correlated M symbols.correlationSymb w a b → a = b)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p M.history.val) :
    EnvOK symbols M := by
  intro w hw a b hab
  have hab' := hdiag w hw a b hab
  subst b
  apply (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := a) (φ := Formula.seq)).mpr
  intro Q hQ R hR
  obtain ⟨p,hp,hp'⟩ := (M.learner a).pairwiseInter hQ hR
  refine ⟨p,⟨hp,hp'⟩,?_⟩
  exact Params.isSequential_mono (PreHistory.subset_of_happensBeforeEq
    (fun _ hh => History.subset_of_happensBefore hh) hw) (hseq p)

/-- Invariance needed from the environment, proved separately for each clock.
It concerns only sequentiality and permitted histories, not completion. -/
def EnvironmentStable (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) : Prop :=
  ∀ M : Model (signature V) P, M.learner = T → corrOf symbols M = κ →
    EnvOK symbols M → ∀ H : History P (signature V).EventType,
    Rules T N H →
    (∀ p, isSequential (Event := (signature V).EventType) p H.val ↔
      isSequential (Event := (signature V).EventType) p M.history.val) →
    ∀ Live, EnvOK symbols (run T κ Live H)

namespace Completion
open HBB4.Stable.Construction (append mem_append append_subset append_mem)

inductive Action (V : Type) where
  | echo (v : V)
  | deliver (l v : V)

def Action.atom : Action V → (signature V).EventType
  | .echo v => ⟨.echo,[v]⟩
  | .deliver l v => ⟨.deliverSlow,[l,v]⟩

def Present (H : History P (signature V).EventType) (p : P) (a : Action V) : Prop :=
  ∃ t ∈ H.val, t.place = p ∧ t.event = .some a.atom

def Eligible (T : Topology (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) (p : P) (a : Action V) : Prop :=
  p ∈ Live ∧ match a with
  | .echo v => Proposed H.val v ∧ ∀ u, ¬ Present H p (.echo u)
  | .deliver l v => HBB4.HasCert T l (p,†,H.val) ⟨.echo,[v]⟩

/-- The visible history grows; the original history is retained separately. -/
structure Good (T : Topology (signature V) P) (N : Nat)
    (A W : History P (signature V).EventType) (Live : Set P)
    (H : History P (signature V).EventType) : Prop where
  rules : Rules T N H
  subset : W.val ⊆ H.val
  old : ∀ t ∈ H.val, t ∈ A.val → t ∈ W.val
  newOnly : ∀ t ∈ H.val, t ∉ A.val → t.place ∈ Live ∧
    ∀ v, t.event ≠ .some ⟨.propose,[v]⟩
  sequential : ∀ p, isSequential (Event := (signature V).EventType) p (unionHist A H).val ↔
    isSequential (Event := (signature V).EventType) p A.val

def pad (n : Nat) (H : History P (signature V).EventType) (p : P) : History P (signature V).EventType :=
  match n with
  | 0 => H
  | n+1 => append (pad n H p) p †

omit [Nonempty P] in
 theorem pad_subset (n : Nat) (H : History P (signature V).EventType) (p : P) :
    H.val ⊆ (pad n H p).val := by
  induction n with
  | zero => exact fun _ ht => ht
  | succ n ih => exact fun t ht => append_subset _ _ _ t (ih t ht)

omit [Nonempty P] in
 theorem pad_depth (n : Nat) (H : History P (signature V).EventType) (p : P) :
    n ≤ PreHistory.height (pad n H p).val := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt := PreHistory.height_lt_of_happensBefore
      (History.happensBefore_of_mem (append_mem (pad n H p) p †))
    change PreHistory.height (pad n H p).val < PreHistory.height (pad (n+1) H p).val at hlt
    omega

omit [Nonempty P] in
 theorem rules_append {T : Topology (signature V) P} {N : Nat}
    {H : History P (signature V).EventType} (hr : Rules T N H)
    {p : P} {e : MaybeEvent (signature V).EventType}
    (hnew : ∀ E, e = .some E → Permitted T N (p,e,H.val)) :
    Rules T N (append H p e) := by
  intro t ht E he
  rcases mem_append.mp ht with rfl | ht
  · exact hnew E he
  · exact hr t ht E he

omit [Nonempty P] in
 theorem good_append {T : Topology (signature V) P} {N : Nat}
    {A W H : History P (signature V).EventType} {Live : Set P}
    (hg : Good T N A W Live H)
    (hvis : ∀ t ∈ A.val, t.place ∈ Live → t ∈ W.val)
    {p : P} (hp : p ∈ Live) {e : MaybeEvent (signature V).EventType}
    (hr : ∀ E, e = .some E → Permitted T N (p,e,H.val))
    (hn : ∀ v, e ≠ .some ⟨.propose,[v]⟩) :
    Good T N A W Live (append H p e) := by
  refine ⟨rules_append hg.rules hr, fun t ht => append_subset H p e t (hg.subset t ht), ?_, ?_, ?_⟩
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · exact hvis _ htA hp
    · exact hg.old t ht htA
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · exact ⟨hp,hn⟩
    · exact hg.newOnly t ht htA
  · intro q
    exact (HiddenObservation.union_append_sequential_iff (fun t ht htp =>
      hg.subset t (hvis t ht (htp ▸ hp)))).trans (hg.sequential q)

omit [Nonempty P] in
 theorem good_pad {T : Topology (signature V) P} {N : Nat}
    {A W H : History P (signature V).EventType} {Live : Set P}
    (hg : Good T N A W Live H)
    (hvis : ∀ t ∈ A.val, t.place ∈ Live → t ∈ W.val)
    {p : P} (hp : p ∈ Live) (n : Nat) : Good T N A W Live (pad n H p) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact good_append ih hvis hp (by intro E h; cases h) (by intro v h; cases h)

omit [Nonempty P] in
 theorem grow {T : Topology (signature V) P} {N : Nat}
    {A W H : History P (signature V).EventType} {Live : Set P}
    (hg : Good T N A W Live H)
    (hvis : ∀ t ∈ A.val, t.place ∈ Live → t ∈ W.val)
    {p : P} {a : Action V} (ha : Eligible T Live H p a) :
    ∃ K, Good T N A W Live K ∧ H.val ⊆ K.val ∧ Present K p a := by
  rcases ha with ⟨hp,ha⟩
  cases a with
  | echo v =>
    refine ⟨append H p (.some ⟨.echo,[v]⟩), ?_, append_subset _ _ _, ?_⟩
    · apply good_append hg hvis hp
      · intro E he
        right; left
        exact ⟨v,rfl,ha.1,fun t ht htp u hu => False.elim (ha.2 u ⟨t,ht,htp,hu⟩)⟩
      · intro u he; cases he
    · exact ⟨(p,.some ⟨.echo,[v]⟩,H.val),append_mem _ _ _,rfl,rfl⟩
  | deliver l v =>
    let K := pad N H p
    refine ⟨append K p (.some ⟨.deliverSlow,[l,v]⟩), ?_, ?_, ?_⟩
    · apply good_append (good_pad hg hvis hp N) hvis hp
      · intro E he
        right; right
        refine ⟨l,v,rfl,?_,pad_depth N H p⟩
        obtain ⟨Q,hQ,hall⟩ := ha
        exact ⟨Q,hQ,fun q hq => by
          obtain ⟨t,ht,htp,hte⟩ := hall q hq
          exact ⟨t,pad_subset N H p t ht,htp,hte⟩⟩
      · intro u he; cases he
    · exact fun t ht => append_subset K p _ t (pad_subset N H p t ht)
    · exact ⟨(p,.some ⟨.deliverSlow,[l,v]⟩,K.val),append_mem _ _ _,rfl,rfl⟩

omit [Nonempty P] in
 theorem good_twice {T : Topology (signature V) P} {N : Nat}
    {A W H : History P (signature V).EventType} {Live : Set P}
    (hg : Good T N A W Live H)
    (hvis : ∀ t ∈ A.val, t.place ∈ Live → t ∈ W.val)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live) :
    Good T N A W Live (ObservationClosure.twice H ps) := by
  refine ⟨?_,fun t ht => ObservationClosure.subset_twice H ps t (hg.subset t ht),?_,?_,?_⟩
  · intro t ht E he
    exact hg.rules t (ObservationClosure.twice_atom_original ht he) E he
  · intro t ht htA
    by_cases htH : t ∈ H.val
    · exact hg.old t htH htA
    · exact hvis t htA ((hps t.place).mp (ObservationClosure.twice_new ht htH).1)
  · intro t ht htA
    by_cases htH : t ∈ H.val
    · exact hg.newOnly t htH htA
    · obtain ⟨hp,he⟩ := ObservationClosure.twice_new ht htH
      exact ⟨(hps t.place).mp hp,fun v hv => by rw [he] at hv; cases hv⟩
  · intro p
    exact (HiddenObservation.union_twice_sequential_iff (fun t ht hp =>
      hg.subset t (hvis t ht ((hps t.place).mp hp)))).trans (hg.sequential p)

 def actions (vs : List V) : List (Action V) :=
  vs.map .echo ++ vs.flatMap (fun l => vs.map (Action.deliver l))

 theorem actions_complete (vs : List V) (hvs : ∀ v, v ∈ vs) (a : Action V) : a ∈ actions vs := by
  cases a with
  | echo v => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v,hvs v,rfl⟩))
  | deliver l v => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨l,hvs l,List.mem_map.mpr ⟨v,hvs v,rfl⟩⟩))

omit [Nonempty P] in
 theorem present_mono {H K : History P (signature V).EventType} (h : H.val ⊆ K.val)
    {p : P} {a : Action V} : Present H p a → Present K p a := by
  rintro ⟨t,ht,hp,he⟩
  exact ⟨t,h t ht,hp,he⟩

/-- Complete every finite prefix while retaining any prescribed hidden worlds. -/
theorem complete (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M : Model (signature V) P) (hr : Rules M.learner N M.history)
    (hT : M.learner = T) (hκ : corrOf symbols M = κ) (he : EnvOK symbols M)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M.history.val)
    (hdown : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvisible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M', Rules M'.learner N M'.history ∧ Fair M' ∧ EnvOK symbols M' ∧
      M'.learner = M.learner ∧ corrOf symbols M' = corrOf symbols M ∧
      (∀ p h, IsLive symbols M' p h ↔ p ∈ Live) ∧ M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  classical
  let W := filterHist M.history Vis (fun t ht hv u hu => hdown t ht hv u hu)
  have hWA : W.val ⊆ M.history.val := fun t ht => (mem_filterHist.mp ht).1
  have hvis : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ W.val :=
    fun t ht hp => mem_filterHist.mpr ⟨ht,hvisible t ht hp⟩
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨hparticipants p,h⟩⟩
  have initial : Good T N M.history W Live W := by
    refine ⟨?_,fun _ ht => ht,fun _ ht _ => ht,?_,?_⟩
    · intro t ht E hE
      exact hT ▸ hr t (hWA t ht) E hE
    · intro t ht hn
      exact (hn (hWA t ht)).elim
    · intro p
      exact ⟨fun hs => isSequential_of_events_in
        (fun t ht _ => mem_unionHist.mpr (Or.inl ht)) hs,
        fun hs => isSequential_of_events_in (fun t ht _ => by
          rcases mem_unionHist.mp ht with ht | ht
          · exact ht
          · exact hWA t ht) hs⟩
  let pairs := ps.flatMap (fun p => (actions values).map (fun a => (p,a)))
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated pairs
    (Good T N M.history W Live) (fun H x => Present H x.1 x.2)
    (fun H x => Eligible T Live H x.1 x.2) ⟨W,initial⟩ (by
      intro H hg x _ hx _
      obtain ⟨K,hK,hsub,hnew⟩ := grow hg hvis hx
      exact ⟨K,hK,fun y hy => present_mono hsub hy,hnew⟩)
  have sat : ∀ p a, Eligible T Live H p a → Present H p a := by
    intro p a ha
    exact hsat (p,a) (List.mem_flatMap.mpr ⟨p,(hps p).mpr ha.1,
      List.mem_map.mpr ⟨a,actions_complete values hvalues a,rfl⟩⟩) ha
  let C := ObservationClosure.twice H ps
  let F := unionHist M.history C
  let M' := run T κ Live F
  have hC := good_twice hg hvis ps hps
  have hCF : C.val ⊆ F.val := fun t ht => mem_unionHist.mpr (Or.inr ht)
  have hliveC : ∀ t ∈ F.val, t.place ∈ Live → t ∈ C.val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hC.subset t (hvis t ht hp)
    · exact ht
  have hFR : Rules T N F := by
    intro t ht E hE
    rcases mem_unionHist.mp ht with ht | ht
    · exact hT ▸ hr t ht E hE
    · exact hC.rules t ht E hE
  have htLive : Theory.Valid (M := M') (ThyLive symbols.liveSymb) :=
    HiddenObservation.thyLive hCF
      (fun w => (run_live T κ Live F w).trans (hps w.place).symm)
      (fun t ht hp => hliveC t ht ((hps t.place).mp hp))
      (fun p hp => (hC.sequential p).mpr (hlive p ((hps p).mp hp)))
  have atomH : ∀ t ∈ F.val, t.place ∈ Live → ∀ u ∈ t.time, ∀ E,
      u.event = .some E → u ∈ H.val := by
    intro t ht hp u hu E hE
    exact ObservationClosure.twice_atom_original
      (C.time_subset (hliveC t ht hp) u hu) hE
  have present_occ : ∀ p a, Present H p a →
      OccursAt M' p (.ofEvent a.atom) := by
    rintro p a ⟨t,ht,htp,hE⟩
    have htM : t ∈ M'.history.val := hCF t (ObservationClosure.subset_twice H ps t ht)
    exact ⟨t,htM,htp,ofEvent_iff.mpr ⟨hE,htM⟩⟩
  have hfair : Fair M' := by
    refine ⟨htLive,?_,?_⟩
    · intro t ht hl v hprop
      have hp : t.place ∈ Live := (run_live T κ Live F t).mp hl
      by_cases he : ∃ u, Present H t.place (.echo u)
      · obtain ⟨u,hu⟩ := he
        exact ⟨u,present_occ _ _ hu⟩
      · obtain ⟨u,hu,hE⟩ := hprop
        have huH := atomH t ht hp u hu _ hE
        have ha : Eligible T Live H t.place (.echo v) :=
          ⟨hp,⟨u,huH,hE⟩,fun u hu => he ⟨u,hu⟩⟩
        exact ⟨v,present_occ _ _ (sat _ _ ha)⟩
    · intro t ht hl l v hcert
      have hp : t.place ∈ Live := (run_live T κ Live F t).mp hl
      have hc : HBB4.HasCert T l (t.place,†,H.val) ⟨.echo,[v]⟩ := by
        obtain ⟨Q,hQ,hall⟩ := hcert
        refine ⟨Q,hQ,fun q hq => ?_⟩
        obtain ⟨u,hu,hup,hE⟩ := hall q hq
        exact ⟨u,atomH t ht hp u hu _ hE,hup,hE⟩
      exact present_occ _ (.deliver l v) (sat _ (.deliver l v) ⟨hp,hc⟩)
  refine ⟨M',hFR,hfair,hstable M hT hκ he F hFR hC.sequential Live,
    hT.symm,(run_corr T κ Live F).trans hκ.symm,
    fun p h => run_live T κ Live F (p,†,h),
    fun t ht => mem_unionHist.mpr (Or.inl ht),?_⟩
  intro t ht hn
  have htC : t ∈ C.val := (mem_unionHist.mp ht).resolve_left hn
  obtain ⟨hp,hnotprop⟩ := hC.newOnly t htC hn
  refine ⟨hp,hnotprop,?_⟩
  intro u hu huA
  have huC := C.time_subset htC u hu
  exact (mem_filterHist.mp (hC.old u huC huA)).2

end Completion

/-- The padded echo protocol, including its finite completion construction. -/
def protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P symbols where
  executions := fun M => Rules M.learner N M.history
  env := fun M => M.learner = T ∧ corrOf symbols M = κ ∧ EnvOK symbols M
  fair := Fair
  fair_sequential := fun M hf p hp => fair_sequential hf p hp
  fair_observes := fun M hf p hp w hw E he hl => fair_observes hf p hp w hw E he hl
  local_closure := by
    intro M h w hw E he
    obtain ⟨M',hr,hT,_,hw'⟩ := h w hw E he
    exact hT ▸ hr w hw' E he
  propose_free := by
    intro M M' hr hT _ w v hev hmem t ht E hE
    rcases (hmem t).mp ht with ht | rfl
    · exact hT.symm ▸ hr t ht E hE
    · exact Or.inl ⟨v,hev⟩
  fair_completion := by
    intro M hr henv Live hlive
    obtain ⟨M',hr',hf,he,hT,hκ,hl,hsub,hnew⟩ := Completion.complete T κ N hstable
      participants hparticipants values hvalues M hr henv.1 henv.2.1 henv.2.2 Live Set.univ
      hlive (by intros; trivial) (by intros; trivial)
    exact ⟨M',hr',hf,⟨hT.trans henv.1,hκ.trans henv.2.1,he⟩,
      hT,hκ,hl,hsub,fun w hw hn => ⟨(hnew w hw hn).1,(hnew w hw hn).2.1⟩⟩

 theorem hiding_completion (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol T κ N hstable participants hparticipants values hvalues).HidingCompletion := by
  intro M hr henv Live Vis hlive hdown hvis
  obtain ⟨M',hr',hf,he,hT,hκ,hl,hsub,hnew⟩ := Completion.complete T κ N hstable
    participants hparticipants values hvalues M hr henv.1 henv.2.1 henv.2.2
    Live Vis hlive hdown hvis
  exact ⟨M',hr',hf,⟨hT.trans henv.1,hκ.trans henv.2.1,he⟩,hT,hκ,hl,hsub,
    fun w hw hn => ⟨(hnew w hw hn).1,(hnew w hw hn).2.2⟩⟩

 theorem correct (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (base : V → Set P)
    (hbase : ∀ l Q, Q ∈ (T l).quorums ↔ base l ⊆ Q)
    (hdiag : ∀ M : Model (signature V) P, Rules M.learner N M.history →
      M.learner = T → corrOf symbols M = κ → EnvOK symbols M → ∀ a b,
      (∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b) → a = b) :
    (protocol T κ N hstable participants hparticipants values hvalues).Correct := by
  refine ⟨?_,?_,?_⟩
  · intro M hr henv a b v u hc hd he
    obtain ⟨d,hd,hde⟩ := hd
    obtain ⟨e,he,hee⟩ := he
    exact certificates_agree hr henv.2.2 hc hd he
      (delivery_rule hr hd (ofEvent_iff.mp hde).1).1
      (delivery_rule hr he (ofEvent_iff.mp hee).1).1
  · intro M hr henv hf l v hQ hU hO p hp
    have hevery := live_echoes_unique hr hf hU hO
    obtain ⟨Q,hQ,hall⟩ := hQ
    have hc : ⊨[M] □ᶠ↓[[l]] (symbols.live ∧ᶠ echo v) := by
      intro q
      apply quorum_exists_iff.mpr
      refine ⟨Q,hQ,fun r hr => ?_⟩
      obtain ⟨t,ht,htr,hte⟩ := hevery r (hall r hr)
      exact ⟨t,ht,htr,Sat.and_intro M t (live_at_event hf.1 (hall r hr) ht htr) hte⟩
    exact deliver_of_live_echo_quorum hf hc p hp
  · intro M hr henv hf a b v hc hQ hd p hp
    have hab : a = b := hdiag M hr henv.1 henv.2.1 henv.2.2 a b hc
    subst b
    obtain ⟨d,hd,hde⟩ := hd
    obtain ⟨Q,hQc,hall⟩ := (delivery_rule hr hd (ofEvent_iff.mp hde).1).1
    obtain ⟨R,hR,hlive⟩ := hQ
    have hQT : Q ∈ (T a).quorums := henv.1 ▸ hQc
    have hRT : R ∈ (T a).quorums := henv.1 ▸ hR
    have hbaseQ := (hbase a Q).mp hQT
    have hbaseR := (hbase a R).mp hRT
    have hbaseT : base a ∈ (M.learner a).quorums := by
      rw [henv.1]
      exact (hbase a (base a)).mpr (fun _ hx => hx)
    have hc' : ⊨[M] □ᶠ↓[[a]] (symbols.live ∧ᶠ echo v) := by
      intro q
      apply quorum_exists_iff.mpr
      refine ⟨base a,hbaseT,fun r hr => ?_⟩
      obtain ⟨t,ht,htr,hte⟩ := hall r (hbaseQ hr)
      have htM := M.history.time_subset hd t ht
      exact ⟨t,htM,htr,Sat.and_intro M t
        (live_at_event hf.1 (hlive r (hbaseR hr)) htM htr)
        (ofEvent_iff.mpr ⟨hte,htM⟩)⟩
    exact deliver_of_live_echo_quorum hf hc' p hp

end ModalDistribution.LowerBound.PaddedEcho
