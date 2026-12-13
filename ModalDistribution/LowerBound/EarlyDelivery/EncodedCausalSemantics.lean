import ModalDistribution.LowerBound.EarlyDelivery.EncodedCausalEnvironment

/-! # Observable-event transport through the fixed-signature encoding -/
namespace ModalDistribution.LowerBound.EncodedCausal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {S : Signature} {P : Type} [Nonempty P]
variable (σ : ThyHBB4.ProtocolSignature S)

omit [Nonempty P] in
 theorem event_decode (H : History P (Canonical S).EventType) (hH : SourceRange (S := S) H)
    {t : World P (Canonical S).EventType} (ht : t ∈ H.val)
    (a : FixedSignatureEncoding.Atom S.Value)
    (he : encodeLabel σ t.event = .some (FixedSignatureEncoding.encode σ a)) :
    t.event = .some (FixedSignatureEncoding.canonical a) := by
  have h := congrArg (decodeLabel σ) he
  rw [source_label_roundtrip σ (hH t ht),decode_atom] at h
  exact h

 theorem occursAt_encode (M : Model (Canonical S) P) (N : Model S P)
    (hH : N.history.val = (encodeHistory σ M.history).val) (hR : SourceRange (S := S) M.history)
    (p : P) (a : FixedSignatureEncoding.Atom S.Value) :
    OccursAt N p (.ofEvent (FixedSignatureEncoding.encode σ a)) ↔
      OccursAt M p (.ofEvent (FixedSignatureEncoding.canonical a)) := by
  constructor
  · rintro ⟨t,ht,htp,hte⟩
    rw [hH] at ht
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) M.history.val t).mp ht
    have he : s.event = .some (FixedSignatureEncoding.canonical a) :=
      event_decode σ M.history hR hs a (ofEvent_iff.mp hte).1
    exact ⟨s,hs,htp,ofEvent_iff.mpr ⟨he,hs⟩⟩
  · rintro ⟨t,ht,htp,hte⟩
    let u := HistoryRelabel.world (encodeLabel σ) t
    have hu : u ∈ N.history.val := by rw [hH]; exact HistoryRelabel.mem_map _ ht
    refine ⟨u,hu,htp,ofEvent_iff.mpr ⟨?_,hu⟩⟩
    change encodeLabel σ t.event = _
    rw [(ofEvent_iff.mp hte).1,encode_atom]

 theorem occurs_encode (M : Model (Canonical S) P) (N : Model S P)
    (hH : N.history.val = (encodeHistory σ M.history).val) (hR : SourceRange (S := S) M.history)
    (a : FixedSignatureEncoding.Atom S.Value) :
    Occurs N (.ofEvent (FixedSignatureEncoding.encode σ a)) ↔
      Occurs M (.ofEvent (FixedSignatureEncoding.canonical a)) := by
  constructor
  · rintro ⟨t,ht,hte⟩
    obtain ⟨s,hs,_,hse⟩ := (occursAt_encode σ M N hH hR t.place a).mp ⟨t,ht,rfl,hte⟩
    exact ⟨s,hs,hse⟩
  · rintro ⟨t,ht,hte⟩
    obtain ⟨s,hs,_,hse⟩ := (occursAt_encode σ M N hH hR t.place a).mpr ⟨t,ht,rfl,hte⟩
    exact ⟨s,hs,hse⟩

 theorem observed_encode (M : Model (Canonical S) P) (N : Model S P)
    (hH : N.history.val = (encodeHistory σ M.history).val) (hR : SourceRange (S := S) M.history)
    (w : World P (Canonical S).EventType) (hw : w ∈ M.history.val)
    (a : FixedSignatureEncoding.Atom S.Value) :
    ObservedAt N (HistoryRelabel.world (encodeLabel σ) w) (.ofEvent (FixedSignatureEncoding.encode σ a)) ↔
      ObservedAt M w (.ofEvent (FixedSignatureEncoding.canonical a)) := by
  constructor
  · rintro ⟨t,ht,hte⟩
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) w.time t).mp ht
    have hsM := M.history.time_subset hw s hs
    have he := event_decode σ M.history hR hsM a (ofEvent_iff.mp hte).1
    exact ⟨s,hs,ofEvent_iff.mpr ⟨he,hsM⟩⟩
  · rintro ⟨t,ht,hte⟩
    let u := HistoryRelabel.world (encodeLabel σ) t
    have htM := M.history.time_subset hw t ht
    have hu : u ∈ N.history.val := by rw [hH]; exact HistoryRelabel.mem_map _ htM
    refine ⟨u,HistoryRelabel.mem_map _ ht,ofEvent_iff.mpr ⟨?_,hu⟩⟩
    change encodeLabel σ t.event = _
    rw [(ofEvent_iff.mp hte).1,encode_atom]

 def Happy (M : Model S P) : Prop :=
  ∀ l v : S.Value,
    (∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, IsLive σ M p M.history.val) →
    UniqueOccurrence M σ.propose →
    (∃ e ∈ M.history.val, IsLive σ M e.place e.time ∧ ObservedAt M e (σ.propose v)) →
    ∀ p, IsLive σ M p M.history.val → OccursAt M p (σ.deliver l v)

 def Cascade (M : Model S P) : Prop :=
  ∀ a b v : S.Value,
    (∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b) →
    (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive σ M p M.history.val) →
    Occurs M (σ.deliver a v) → ∀ p, IsLive σ M p M.history.val → OccursAt M p (σ.deliver b v)

/-- The literal interface permits complete dissemination. Its two liveness
clauses are established by transporting the saturated source execution. -/
def Fair (M : Model S P) : Prop :=
  (∀ p, IsLive σ M p M.history.val → isSequential (Event := S.EventType) p M.history.val) ∧
  (∀ p, IsLive σ M p M.history.val → ∀ t ∈ M.history.val, ∀ E : S.EventType,
    t.event = .some E → ∃ u ∈ M.history.val, u.place = p ∧ t ≪ u) ∧ Happy σ M ∧ Cascade σ M

 theorem fair_encode (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (M : Model (Canonical S) P) (hT : M.learner = T)
    (hκ : corrOf (symbols B).toBase M = (context σ T κ).κ)
    (Live : Set P) (hlive : ∀ p h, IsLive (symbols B).toBase M p h ↔ p ∈ Live)
    (hR : SourceRange (S := S) M.history) (hf : Causal.Fair B M) :
    Fair σ (EnvironmentOperations.model σ T κ Live (encodeHistory σ M.history)) := by
  let N := EnvironmentOperations.model σ T κ Live (encodeHistory σ M.history)
  have hlN := EnvironmentOperations.model_live σ T κ Live (encodeHistory σ M.history)
  have hκN := EnvironmentOperations.model_correlation σ T κ Live (encodeHistory σ M.history)
  have live (p : P) : IsLive σ N p N.history.val ↔ IsLive (symbols B).toBase M p M.history.val :=
    (hlN p _).trans (hlive p _).symm
  have occ := occurs_encode σ M N rfl hR
  have occAt := occursAt_encode σ M N rfl hR
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    have hs := thyLive_liveSeq hf.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) ((live p).mp hp)
    exact HistoryRelabel.sequential_forward (encodeLabel σ) hs
  · intro p hp t ht E hE
    obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) M.history.val t).mp ht
    cases he : s.event with
    | none => change encodeLabel σ s.event = .some E at hE; rw [he,encode_null] at hE; cases hE
    | some F =>
      obtain ⟨u,hu,hup,hsu⟩ := hf.2.1 p ((live p).mp hp) s hs F he
      exact ⟨HistoryRelabel.world (encodeLabel σ) u,HistoryRelabel.mem_map _ hu,hup,
        HistoryRelabel.accessible_forward _ hsu⟩
  · intro l v hQ hU hO p hp
    have hQM : ∃ Q ∈ (M.learner l).quorums, ∀ q ∈ Q, IsLive (symbols B).toBase M q M.history.val := by
      obtain ⟨Q,hQ,hall⟩ := hQ
      exact ⟨Q,hT ▸ hQ,fun q hq => (live q).mp (hall q hq)⟩
    have hUM : UniqueOccurrence M (symbols B).propose := by
      obtain ⟨u,hu,honly⟩ := hU
      exact ⟨u,(occ (.propose u)).mp hu,fun z hz => honly z ((occ (.propose z)).mpr hz)⟩
    have hOM : ∃ e ∈ M.history.val, IsLive (symbols B).toBase M e.place e.time ∧
        ObservedAt M e ((symbols B).propose v) := by
      obtain ⟨e,he,hl,ho⟩ := hO
      obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) M.history.val e).mp he
      exact ⟨s,hs,(hlive s.place s.time).mpr ((hlN s.place _).mp hl),
        (observed_encode σ M N rfl hR s hs (.propose v)).mp ho⟩
    exact (occAt p (.deliver l v)).mpr (hf.2.2.1 l v hQM hUM hOM p ((live p).mp hp))
  · intro a b v hc hQ hd p hp
    have hcM : ∀ q, Correlated M (symbols B).correlationSymb (finalWorld M q) a b := by
      intro q
      have h := hc q
      change corrOf σ N q N.history.val a b at h
      rw [hκN] at h
      change corrOf (symbols B).toBase M q M.history.val a b
      rw [hκ]
      exact h
    have hQM : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, IsLive (symbols B).toBase M q M.history.val := by
      obtain ⟨Q,hQ,hall⟩ := hQ
      exact ⟨Q,hT ▸ hQ,fun q hq => (live q).mp (hall q hq)⟩
    exact (occAt p (.deliver b v)).mpr (hf.2.2.2 a b v hcM hQM ((occ (.deliver a v)).mp hd) p ((live p).mp hp))

end ModalDistribution.LowerBound.EncodedCausal
