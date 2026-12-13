import ModalDistribution.LowerBound.EarlyDelivery.FixedSignatureEncoding
import ModalDistribution.LowerBound.EarlyDelivery.CausalProtocol

/-! # Environment transport for the fixed-signature compiler -/
namespace ModalDistribution.LowerBound.EncodedCausal
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable (σ : ThyHBB4.ProtocolSignature S)

abbrev Canonical (S : Signature) := signature S.Value

noncomputable def encodeLabel : MaybeEvent (Canonical S).EventType → MaybeEvent S.EventType :=
  FixedSignatureEncoding.label σ ∘ HistoryRelabel.inverse FixedSignatureEncoding.canonicalLabel

noncomputable def decodeLabel : MaybeEvent S.EventType → MaybeEvent (Canonical S).EventType :=
  FixedSignatureEncoding.canonicalLabel ∘ HistoryRelabel.inverse (FixedSignatureEncoding.label σ)

 theorem encode_atom (a : FixedSignatureEncoding.Atom S.Value) :
    encodeLabel σ (.some (FixedSignatureEncoding.canonical a)) = .some (FixedSignatureEncoding.encode σ a) := by
  change FixedSignatureEncoding.label σ
    (HistoryRelabel.inverse FixedSignatureEncoding.canonicalLabel (FixedSignatureEncoding.canonicalLabel (.some a))) = _
  rw [HistoryRelabel.inverse_apply _ FixedSignatureEncoding.canonicalLabel_injective]
  rfl

 theorem decode_atom (a : FixedSignatureEncoding.Atom S.Value) :
    decodeLabel σ (.some (FixedSignatureEncoding.encode σ a)) = .some (FixedSignatureEncoding.canonical a) := by
  change FixedSignatureEncoding.canonicalLabel
    (HistoryRelabel.inverse (FixedSignatureEncoding.label σ) (FixedSignatureEncoding.label σ (.some a))) = _
  rw [HistoryRelabel.inverse_apply _ (FixedSignatureEncoding.label_injective σ)]
  rfl

 theorem encode_null : encodeLabel σ (.none : MaybeEvent (Canonical S).EventType) = .none := by
  change FixedSignatureEncoding.label σ
    (HistoryRelabel.inverse FixedSignatureEncoding.canonicalLabel (FixedSignatureEncoding.canonicalLabel .none)) = _
  rw [HistoryRelabel.inverse_apply _ FixedSignatureEncoding.canonicalLabel_injective]
  rfl

 theorem decode_null : decodeLabel σ (.none : MaybeEvent S.EventType) = .none := by
  change FixedSignatureEncoding.canonicalLabel
    (HistoryRelabel.inverse (FixedSignatureEncoding.label σ) (FixedSignatureEncoding.label σ .none)) = _
  rw [HistoryRelabel.inverse_apply _ (FixedSignatureEncoding.label_injective σ)]
  rfl

noncomputable def encodeHistory : History P (Canonical S).EventType → History P S.EventType :=
  HistoryRelabel.map (encodeLabel σ)

noncomputable def decodeHistory : History P S.EventType → History P (Canonical S).EventType :=
  HistoryRelabel.map (decodeLabel σ)

/-- The source model keeps evaluating the original fixed correlation at encoded times. -/
noncomputable def context (T : Topology S P) (κ : Correlation S P) : Causal.Context S.Value P :=
  ⟨T,fun p h => κ p (HistoryRelabel.history (encodeLabel σ) h)⟩

noncomputable def sourceModel (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (M : Model S P) : Model (Canonical S) P :=
  (context σ T κ).run B (fun _ => False) (decodeHistory σ M.history)

 theorem run_corr (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (Live : Set P) (H : History P (Canonical S).EventType) :
    corrOf (symbols B).toBase ((context σ T κ).run B Live H) = (context σ T κ).κ :=
  EnvironmentOperations.model_correlation _ _ _ _ _

 theorem source_corr (T : Topology S P) (κ : Correlation S P) (B : Nat) (M : Model S P) :
    corrOf (symbols B).toBase (sourceModel σ T κ B M) = (context σ T κ).κ :=
  run_corr σ T κ B _ _

/-- Source optional labels belong to the exact well-formed helper alphabet. -/
def SourceRange (H : History P (Canonical S).EventType) : Prop :=
  ∀ t ∈ H.val, ∃ a : MaybeEvent (FixedSignatureEncoding.Atom S.Value),
    FixedSignatureEncoding.canonicalLabel a = t.event

omit [Nonempty P] in
 theorem decoded_range (H : History P S.EventType) : SourceRange (S := S) (decodeHistory σ H) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (decodeLabel σ) H.val t).mp ht
  exact ⟨HistoryRelabel.inverse (FixedSignatureEncoding.label σ) s.event,rfl⟩

 theorem source_label_roundtrip {e : MaybeEvent (Canonical S).EventType}
    (he : ∃ a : MaybeEvent (FixedSignatureEncoding.Atom S.Value), FixedSignatureEncoding.canonicalLabel a = e) :
    decodeLabel σ (encodeLabel σ e) = e := by
  obtain ⟨a,rfl⟩ := he
  cases a with
  | none => rw [show FixedSignatureEncoding.canonicalLabel .none = .none from rfl,encode_null,decode_null]
  | some a => rw [show FixedSignatureEncoding.canonicalLabel (.some a) =
        .some (FixedSignatureEncoding.canonical a) from rfl,
      encode_atom,decode_atom]

omit [Nonempty P] in
 theorem source_roundtrip (H : History P (Canonical S).EventType) (hH : SourceRange (S := S) H) :
    (decodeHistory σ (encodeHistory σ H)).val = H.val := by
  change HistoryRelabel.history (decodeLabel σ) (HistoryRelabel.history (encodeLabel σ) H.val) = H.val
  rw [HistoryRelabel.history_comp]
  exact HistoryRelabel.eq_self_on _ H.val H.hered (fun t ht => source_label_roundtrip σ (hH t ht))

omit [Nonempty P] in
 theorem target_roundtrip (H : History P S.EventType) (hH : FixedSignatureEncoding.WellFormed σ H) :
    (encodeHistory σ (decodeHistory σ H)).val = H.val := by
  change HistoryRelabel.history (encodeLabel σ) (HistoryRelabel.history (decodeLabel σ) H.val) = H.val
  rw [HistoryRelabel.history_comp]
  apply HistoryRelabel.eq_self_on _ H.val H.hered
  intro t ht
  cases he : t.event with
  | none => rw [Function.comp_apply,decode_null,encode_null]
  | some E =>
    obtain ⟨a,ha⟩ := hH t ht E he
    rw [←ha,Function.comp_apply,decode_atom,encode_atom]

 theorem source_range_of_executions (C : Causal.Context S.Value P) (B : Nat)
    {M : Model (Canonical S) P} (hb : C.Executions B M) : SourceRange (S := S) M.history := by
  intro t ht
  cases he : t.event with
  | none => exact ⟨.none,rfl⟩
  | some E =>
    rcases (hb t ht E he).1 with ⟨v,rfl⟩ | ⟨v,rfl⟩ | ⟨n,hn,a,v,rfl⟩
    · exact ⟨.some (.propose v),rfl⟩
    · exact ⟨.some (.echo v),rfl⟩
    · by_cases hnB : n = B
      · exact ⟨.some (.deliver a v),
          by simp [Causal.auxiliary,hnB,FixedSignatureEncoding.canonicalLabel,FixedSignatureEncoding.canonical]⟩
      · exact ⟨.some (.vote n a v),
          by simp [Causal.auxiliary,hnB,FixedSignatureEncoding.canonicalLabel,FixedSignatureEncoding.canonical]⟩

omit [Nonempty P] in
 theorem encoding_wellFormed (H : History P (Canonical S).EventType) (hH : SourceRange (S := S) H) :
    FixedSignatureEncoding.WellFormed σ (encodeHistory σ H) := by
  intro t ht E hE
  obtain ⟨s,hs,rfl⟩ := (HistoryRelabel.mem_iff (encodeLabel σ) H.val t).mp ht
  obtain ⟨a,ha⟩ := hH s hs
  change encodeLabel σ s.event = .some E at hE
  rw [←ha] at hE
  cases a with
  | none => rw [show FixedSignatureEncoding.canonicalLabel .none = .none from rfl,encode_null] at hE; cases hE
  | some a =>
    rw [show FixedSignatureEncoding.canonicalLabel (.some a) = .some (FixedSignatureEncoding.canonical a) from rfl,
      encode_atom] at hE
    exact ⟨a,MaybeEvent.some.inj hE⟩

 theorem causallyMonotone (T : Topology S P) (κ : Correlation S P)
    (hCM : CausallyMonotone σ κ) (B : Nat) :
    CausallyMonotone (symbols B).toBase (context σ T κ).κ := by
  intro M hκ w hw a b hc u hu
  let N := EnvironmentOperations.model σ T κ (fun _ => False) (encodeHistory σ M.history)
  let fw := HistoryRelabel.world (encodeLabel σ) w
  let fu := HistoryRelabel.world (encodeLabel σ) u
  have hκN : corrOf σ N = κ := EnvironmentOperations.model_correlation _ _ _ _ _
  have hcorr : Correlated N σ.correlationSymb fw a b := by
    change corrOf (symbols B).toBase M w.place w.time a b at hc
    rw [hκ] at hc
    change corrOf σ N fw.place fw.time a b
    rw [hκN]
    exact hc
  have hobs := hCM N hκN (w := fw) (HistoryRelabel.possible_forward (encodeLabel σ) hw) hcorr
    (HistoryRelabel.mem_map (encodeLabel σ) hu)
  change corrOf σ N fu.place fu.time a b at hobs
  rw [hκN] at hobs
  change corrOf (symbols B).toBase M u.place u.time a b
  rw [hκ]
  exact hobs

omit [Nonempty P] in
 theorem source_roundtrip_time (H : History P (Canonical S).EventType) (hH : SourceRange (S := S) H)
    (h : PreHistory P (Canonical S).EventType) (hh : h ⪯ H.val) :
    HistoryRelabel.history (decodeLabel σ) (HistoryRelabel.history (encodeLabel σ) h) = h := by
  have hsub : h ⊆ H.val := PreHistory.subset_of_happensBeforeEq
    (fun _ h => History.subset_of_happensBefore h) hh
  have hhered : isHereditarilyTransitive h := by
    rcases (PreHistory.happensBeforeEq_iff _ _).mp hh with h | h
    · exact H.hered.desc h
    · rw [h]; exact H.hered
  exact source_roundtrip σ ⟨h,hhered⟩ (fun t ht => hH t (hsub t ht))

 theorem envOK_encode (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (Live : Set P) (H : History P (Canonical S).EventType)
    (he : EnvOK (symbols B).toBase ((context σ T κ).run B (fun _ => False) H)) :
    EnvOK σ (EnvironmentOperations.model σ T κ Live (encodeHistory σ H)) := by
  let M := (context σ T κ).run B (fun _ => False) H
  let N := EnvironmentOperations.model σ T κ Live (encodeHistory σ H)
  have hκM : corrOf (symbols B).toBase M = (context σ T κ).κ := run_corr σ T κ B _ _
  have hκN : corrOf σ N = κ := EnvironmentOperations.model_correlation _ _ _ _ _
  intro w hw a b hc
  obtain ⟨h,hh,heq⟩ := HistoryRelabel.possible_image (encodeLabel σ) H.val hw
  let u : World P (Canonical S).EventType := (w.place,†,h)
  have hcorr : Correlated M (symbols B).correlationSymb u a b := by
    change corrOf σ N w.place w.time a b at hc
    rw [hκN] at hc
    change corrOf (symbols B).toBase M u.place u.time a b
    rw [hκM]
    change κ w.place (HistoryRelabel.history (encodeLabel σ) h) a b
    rwa [heq] at hc
  apply (sat_diamond_pair_iff N w a b Formula.seq).mpr
  intro Q hQ R hR
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff M u a b Formula.seq).mp (he (w := u) hh hcorr) Q hQ R hR
  refine ⟨p,hp,?_⟩
  rw [heq]
  exact HistoryRelabel.sequential_forward (encodeLabel σ) hs

 theorem envOK_decode (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (M : Model S P) (hWF : FixedSignatureEncoding.WellFormed σ M.history)
    (hT : M.learner = T) (hκ : corrOf σ M = κ) (he : EnvOK σ M) :
    EnvOK (symbols B).toBase (sourceModel σ T κ B M) := by
  let H := decodeHistory σ M.history
  let N := sourceModel σ T κ B M
  have hκN : corrOf (symbols B).toBase N = (context σ T κ).κ := source_corr σ T κ B M
  have hround := target_roundtrip σ M.history hWF
  intro w hw a b hc
  let u := HistoryRelabel.world (encodeLabel σ) w
  have hu : u.time ⪯ M.history.val := by
    rw [←hround]
    exact HistoryRelabel.possible_forward (encodeLabel σ) hw
  have hcorr : Correlated M σ.correlationSymb u a b := by
    change corrOf (symbols B).toBase N w.place w.time a b at hc
    rw [hκN] at hc
    change corrOf σ M u.place u.time a b
    rw [hκ]
    exact hc
  apply (sat_diamond_pair_iff N w a b Formula.seq).mpr
  intro Q hQ R hR
  have hQM : Q ∈ (M.learner a).quorums := by rw [hT]; exact hQ
  have hRM : R ∈ (M.learner b).quorums := by rw [hT]; exact hR
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff M u a b Formula.seq).mp (he hu hcorr) Q hQM R hRM
  have hseq := HistoryRelabel.sequential_forward (decodeLabel σ) hs
  change isSequential (Event := (Canonical S).EventType) p
    (HistoryRelabel.history (decodeLabel σ) (HistoryRelabel.history (encodeLabel σ) w.time)) at hseq
  rw [source_roundtrip_time σ H (decoded_range σ M.history) w.time hw] at hseq
  exact ⟨p,hp,hseq⟩

 theorem coherent_decode (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (M : Model S P) (hWF : FixedSignatureEncoding.WellFormed σ M.history)
    (hκ : corrOf σ M = κ) (hc : Coherent σ M) :
    Coherent (symbols B).toBase (sourceModel σ T κ B M) := by
  let N := sourceModel σ T κ B M
  have hκN : corrOf (symbols B).toBase N = (context σ T κ).κ := source_corr σ T κ B M
  have hround := target_roundtrip σ M.history hWF
  have possible (w : World P (Canonical S).EventType) (hw : w.time ⪯ N.history.val) :
      (HistoryRelabel.world (encodeLabel σ) w).time ⪯ M.history.val := by
    rw [←hround]
    exact HistoryRelabel.possible_forward (encodeLabel σ) hw
  have corr (w : World P (Canonical S).EventType) (a b : S.Value) :
      Correlated N (symbols B).correlationSymb w a b ↔
      Correlated M σ.correlationSymb (HistoryRelabel.world (encodeLabel σ) w) a b := by
    change corrOf (symbols B).toBase N w.place w.time a b ↔
      corrOf σ M w.place (HistoryRelabel.history (encodeLabel σ) w.time) a b
    rw [hκN,hκ]
    rfl
  constructor
  · intro w hw a b hab
    exact (corr w b a).mpr (hc.symm (possible w hw) ((corr w a b).mp hab))
  · intro w hw a b c hab hbc
    exact (corr w a c).mpr (hc.trans (possible w hw) ((corr w a b).mp hab) ((corr w b c).mp hbc))
  · intro w hw a b hab u hu hp
    exact (corr u a b).mpr (hc.past (possible w hw) ((corr w a b).mp hab)
      (HistoryRelabel.accessible_forward (encodeLabel σ) hu) hp)
  · intro w hw a b hab u hu
    exact (corr u a b).mpr (hc.mono (possible w hw) ((corr w a b).mp hab)
      (HistoryRelabel.accessible_forward (encodeLabel σ) hu))

 theorem depthLE_decode (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (M : Model S P) (hWF : FixedSignatureEncoding.WellFormed σ M.history)
    (hκ : corrOf σ M = κ) (hd : DepthLE σ M B) :
    DepthLE (symbols B).toBase (sourceModel σ T κ B M) B := by
  let N := sourceModel σ T κ B M
  have hκN : corrOf (symbols B).toBase N = (context σ T κ).κ := source_corr σ T κ B M
  have hround := target_roundtrip σ M.history hWF
  intro a
  apply Nat.le_trans (m := maxDepth M (Correlated M σ.correlationSymb) a) ?_ (hd a)
  obtain ⟨ws,hp,hc,hr⟩ := maxDepth_attained N (Correlated N (symbols B).correlationSymb) a
  apply le_maxDepth
  refine ⟨fun i => HistoryRelabel.world (encodeLabel σ) (ws i),?_,?_,?_⟩
  · intro i
    rw [←hround]
    exact HistoryRelabel.possible_forward (encodeLabel σ) (hp i)
  · intro i j hij
    exact HistoryRelabel.accessible_forward (encodeLabel σ) (hc i j hij)
  · intro i j hij heq
    apply hr i j hij
    funext b
    have h := congrFun heq b
    change corrOf σ M (ws i).place (HistoryRelabel.history (encodeLabel σ) (ws i).time) a b =
      corrOf σ M (ws j).place (HistoryRelabel.history (encodeLabel σ) (ws j).time) a b at h
    change corrOf (symbols B).toBase N (ws i).place (ws i).time a b =
      corrOf (symbols B).toBase N (ws j).place (ws j).time a b
    rw [hκN,hκ] at *
    exact h

 theorem standard_decode (T : Topology S P) (κ : Correlation S P) (B : Nat)
    (M : Model S P) (hWF : FixedSignatureEncoding.WellFormed σ M.history)
    (hT : M.learner = T) (hκ : corrOf σ M = κ)
    (he : EnvOK σ M) (hc : Coherent σ M) (hd : DepthLE σ M B) :
    (context σ T κ).Standard B (decodeHistory σ M.history).val := by
  refine ⟨(decodeHistory σ M.history).hered,?_⟩
  have he' : EnvOK (symbols B).toBase (sourceModel σ T κ B M) := envOK_decode σ T κ B M hWF hT hκ he
  have hc' := coherent_decode σ T κ B M hWF hκ hc
  have hd' := depthLE_decode σ T κ B M hWF hκ hd
  exact env_of_budget (Causal.auxiliary B) (B := B) (fun _ => Nat.le_refl _) _ he'
    ⟨hc'.symm,hc'.trans,hc'.past,hc'.mono⟩ hd'

end ModalDistribution.LowerBound.EncodedCausal
