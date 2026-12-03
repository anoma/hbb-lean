import ModalDistribution.LowerBound.FrozenRecoveryEnvironment
import ModalDistribution.LowerBound.FastRecovery

/-! # Frozen recovery with delivery-insensitive correlation

Only the external slow-delivery labels in a frozen-recovery execution need
adjustment to satisfy the old backward rules. The injection below preserves
every other optional label, all authors and causal relations. Correlation may
inspect proposals, echoes, votes, recovery tags, list order and causal depth.
-/

namespace ModalDistribution.LowerBound.HBB4.FastRecovery.Concrete.DeliveryInvariant

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols EventSymbol)
open HBB4.FrozenRecovery.Concrete
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

private def pad : List V → List V
  | a :: b :: xs => a :: b :: b :: xs
  | xs => xs

private def unpad : List V → List V
  | a :: b :: _ :: xs => a :: b :: xs
  | xs => xs

private theorem unpad_pad (xs : List V) : unpad (pad xs) = xs := by
  cases xs with
  | nil => rfl
  | cons a ys => cases ys <;> rfl

private theorem pad_ne_pair (xs : List V) (a b : V) : pad xs ≠ [a,b] := by
  cases xs with
  | nil => intro h; cases h
  | cons x ys => cases ys <;> intro h <;> cases h

/-- The only modified symbol is slow delivery. Every frozen-recovery action
with that symbol has arity two, and becomes an arity-three inert old label. -/
def recode : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType
  | .some ⟨.deliverSlow,xs⟩ => .some ⟨.deliverSlow,pad xs⟩
  | e => e

private def undo : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType
  | .some ⟨.deliverSlow,xs⟩ => .some ⟨.deliverSlow,unpad xs⟩
  | e => e

theorem recode_injective : Function.Injective (recode (V := V)) := by
  have left (e : MaybeEvent (signature V).EventType) : undo (recode e) = e := by
    cases e with
    | none => rfl
    | some e => rcases e with ⟨s,args⟩; cases s <;> simp [undo,recode,unpad_pad]
  intro e f eq
  exact (left e).symm.trans ((congrArg undo eq).trans (left f))

/-- The precise row equality used in the transport proof. -/
def Invariant (κ : Correlation (signature V) P) : Prop :=
  ∀ p h, κ p (HistoryRelabel.history recode h) = κ p h

/-- Erase slow-delivery arguments recursively while preserving the symbol,
authors, causal predecessor lists and all other labels. -/
def mask : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType
  | .some ⟨.deliverSlow,_⟩ => .some ⟨.deliverSlow,[]⟩
  | e => e

/-- Any observer-specific function of the masked history is allowed. -/
def FactorsThroughMask (κ : Correlation (signature V) P) : Prop :=
  ∀ p h k, HistoryRelabel.history mask h = HistoryRelabel.history mask k → κ p h = κ p k

omit [Nonempty P] in
theorem invariant_of_mask {κ : Correlation (signature V) P} (h : FactorsThroughMask κ) :
    Invariant κ := by
  intro p t
  apply h
  rw [HistoryRelabel.history_comp]
  have eq : mask (V := V) ∘ recode = mask := by
    funext e
    cases e with
    | none => rfl
    | some e => rcases e with ⟨s,args⟩; cases s <;> rfl
  rw [eq]

omit [Nonempty P] in
theorem invariant_of_exposure {κ : Correlation (signature V) P}
    (h : EnvironmentTransfer.ExposureBased κ) : Invariant κ :=
  fun p t => h p _ _ (HistoryRelabel.sequential_iff recode recode_injective t)

private theorem fixed {E : (signature V).EventType} (hn : E.sym ≠ .deliverSlow) :
    recode (.some E) = .some E := by
  rcases E with ⟨s,args⟩
  cases s <;> simp_all [recode]

omit [Nonempty P] in
private theorem label_iff {E : (signature V).EventType} (hn : E.sym ≠ .deliverSlow)
    (w : World P (signature V).EventType) :
    (HistoryRelabel.world recode w).event = .some E ↔ w.event = .some E := by
  change recode w.event = .some E ↔ _
  exact ⟨fun h => recode_injective (h.trans (fixed hn).symm),
    fun h => (congrArg recode h).trans (fixed hn)⟩

omit [Nonempty P] in
private theorem observed {E : (signature V).EventType} (hn : E.sym ≠ .deliverSlow)
    {h : PreHistory P (signature V).EventType}
    (hE : ∃ t ∈ h, t.event = .some E) :
    ∃ t ∈ HistoryRelabel.history recode h, t.event = .some E := by
  obtain ⟨t,ht,he⟩ := hE
  exact ⟨_, HistoryRelabel.mem_map recode ht, (label_iff hn t).mpr he⟩

omit [Nonempty P] in
private theorem prior {E : (signature V).EventType} (hn : E.sym ≠ .deliverSlow)
    {h : PreHistory P (signature V).EventType} {p : P}
    (hE : ∃ t ∈ HistoryRelabel.history recode h, t.place = p ∧ t.event = .some E) :
    ∃ t ∈ h, t.place = p ∧ t.event = .some E := by
  obtain ⟨u,hu,hp,he⟩ := hE
  obtain ⟨t,ht,rfl⟩ := (HistoryRelabel.mem_iff recode h u).mp hu
  exact ⟨t,ht,hp,(label_iff hn t).mp he⟩

omit [Nonempty P] in
private theorem certificate {E : (signature V).EventType} (hn : E.sym ≠ .deliverSlow)
    {T : Topology (signature V) P} {a : V} {w : World P (signature V).EventType}
    (hc : HasCert T a w E) : HasCert T a (HistoryRelabel.world recode w) E := by
  obtain ⟨Q,hQ,h⟩ := hc
  refine ⟨Q,hQ,fun p hp => ?_⟩
  obtain ⟨t,ht,ha,he⟩ := h p hp
  exact ⟨_,HistoryRelabel.mem_map recode ht,ha,(label_iff hn t).mpr he⟩

private theorem no_slow (e : MaybeEvent (signature V).EventType) (a b : V) :
    recode e ≠ .some ⟨.deliverSlow,[a,b]⟩ := by
  cases e with
  | none => intro h; cases h
  | some e =>
    rcases e with ⟨s,xs⟩
    cases s <;> simp [recode,pad_ne_pair]

/-- Every frozen-recovery execution maps to an execution satisfying the old
rules at the original budget. This theorem requires no environment assumptions. -/
theorem backwardBudget {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat} {Live : Set P}
    {H : History P (signature V).EventType} (inv : Invariant κ)
    (B : V → Nat)
    (rules : BackwardRules (PaddedEcho.run T κ Live H) (safeSymbols r (PaddedEcho.run T κ Live H)))
    (fast : ∀ u ∈ H.val, ∀ a v : V, u.event = .some ⟨.deliverFast,[a,v]⟩ →
      ∀ q, isSequential q u.time → ∃ t ∈ u.time, t.place = q ∧ t.event = .some ⟨.echo,[v]⟩) :
    BackwardRules (Local.Hiding.model T κ Live (HistoryRelabel.map recode H)) { symbols 0 with depthBound := B } := by
  let M := PaddedEcho.run T κ Live H
  apply Stable.Construction.backward_of_local
  intro w hw
  obtain ⟨u,hu,rfl⟩ := (HistoryRelabel.mem_iff recode H.val w).mp hw
  have orig := Stable.Construction.local_of_backward rules hu
  change Stable.Construction.LocalRules _ T (corrOf (symbols 0).toBase _) _
  rw [Local.Hiding.model_correlation]
  have corr : corrOf (safeSymbols r M).toBase M = κ := PaddedEcho.run_corr T κ Live H
  rw [show corrOf _ (PaddedEcho.run T κ Live H) = κ from corr] at orig
  constructor
  · intro v hv
    exact observed (by intro eq; cases eq) (orig.echo v ((label_iff (by intro eq; cases eq) u).mp hv))
  · intro a v hv
    rcases orig.voteZero a v ((label_iff (by intro eq; cases eq) u).mp hv) with hc | ⟨b,m,hab,ho⟩
    · exact Or.inl (certificate (by intro eq; cases eq) hc)
    · exact Or.inr ⟨b,m,(inv _ _).symm ▸ hab,observed (by intro eq; cases eq) ho⟩
  · intro a v n hv
    exact certificate (by intro eq; cases eq) (orig.voteSucc a v n ((label_iff (by intro eq; cases eq) u).mp hv))
  · intro a v hv
    exact (no_slow u.event a v hv).elim
  · intro a v hv q hseq
    have hs : isSequential q u.time :=
      (HistoryRelabel.sequential_iff recode recode_injective u.time q).mp hseq
    obtain ⟨t,ht,htq,hE⟩ := fast u hu a v ((label_iff (by intro eq; cases eq) u).mp hv) q hs
    exact ⟨_,HistoryRelabel.mem_map recode ht,htq,(label_iff (by intro eq; cases eq) t).mpr hE⟩
  · intro v b hv ho
    exact orig.echoNE v b ((label_iff (by intro eq; cases eq) u).mp hv) (prior (by intro eq; cases eq) ho)
  · intro a b v z n hv ho hc hne
    have hab : κ u.place u.time a b := by
      change κ u.place (HistoryRelabel.history recode u.time) a b at hc
      rwa [inv] at hc
    obtain ⟨c,m,hm,hac,ht⟩ := orig.voteNE a b v z n ((label_iff (by intro eq; cases eq) u).mp hv)
      (prior (by intro eq; cases eq) ho) hab hne
    exact ⟨c,m,hm,(inv _ _).symm ▸ hac,observed (by intro eq; cases eq) ht⟩

theorem backward {code : Code V} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat} {Live : Set P}
    {H : History P (signature V).EventType} (inv : Invariant κ)
    (he : Executions code r (PaddedEcho.run T κ Live H)) :
    BackwardRules (Local.Hiding.model T κ Live (HistoryRelabel.map recode H)) (symbols (r+1)) :=
  backwardBudget inv (fun _ => r+1) (auxiliary_backward he) (by
    intro u hu a v hv q hq
    exact own_iff.mp ((permitted_of_matches (he u hu) (a := .fast a v) hv) q hq))

/-- Transport original rule-dependent stability using only a slow-delivery
recoding. No independent assumption about admissibility of new actions is needed. -/
theorem executionStable (code : Code V) {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat}
    (inv : Invariant κ) (stable : Local.Hiding.EnvStable T κ (r+1)) :
    ExecutionStable code T κ r := by
  intro M hm Live H he keep
  apply EnvironmentTransfer.pull recode recode_injective inv (r+1) Live H
  exact stable M hm.1 hm.2.1 hm.2.2 Live (HistoryRelabel.map recode H) (backward inv he)
    (fun p hp => HistoryRelabel.sequential_forward recode (keep p hp))

/-- An honest execution on the fixed topology and correlation is admissible
as soon as the standard environment admits one model. -/
theorem honest_environment {code : Code V} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat} (stable : ExecutionStable code T κ r)
    {seed : Model (signature V) P} (good : Environment T κ r seed)
    (M : Model (signature V) P) (ht : M.learner = T) (hk : corrOf (symbols r).toBase M = κ)
    (he : Executions code r M) (seq : ∀ p, isSequential p M.history.val) :
    Environment T κ r M := by
  refine ⟨?_,ht,hk⟩
  have runExec : Executions code r (PaddedEcho.run T κ ∅ M.history) := by
    intro w hw
    have hw' := he w hw
    rw [ht,hk] at hw'
    rw [show corrOf (symbols r).toBase (PaddedEcho.run T κ ∅ M.history) = κ from PaddedEcho.run_corr ..]
    exact hw'
  have orig := stable seed good ∅ M.history runExec (fun p _ => seq p)
  exact EnvironmentOperations.env_transfer (M := PaddedEcho.run T κ ∅ M.history) (N := M) ht
    (hk.trans (PaddedEcho.run_corr T κ ∅ M.history).symm) rfl orig

/-- One protocol for all values and nonsingleton quorums, with the exact old
standard environment, original communication fairness and hiding completion.
The budget is positive and the participant and value types have finite covers. -/
theorem goodCaseProtocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (inv : Invariant κ) (stable : Local.Hiding.EnvStable T κ (r+1))
    (tick : Local.Hiding.TickInvariant κ) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (seed : ∃ M, Environment T κ r M) :
    ∃ Proto : Protocol (signature V) P (symbols r).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ FastGuarantees Proto ∧
      (∀ M, Proto.env M ↔ Environment T κ r M) ∧
      (∀ M, Proto.fair M → (M ⊨ᵀ ThyLive (symbols r).liveSymb)) ∧
      ∀ a v Q, Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := r) Proto T κ Q q a v := by
  classical
  let code := finiteCode values allV
  have es := executionStable code inv stable
  let proto := protocolOfExecutionStable code T κ r es tick participants allP values allV
  refine ⟨proto,?_,hidingOfExecutionStable code T κ r es tick participants allP values allV,
    protocol_fastGuarantees code T κ r es tick participants allP values allV,
    fun _ => Iff.rfl,fun _ hf => hf.1,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro M hb he a b v u hc hv hu
      exact agreement hb he.1 hc hv hu
    · intro M hb he hf a v hQ hU hO p hp
      exact Progress.livenessOne hb he.1 hf hQ hU hO hp
    · intro M hb he hf a b v hc hQ hv p hp
      exact Progress.livenessTwo hb he.1 hf hc hQ hv hp
  · intro a v Q hQ p q hp hq hne
    let ps := participants.filter (fun k => decide (k ∈ Q))
    have hps (k : P) : k ∈ ps ↔ k ∈ Q := by simp [ps,allP]
    obtain ⟨M₀,hM₀⟩ := seed
    exact Witness.fair_exact_of_executions ps p q a v r code proto (fun _ h => h)
      (honest_environment es hM₀) hps hQ hp hq hne

/-- info: 'ModalDistribution.LowerBound.HBB4.FastRecovery.Concrete.DeliveryInvariant.goodCaseProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goodCaseProtocol

end ModalDistribution.LowerBound.HBB4.FastRecovery.Concrete.DeliveryInvariant
