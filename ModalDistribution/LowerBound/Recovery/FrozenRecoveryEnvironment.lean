import ModalDistribution.LowerBound.Recovery.FrozenRecoveryCompletion
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryWitness
import ModalDistribution.LowerBound.SyntaxTransport.HistoryRelabel
import ModalDistribution.LowerBound.FiniteHistories.EnvironmentOperations
import ModalDistribution.LowerBound.HBB4Analysis.CrossedFuseStable

/-!
# Transferring the last-tuple environment to frozen-row recovery

An injective encoding keeps each event symbol and rank and triples each
argument. Every encoded argument count is divisible by three. HBB's backward
rules ignore all such labels. The encoding preserves strict causal membership, possible times, and
the set of sequential participants at every time. Correlations depending on
that set therefore have the same rows at corresponding worlds. This lets the
original last-tuple stability premise apply to arbitrary new event labels.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols EventSymbol)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

namespace EnvironmentTransfer

private def triple : List V → List V
  | [] => []
  | v :: vs => v :: v :: v :: triple vs

private theorem triple_length (xs : List V) : (triple xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons v rest ih => simp [triple,ih]; omega

private theorem triple_injective {xs ys : List V} (h : triple xs = triple ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [triple]
  | cons x xs ih =>
    cases ys with
    | nil => simp [triple] at h
    | cons y ys =>
      have h₁ := List.cons.inj h
      rw [h₁.1, ih (List.cons.inj (List.cons.inj h₁.2).2).2]

def encode : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType
  | .none => .none
  | .some e => .some ⟨e.sym, triple e.args⟩

theorem encode_injective : Function.Injective (encode (V := V)) := by
  intro a b eq
  cases a with
  | none => cases b <;> cases eq; rfl
  | some a =>
    cases b with
    | none => cases eq
    | some b =>
      have h := MaybeEvent.some.inj eq
      have sym := congrArg Signature.Event.sym h
      have args := triple_injective (congrArg Signature.Event.args h)
      cases a; cases b
      simp_all

/-- Correlation at the same observer depends only on the set of participants
sequential at the given time. The observer itself may affect the result. -/
def ExposureBased (κ : Correlation (signature V) P) : Prop :=
  ∀ p (h k : PreHistory P (signature V).EventType),
    (∀ q, isSequential q h ↔ isSequential q k) → κ p h = κ p k

/-- This weaker invariance under the single fixed relabeling also suffices. -/
def Invariant (κ : Correlation (signature V) P) : Prop :=
  ∀ p (h : PreHistory P (signature V).EventType), κ p (HistoryRelabel.history encode h) = κ p h

omit [Nonempty P] in
theorem invariant_of_exposure {κ : Correlation (signature V) P} (h : ExposureBased κ) :
    Invariant κ :=
  fun p k => h p _ _ (HistoryRelabel.sequential_iff encode encode_injective k)

omit [Nonempty P] in
theorem tick_of_exposure {κ : Correlation (signature V) P} (h : ExposureBased κ) :
    Local.Hiding.TickInvariant κ :=
  fun p _ _ => h p _ _ (fun _ => ObservationClosure.sequential_layer_iff)

theorem inertBudget {H : History P (signature V).EventType} (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (Live : Set P) :
    BackwardRules (Local.Hiding.model T κ Live (HistoryRelabel.map encode H)) { symbols 0 with depthBound := B } := by
  apply Stable.Construction.backward_of_local
  intro w hw
  obtain ⟨u,_,rfl⟩ := (HistoryRelabel.mem_iff encode H.val w).mp hw
  have noOne (s : EventSymbol) (v : V) : encode u.event ≠ .some ⟨s,[v]⟩ := by
    cases he : u.event with
    | none => intro h; cases h
    | some atom =>
      intro h
      have hz := congrArg List.length (congrArg Signature.Event.args (MaybeEvent.some.inj h))
      change (triple atom.args).length = 1 at hz
      rw [triple_length] at hz
      omega
  have noTwo (s : EventSymbol) (a v : V) : encode u.event ≠ .some ⟨s,[a,v]⟩ := by
    cases he : u.event with
    | none => intro h; cases h
    | some atom =>
      intro h
      have hz := congrArg List.length (congrArg Signature.Event.args (MaybeEvent.some.inj h))
      change (triple atom.args).length = 2 at hz
      rw [triple_length] at hz
      omega
  exact ⟨fun v he => (noOne _ v he).elim,fun a v he => (noTwo _ a v he).elim,
    fun a v _ he => (noTwo _ a v he).elim,fun a v he => (noTwo _ a v he).elim,
    fun a v he => (noTwo _ a v he).elim,fun v _ he => (noOne _ v he).elim,
    fun a _ v _ _ he => (noTwo _ a v he).elim⟩

theorem pullBudget {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    (relabel : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType)
    (inj : Function.Injective relabel)
    (inv : ∀ p h, κ p (HistoryRelabel.history relabel h) = κ p h) (B : V → Nat) (Live : Set P)
    (H : History P (signature V).EventType)
    (he : Env { symbols 0 with depthBound := B } (Local.Hiding.model T κ Live (HistoryRelabel.map relabel H))) :
    Env { symbols 0 with depthBound := B } (PaddedEcho.run T κ Live H) := by
  let N := Local.Hiding.model T κ Live (HistoryRelabel.map relabel H)
  let M := PaddedEcho.run T κ Live H
  let f := HistoryRelabel.world relabel (P := P)
  have same (w : World P (signature V).EventType) (a b : V) :
      Correlated N (symbols 0).correlationSymb (f w) a b ↔
        Correlated M (symbols 0).correlationSymb w a b := by
    change corrOf (symbols 0).toBase N _ _ _ _ ↔ corrOf (symbols 0).toBase M _ _ _ _
    rw [show corrOf (symbols 0).toBase N = κ from Local.Hiding.model_correlation T κ 0 _ _,
      show corrOf (symbols 0).toBase M = κ from PaddedEcho.run_corr ..]
    change κ w.place (HistoryRelabel.history relabel w.time) a b ↔ κ w.place w.time a b
    rw [inv]
  have pos {w : World P (signature V).EventType} (hw : w.time ⪯ M.history.val) :
      (f w).time ⪯ N.history.val := HistoryRelabel.possible_forward relabel hw
  have budget (a : V) : ThyHBB4.maxDepth M (Correlated M (symbols 0).correlationSymb) a ≤ B a := by
    obtain ⟨ws,ps,ac,rows⟩ := ThyHBB4.maxDepth_attained M (Correlated M (symbols 0).correlationSymb) a
    apply Nat.le_trans (ThyHBB4.le_maxDepth (M := N) (R := Correlated N (symbols 0).correlationSymb)
      (a := a) ?_) (he.1.depthBound_dominates a)
    refine ⟨fun i => f (ws i),fun i => pos (ps i),fun i j ij =>
      HistoryRelabel.accessible_forward relabel (ac i j ij),?_⟩
    intro i j ij eq
    apply rows i j ij
    funext b
    exact propext (((same _ a b).symm.trans (Iff.of_eq (congrFun eq b))).trans (same _ a b))
  refine ⟨⟨budget,?_,?_,?_,?_⟩,?_⟩
  · intro w hw a b hc
    have henc := he.1.correlationSeq (pos hw) ((same w a b).mpr hc)
    apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
    intro Q hQ R hR
    obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff N (f w) a b Formula.seq).mp henc Q hQ R hR
    exact ⟨p,hp,(HistoryRelabel.sequential_iff relabel inj w.time p).mp hs⟩
  · intro w hw a b hc
    exact (same _ _ _).mp (he.1.correlationSymm (pos hw) ((same _ _ _).mpr hc))
  · intro w hw a b c hab hbc
    exact (same _ _ _).mp (he.1.correlationTrans (pos hw) ((same _ _ _).mpr hab) ((same _ _ _).mpr hbc))
  · intro w hw a b hc u hu hp
    exact (same _ _ _).mp (he.1.correlationPast (pos hw) ((same _ _ _).mpr hc)
      (HistoryRelabel.accessible_forward relabel hu) hp)
  · intro w hw a b hc u hu
    exact (same _ _ _).mp (he.2 (pos hw) ((same _ _ _).mpr hc) (HistoryRelabel.accessible_forward relabel hu))

theorem pull {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    (relabel : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType)
    (inj : Function.Injective relabel)
    (inv : ∀ p h, κ p (HistoryRelabel.history relabel h) = κ p h) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType)
    (he : Env (symbols B) (Local.Hiding.model T κ Live (HistoryRelabel.map relabel H))) :
    Env (symbols B) (PaddedEcho.run T κ Live H) :=
  pullBudget relabel inj inv (fun _ => B) Live H he

/-- Every topology and relabeling-invariant correlation covered by the original
last-tuple environment stability has action-independent stability at the same budget. -/
theorem of_local {T : Topology (signature V) P} {κ : Correlation (signature V) P} {r : Nat}
    (inv : Invariant κ) (stable : Local.Hiding.EnvStable T κ (r+1)) :
    EnvStable T κ r := by
  intro M hm Live H keep
  apply pull encode encode_injective inv (r+1) Live H
  exact stable M hm.1 hm.2.1 hm.2.2 Live (HistoryRelabel.map encode H) (inertBudget T κ (fun _ => r+1) Live)
    (fun p hp => HistoryRelabel.sequential_forward encode (keep p hp))

theorem of_exposure {T : Topology (signature V) P} {κ : Correlation (signature V) P} {r : Nat}
    (h : ExposureBased κ) (stable : Local.Hiding.EnvStable T κ (r+1)) : EnvStable T κ r :=
  of_local (invariant_of_exposure h) stable

/-- One standard model and action-independent stability admit every fully
sequential history on the same topology/correlation, for any live designation. -/
theorem honest_environment {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {r : Nat} (stable : EnvStable T κ r) {seed : Model (signature V) P}
    (good : Environment T κ r seed) (M : Model (signature V) P) (ht : M.learner = T)
    (hk : corrOf (symbols r).toBase M = κ) (seq : ∀ p, isSequential p M.history.val) :
    Environment T κ r M := by
  refine ⟨?_,ht,hk⟩
  have orig := stable seed good ∅ M.history (fun p _ => seq p)
  exact EnvironmentOperations.env_transfer (M := PaddedEcho.run T κ ∅ M.history) (N := M) ht
    (hk.trans (PaddedEcho.run_corr T κ ∅ M.history).symm) rfl orig

end EnvironmentTransfer

/-- The measured existential good case for a fixed learner, value, quorum, and
deliverer. Proposal uniqueness here is uniqueness of an actual tuple. -/
def GoodCase {r : Nat} (Proto : Protocol (signature V) P (symbols r).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (Q : Set P) (q : P) (a v : V) : Prop :=
  ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ M.learner = T ∧
    corrOf (symbols r).toBase M = κ ∧ (∀ b h, IsLive (symbols r).toBase M b h ↔ b ∈ Q) ∧
    PaddedEcho.HappyCase M a v ∧
    (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols r).deliverSlow a v) ∧ d.place = q ∧
      UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols r).toBase d ∧
      worldDepth d = (r+1)+3

/-- The constructed protocol itself attains one rank earlier on every
nonsingleton quorum in every nonempty stable environment. -/
theorem goodCase (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (stable : EnvStable T κ r) (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (seed : ∃ M, Environment T κ r M)
    (a v : V) (Q : Set P) (hQ : Q ∈ (T a).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    GoodCase (r := r) (protocol (finiteCode values allV) T κ r stable tick
      participants allP values allV) T κ Q q a v := by
  classical
  let ps := participants.filter (fun k => decide (k ∈ Q))
  have hps (k : P) : k ∈ ps ↔ k ∈ Q := by simp [ps,allP]
  obtain ⟨M₀,hM₀⟩ := seed
  exact Witness.fair_exact ps p q a v r (finiteCode values allV) _ (fun _ h => h)
    (EnvironmentTransfer.honest_environment stable hM₀) hps hQ hp hq hne

namespace Crossed

open CrossedFuseStable (T κ Learner)
open CrossedFuseStable.Learner
open CrossedFuseHiding.Participant

abbrev participants : List CrossedFuseStable.P := [x,y,t,s,f1,f2]
abbrev values : List Learner := [c,a1,a2,cc1,cc2,fusePair,singleS]
theorem allP (p : CrossedFuseStable.P) : p ∈ participants := by cases p <;> decide
theorem allV (v : Learner) : v ∈ values := by cases v <;> decide

theorem exposure : EnvironmentTransfer.ExposureBased κ := by
  intro p h k same
  have ha (l : Learner) : CrossedFuseStable.active h l ↔ CrossedFuseStable.active k l := by
    cases l <;> first | exact Iff.rfl | exact same _
  funext a b
  exact propext (or_congr Iff.rfl (and_congr (ha a) (ha b)))

theorem stable : EnvStable T κ 0 :=
  EnvironmentTransfer.of_exposure exposure CrossedFuseStable.envStable

noncomputable def fastProtocol : Protocol (signature Learner) CrossedFuseStable.P
    (symbols 0).toBase :=
  protocol (finiteCode values allV) T κ 0 stable CrossedFuseStable.tickInvariant
    participants allP values allV

theorem hidingCompletion : fastProtocol.HidingCompletion :=
  Concrete.hidingCompletion (finiteCode values allV) T κ 0 stable CrossedFuseStable.tickInvariant
    participants allP values allV

theorem nonempty : ∃ M, Environment T κ 0 M := by
  let M := PaddedEcho.run T κ ∅ emptyHist
  have hk := PaddedEcho.run_corr T κ (∅ : Set CrossedFuseStable.P) emptyHist
  have seq (p : CrossedFuseStable.P) : isSequential p M.history.val := Ctx.isSequential_empty _
  have allowed : CrossedFuseStable.Allowed M.history.val :=
    ⟨seq _,seq _,seq _,seq _,Or.inl (seq _)⟩
  exact ⟨M,env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) M
    (CrossedFuseStable.env_of_allowed rfl hk allowed) (CrossedFuseStable.coherent hk)
    (CrossedFuseStable.depth_one hk allowed),rfl,hk⟩

/-- Four, for each value, on the same seven learners for which the original
last-tuple protocol has an honest depth-five witness. -/
theorem exact (v : Learner) :
    GoodCase (r := 0) fastProtocol T κ CrossedFuseStable.Q y c v :=
  goodCase T κ 0 stable CrossedFuseStable.tickInvariant participants allP values allV
    nonempty c v CrossedFuseStable.Q (fun _ h => h) x y
    (by change x ∈ CrossedFuseStable.base c; decide)
    (by change y ∈ CrossedFuseStable.base c; decide) (by decide)

end Crossed

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.of_exposure'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnvironmentTransfer.of_exposure

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.goodCase'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goodCase

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Crossed.exact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Crossed.exact

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete
