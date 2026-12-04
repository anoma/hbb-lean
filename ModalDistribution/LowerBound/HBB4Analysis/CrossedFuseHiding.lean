import ModalDistribution.LowerBound.Clocks.HidingClockExclusion
import ModalDistribution.LowerBound.HBB4Analysis.LocalHiding

/-!
# Hiding on the five crossed-fuse learners

The budget counts changes along a chain, not the number of participants whose
forks are present in the final history.  Six free proposals give a standard
budget-one prefix in which both fuses are exposed only at final time.  If the
second fuse is hidden from the live quorum of the central learner, the quorum
knowledge axiom forces an actual observation exposing just the first fuse.
-/

namespace ModalDistribution.LowerBound.CrossedFuseHiding

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open HBB4.Stable.Construction (append mem_append)
open scoped Formula PreHistory

inductive Participant | x | y | t | s | f1 | f2
  deriving DecidableEq, Inhabited
inductive Learner | c | a1 | a2 | cc1 | cc2
  deriving DecidableEq, Inhabited

open Participant Learner

abbrev Sig := BudgetDepth.Rounds.signature Learner
abbrev σ := (BudgetDepth.Rounds.symbols (V := Learner) 1).toBase
abbrev W := World Participant Sig.EventType
abbrev H := History Participant Sig.EventType
abbrev Past := PreHistory Participant Sig.EventType

def base : Learner → List Participant
  | .c => [x,y]
  | .a1 => [f1,x,t]
  | .a2 => [f2,y,t]
  | .cc1 => [f1,y,s]
  | .cc2 => [f2,x,s]

def T : Topology Sig Participant := fun l =>
  HidingClockExclusion.principal (fun p => p ∈ base l)
    (by
      change ∃ p, p ∈ base l
      cases l <;> first | exact ⟨x, by decide⟩ | exact ⟨y, by decide⟩)

def active (h : Past) : Learner → Prop
  | .cc1 => isSequential f1 h
  | .cc2 => isSequential f2 h
  | _ => True

def κ : Correlation Sig Participant := fun _ h a b => a = b ∨ active h a ∧ active h b

theorem active_mono {h k : Past} (hsub : h ⊆ k) (a : Learner) :
    active k a → active h a := by
  cases a <;> first | exact fun _ => trivial | exact Params.isSequential_mono hsub

theorem coherent {M : Model Sig Participant} (hk : corrOf σ M = κ) : Coherent σ M := by
  have corr (w : W) (a b : Learner) : Correlated M σ.correlationSymb w a b ↔
      a = b ∨ active w.time a ∧ active w.time b := by
    change corrOf σ M _ _ _ _ ↔ _
    rw [hk]
    rfl
  have mono {w u : W} (hw : w.time ⪯ M.history.val) (hu : u ≪ w) {a b : Learner}
      (hab : Correlated M σ.correlationSymb w a b) : Correlated M σ.correlationSymb u a b := by
    rw [corr] at hab ⊢
    exact hab.imp_right (fun h => ⟨active_mono (Params.time_subset_of_accessible hw hu) _ h.1,
      active_mono (Params.time_subset_of_accessible hw hu) _ h.2⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w _ a b hab
    rw [corr] at hab ⊢
    exact hab.imp Eq.symm And.symm
  · intro w _ a b d hab hbd
    rw [corr] at hab hbd ⊢
    rcases hab with rfl | hab
    · exact hbd
    rcases hbd with rfl | hbd
    · exact Or.inr hab
    exact Or.inr ⟨hab.1, hbd.2⟩
  · intro w hw a b hab u hu _
    exact mono hw hu hab
  · intro w hw a b hab u hu
    exact mono hw hu hab

private def propEvent (v : Learner) : MaybeEvent Sig.EventType := .some ⟨σ.proposeSymb,[v]⟩
private def fork (p : Participant) (v : Learner) : W := (p, propEvent v, .mk [])
private def signal (p : Participant) (v : Learner) : W :=
  (p, propEvent a1, (singleHist f1 (propEvent v)).val)
private def branch (p : Participant) (v : Learner) : H :=
  append (singleHist f1 (propEvent v)) p (propEvent a1)
private def startHistory : H :=
  unionHist (unionHist (branch x a1) (branch y a2))
    (unionHist (singleHist f2 (propEvent a1)) (singleHist f2 (propEvent a2)))
private def M₀ := HidingClockExclusion.model σ T κ startHistory

private theorem mem_prefix {u : W} : u ∈ startHistory.val ↔
    (u = signal x a1 ∨ u = fork f1 a1) ∨ (u = signal y a2 ∨ u = fork f1 a2) ∨
    u = fork f2 a1 ∨ u = fork f2 a2 := by
  simp only [startHistory, branch, mem_unionHist, mem_append, mem_singleHist]
  exact or_assoc

private theorem before_signal {u : W} {p : Participant} {v : Learner} :
    u ≪ signal p v ↔ u = fork f1 v := mem_singleHist

private theorem before_fork {u : W} {p : Participant} {v : Learner} :
    ¬ u ≪ fork p v := List.not_mem_nil

private theorem forks_expose {h : Past} {p : Participant}
    (ha : fork p a1 ∈ h) (hb : fork p a2 ∈ h) : ¬ isSequential p h := by
  intro hs
  rcases hs _ _ ha hb rfl rfl with h | h | h
  · exact before_fork h
  · exact before_fork h
  · exact (by decide : a1 ≠ a2) (List.cons.inj (congrArg Signature.Event.args
      (MaybeEvent.some.inj (congrArg World.event h)))).1

private theorem singleton_sequential (p q : Participant) (v : Learner) :
    isSequential p (singleHist q (propEvent v)).val := by
  intro a b ha hb _ _
  exact Or.inr (Or.inr ((mem_singleHist.mp ha).trans (mem_singleHist.mp hb).symm))

private theorem old_past_seq {u : W} (hu : u ∈ startHistory.val) (p : Participant) :
    isSequential p u.time := by
  rcases mem_prefix.mp hu with (rfl | rfl) | (rfl | rfl) | rfl | rfl <;>
    first | exact singleton_sequential _ _ _ | exact Ctx.isSequential_empty _

private theorem permanent_seq {p : Participant} (h1 : p ≠ f1) (h2 : p ≠ f2) :
    isSequential p startHistory.val := by
  intro a b ha hb hap hbp
  rcases mem_prefix.mp ha with (rfl | rfl) | (rfl | rfl) | rfl | rfl <;>
    rcases mem_prefix.mp hb with (rfl | rfl) | (rfl | rfl) | rfl | rfl <;>
    simp_all [signal, fork] <;> subst p <;> contradiction

private theorem prefix_environment : EnvOK σ M₀ := by
  intro w hw a b hcorr
  have hk := HidingClockExclusion.model_correlation σ T κ startHistory
  change corrOf σ M₀ _ _ a b at hcorr
  rw [show corrOf σ M₀ = κ from hk] at hcorr
  change a = b ∨ active w.time a ∧ active w.time b at hcorr
  have hsub : w.time ⊆ startHistory.val :=
    PreHistory.subset_of_happensBeforeEq (fun _ h => History.subset_of_happensBefore h) hw
  have hseq {p : Participant} (h1 : p ≠ f1) (h2 : p ≠ f2) :
      isSequential p w.time := Params.isSequential_mono hsub (permanent_seq h1 h2)
  have inter : ∃ p, p ∈ base a ∧ p ∈ base b ∧ isSequential p w.time := by
    cases a <;> cases b <;> simp [active] at hcorr <;>
      first
      | exact ⟨x, by decide, by decide, hseq (by decide) (by decide)⟩
      | exact ⟨y, by decide, by decide, hseq (by decide) (by decide)⟩
      | exact ⟨t, by decide, by decide, hseq (by decide) (by decide)⟩
      | exact ⟨s, by decide, by decide, hseq (by decide) (by decide)⟩
      | exact ⟨f1, by decide, by decide, hcorr⟩
      | exact ⟨f2, by decide, by decide, hcorr⟩
  obtain ⟨p,ha,hb,hs⟩ := inter
  apply (sat_diamond_pair_iff M₀ w a b Formula.seq).mpr
  intro U hU V hV
  exact ⟨p, ⟨hU p ha,hV p hb⟩,hs⟩

private theorem old_top {u : W} (hu : u ∈ startHistory.val) (a b : Learner) :
    κ u.place u.time a b := by
  right
  constructor <;> first
    | cases a <;> first | exact trivial | exact old_past_seq hu _
    | cases b <;> first | exact trivial | exact old_past_seq hu _

private theorem prefix_budget : DepthLE σ M₀ 1 := by
  intro a
  have hk := HidingClockExclusion.model_correlation σ T κ startHistory
  obtain ⟨ws, possible, chain, rows⟩ := maxDepth_attained M₀ (Correlated M₀ σ.correlationSymb) a
  apply Classical.byContradiction
  intro hn
  let i : Fin (maxDepth M₀ (Correlated M₀ σ.correlationSymb) a + 1) := ⟨0, by omega⟩
  let j : Fin (maxDepth M₀ (Correlated M₀ σ.correlationSymb) a + 1) := ⟨1, by omega⟩
  let k : Fin (maxDepth M₀ (Correlated M₀ σ.correlationSymb) a + 1) := ⟨2, by omega⟩
  have hij : i < j := by exact Nat.zero_lt_succ _
  have hjk : j < k := by exact Nat.lt_succ_self _
  apply rows i j hij
  funext b
  apply propext
  change corrOf σ M₀ _ _ a b ↔ corrOf σ M₀ _ _ a b
  rw [show corrOf σ M₀ = κ from hk]
  -- An actual predecessor has a past in which neither fuse is exposed.
  exact iff_of_true (old_top (HBB4.past_mem (possible j) (chain i j hij)) a b)
    (old_top (HBB4.past_mem (possible k) (chain j k hjk)) a b)

private abbrev model := HidingClockExclusion.model σ T κ

private theorem start_execution (Proto : Protocol Sig Participant σ) : M₀ ∈ Proto.executions := by
  have empty : model emptyHist ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw
    exact (mem_emptyHist w hw).elim
  have single (p : Participant) (v : Learner) :
      model (singleHist p (propEvent v)) ∈ Proto.executions := by
    apply Proto.propose_free (model emptyHist) (model (singleHist p (propEvent v))) empty rfl rfl (fork p v) v rfl
    intro w
    change w ∈ (singleHist p (propEvent v)).val ↔ w ∈ (emptyHist : H).val ∨ w = fork p v
    rw [mem_singleHist]
    exact ⟨Or.inr, fun h => h.resolve_left (mem_emptyHist w)⟩
  have one (p : Participant) (v : Learner) : model (branch p v) ∈ Proto.executions := by
    apply Proto.propose_free _ (model (branch p v)) (single f1 v) rfl rfl (signal p v) a1 rfl
    intro w
    exact mem_append.trans or_comm
  have join (A B : H) (hA : model A ∈ Proto.executions) (hB : model B ∈ Proto.executions) :
      model (unionHist A B) ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases mem_unionHist.mp hw with ha | hb
    · exact ⟨model A,hA,rfl,rfl,ha⟩
    · exact ⟨model B,hB,rfl,rfl,hb⟩
  exact join _ _ (join _ _ (one x a1) (one y a2)) (join _ _ (single f2 a1) (single f2 a2))

/-- Every protocol admits a standard depth-at-most-one execution on the five
learners in which both fuses have equivocated. All participants are sequential
in the strict past of each actual world. -/
theorem simultaneous_exposure (Proto : Protocol Sig Participant σ) :
    ∃ M ∈ Proto.executions, M.learner = T ∧ corrOf σ M = κ ∧ EnvOK σ M ∧
      Coherent σ M ∧ DepthLE σ M 1 ∧
      (¬ isSequential f1 M.history.val) ∧ (¬ isSequential f2 M.history.val) ∧
      (∀ u ∈ M.history.val, ∀ p, isSequential p u.time) ∧
      ∀ u ∈ M.history.val, ∀ v, u.event = .some ⟨σ.proposeSymb,[v]⟩ → v = a1 ∨ v = a2 := by
  have hk := HidingClockExclusion.model_correlation σ T κ startHistory
  refine ⟨M₀, start_execution Proto, rfl, hk, prefix_environment, coherent hk, prefix_budget,
    forks_expose (mem_prefix.mpr (Or.inl (Or.inr rfl)))
      (mem_prefix.mpr (Or.inr (Or.inl (Or.inr rfl)))),
    forks_expose (mem_prefix.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_prefix.mpr (Or.inr (Or.inr (Or.inr rfl)))),
    fun _ hu => old_past_seq hu, ?_⟩
  intro u hu v he
  rcases mem_prefix.mp hu with (rfl | rfl) | (rfl | rfl) | rfl | rfl <;>
    simp [signal, fork, propEvent] at he <;> subst v <;> simp

private def livePair : Set Participant := fun p => p = x ∨ p = y
private def visible : Set W := fun u => u.place ≠ f2

private theorem old_no_hidden_past {w u : W} (hw : w ∈ startHistory.val) (hu : u ≪ w) :
    u.place ≠ f2 := by
  rcases mem_prefix.mp hw with (rfl | rfl) | (rfl | rfl) | rfl | rfl <;>
    first | exact (before_fork hu).elim | rw [before_signal.mp hu]; decide

/-- On the stated five learners, standard coverage, the full quorum Knowledge scheme
and preservation of a uniform depth-one bound exclude hiding completion. There is
no hypothesis on Agreement, votes, deliveries, or the fresh proposals in a hiding
extension. -/
theorem not_hiding (Proto : Protocol Sig Participant σ)
    (coverage : ∀ M : Model Sig Participant, M.learner = T → corrOf σ M = κ →
      EnvOK σ M → Coherent σ M → DepthLE σ M 1 → Proto.env M)
    (bound : ∀ M : Model Sig Participant, M.learner = T → corrOf σ M = κ →
      M ∈ Proto.executions → Proto.env M → DepthLE σ M 1)
    (network : ∀ M : Model Sig Participant, M.learner = T → corrOf σ M = κ →
      M ∈ Proto.executions → Proto.env M →
      Proto.fair M → M ⊨ᵀ ThyLive σ.liveSymb) :
    ¬ Proto.HidingCompletion := by
  intro hide
  have hκ₀ := HidingClockExclusion.model_correlation σ T κ startHistory
  have he₀ := coverage M₀ rfl hκ₀ prefix_environment (coherent hκ₀) prefix_budget
  have hlseq : ∀ p ∈ livePair, isSequential p M₀.history.val := by
    intro p h
    rcases h with rfl | rfl <;> exact permanent_seq (by decide) (by decide)
  have hvis : ∀ u ∈ M₀.history.val, u.place ∈ livePair → u ∈ visible := by
    intro u _ h
    change u.place ≠ f2
    rcases h with h | h <;> rw [h] <;> decide
  obtain ⟨N,hN,hfair,henv,hT,hκ',hlive,hsub,hnew⟩ :=
    hide M₀ (start_execution Proto) he₀ livePair visible hlseq
      (fun w hw _ u hu => old_no_hidden_past hw hu) hvis
  have hκ : corrOf σ N = κ := hκ'.trans hκ₀
  have hnet := network N hT hκ hN henv hfair
  have hx : signal x a1 ∈ N.history.val :=
    hsub _ (mem_prefix.mpr (Or.inl (Or.inl rfl)))
  have hy : signal y a2 ∈ N.history.val :=
    hsub _ (mem_prefix.mpr (Or.inr (Or.inl (Or.inl rfl))))
  let E : Sig.EventType := ⟨σ.proposeSymb,[a1]⟩
  have hQ : ⊨[N] □ᶠ↓[[c]] ((Formula.predicate0 σ.liveSymb) ∧ᶠ Formula.ofEvent E) := by
    intro p
    apply quorum_exists_iff.mpr
    refine ⟨livePair, ?_, ?_⟩
    · rw [hT]
      change ∀ q, q ∈ base c → q = x ∨ q = y
      simp [base]
    · intro q hq
      rcases hq with rfl | rfl
      · exact ⟨_, hx, rfl, Sat.and_intro N _ ((hlive _ _).mpr (Or.inl rfl))
          (ofEvent_iff.mpr ⟨rfl,hx⟩)⟩
      · exact ⟨_, hy, rfl, Sat.and_intro N _ ((hlive _ _).mpr (Or.inr rfl))
          (ofEvent_iff.mpr ⟨rfl,hy⟩)⟩
  have hxlive := (hlive x N.history.val).mpr (Or.inl rfl)
  have knowledge := live_eventually_knows_box Participant N hnet (.event E) hQ x
  obtain ⟨m,hm,_,hmcert⟩ := (Sat.sometime N _ _).mp (Sat.imp_elim N _ knowledge hxlive)
  obtain ⟨Q,hQ',seen⟩ := (HBB4.cert_iff (N.time_le_of_mem hm) c E).mp hmcert
  rw [hT] at hQ'
  have seed {p : Participant} {v : Learner} (hp : p ∈ livePair)
      (hs : signal p v ∈ N.history.val) (hq : p ∈ Q) : fork f1 v ≪ m := by
    obtain ⟨u,hum,hup,_⟩ := seen p hq
    have hu := N.history.time_subset hm u hum
    have hseq := Proto.fair_sequential N hfair p ((hlive _ _).mpr hp)
    have hpre : fork f1 v ≪ signal p v := before_signal.mpr rfl
    rcases hseq (signal p v) u hs hu rfl hup with h | h | h
    · exact accessible_trans (N.time_le_of_mem hm)
        (accessible_trans (N.time_le_of_mem hu) hpre h) hum
    · have hplace : f1 = p := by simpa [before_signal.mp h, fork] using hup
      rcases hp with rfl | rfl <;> contradiction
    · exact accessible_trans (N.time_le_of_mem hm) (h ▸ hpre) hum
  have hma : fork f1 a1 ≪ m := seed (Or.inl rfl) hx (hQ' x (by change x ∈ base c; decide))
  have hmb : fork f1 a2 ≪ m := seed (Or.inr rfl) hy (hQ' y (by change y ∈ base c; decide))
  have hm1 := forks_expose hma hmb
  have hm2 : isSequential f2 m.time := by
    intro u _ hum _ huf _
    by_cases hold : m ∈ M₀.history.val
    · exact (old_no_hidden_past hold hum huf).elim
    have hu := N.history.time_subset hm u hum
    by_cases huo : u ∈ M₀.history.val
    · exact ((hnew m hm hold).2 u hum huo huf).elim
    rcases (hnew u hu huo).1 with h | h <;> rw [h] at huf <;> contradiction
  have hfinal : ¬ isSequential f2 N.history.val :=
    forks_expose (hsub _ (mem_prefix.mpr (Or.inr (Or.inr (Or.inl rfl)))))
      (hsub _ (mem_prefix.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  have row1 (w : W) : Correlated N σ.correlationSymb w c cc1 ↔ isSequential f1 w.time := by
    change corrOf σ N _ _ _ _ ↔ _
    rw [hκ]
    simp [κ,active]
  have row2 (w : W) : Correlated N σ.correlationSymb w c cc2 ↔ isSequential f2 w.time := by
    change corrOf σ N _ _ _ _ ↔ _
    rw [hκ]
    simp [κ,active]
  let u := fork f1 a1
  have hu := N.history.time_subset hm u hma
  let F := finalWorld N x
  have hstart := endingDepthChain_zero (R := Correlated N σ.correlationSymb) (a := c)
    (N.time_le_of_mem hu)
  have hmid := endingDepthChain_append hstart hma (N.time_le_of_mem hm) (by
    intro t ht eq
    rcases ht with ht | rfl
    · exact before_fork ht
    · have h : Correlated N σ.correlationSymb u c cc1 := (row1 u).mpr (Ctx.isSequential_empty _)
      exact hm1 ((row1 m).mp (Eq.mp (congrFun eq cc1) h)))
  have hlast := endingDepthChain_append (w := F) hmid hm (PreHistory.happensBeforeEq_refl _)
    (by
      intro t ht eq
      have hs : isSequential f2 t.time := by
        rcases ht with ht | rfl
        · exact Params.isSequential_mono (Params.time_subset_of_accessible
            (N.time_le_of_mem hm) ht) hm2
        · exact hm2
      exact hfinal ((row2 F).mp (Eq.mp (congrFun eq cc2) ((row2 t).mpr hs))))
  have ho := endingDepthChain_le hlast
  have hc := bound N hT hκ hN henv c
  omega

/-- In particular, any instance of the last-tuple protocol on these five
learners with the standard uniform budget one fails hiding completion. -/
theorem local_not_hiding (Λ : Set Learner)
    (hcomp : HBB4.Local.Completion (BudgetDepth.Rounds.symbols 1) Λ T κ) :
    ¬ (HBB4.Local.localProtocol (BudgetDepth.Rounds.symbols 1) Λ
      (HBB4.Stable.Construction.distinct_symbols 1) T κ hcomp).HidingCompletion := by
  apply not_hiding
  · intro M hT hκ he hc hd
    exact ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) M he hc hd,hT,hκ⟩
  · intro M _ _ _ he
    exact he.1.1.depthBound_dominates
  · intro M _ _ _ _ hf
    exact hf.1

/-- info: 'ModalDistribution.LowerBound.CrossedFuseHiding.not_hiding' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_hiding

/-- info: 'ModalDistribution.LowerBound.CrossedFuseHiding.local_not_hiding' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_not_hiding

end ModalDistribution.LowerBound.CrossedFuseHiding
