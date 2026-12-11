import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSymmetry
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryOptimality

/-! # An exact per-instance criterion using finite causal histories

A reply table chooses histories for targets and for concrete completion
requests. Its tuples are available only by the inductive derivations below.
No local permission set, fairness relation, or protocol is a strategy variable.
The tests reject an unsafe graft, a bad target, or a bad reply to a supported
prefix. Ordinary completion forbids new proposals; hiding completion forbids
new observations of hidden old worlds, as in the original abstract interface.
-/
namespace ModalDistribution.LowerBound.TopologyDepth.Synthesis

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P V X : Type} [Nonempty P]
abbrev H (P V : Type) := History P (Event V)
abbrev W (P V : Type) := World P (Event V)
abbrev Mdl (P V : Type) [Nonempty P] := Model (signature V) P

inductive Mode | ordinary | hidden

/-- The visible part of the old finite history is given as a list of tuples. -/
inductive Request (P V X : Type)
  | target (x : X)
  | extend (old : H P V) (live : Set P) (visible : List (W P V)) (mode : Mode)

def Legal (h : H P V) (L : Set P) (cut : List (W P V)) (mode : Mode) : Prop :=
  (∀ p ∈ L, isSequential p h.val) ∧
    match mode with
    | .ordinary => True
    | .hidden =>
      (∀ t ∈ h.val, t ∈ cut → ∀ s, s ≪ t → s ∈ cut) ∧
      (∀ t ∈ h.val, t.place ∈ L → t ∈ cut)

def Extends (h k : H P V) (L : Set P) (cut : List (W P V)) (mode : Mode) : Prop :=
  h.val ⊆ k.val ∧ ∀ w ∈ k.val, w ∉ h.val → w.place ∈ L ∧
    match mode with
    | .ordinary => ∀ v, w.event ≠ .some ⟨.propose,[v]⟩
    | .hidden => ∀ u, u ≪ w → u ∈ h.val → u ∈ cut

def Marks (M : Mdl P V) (L : Set P) : Prop :=
  ∀ p h, IsLive (σ V) M p h ↔ p ∈ L

def Response (goal : X → Mdl P V → Prop) (R : Request P V X) (M : Mdl P V) : Prop :=
  match R with
  | .target x => goal x M
  | .extend h L vis mode => Marks M L ∧ Extends h M.history L vis mode

def Compatible (E : Mdl P V → Prop) (h : H P V) : Prop :=
  ∃ M, E M ∧ M.history = h

def Safety (M : Mdl P V) : Prop :=
  ∀ a b v u : V, (∀ p, Correlated M (σ V).correlationSymb (finalWorld M p) a b) →
    Occurs M ((σ V).deliver a v) → Occurs M ((σ V).deliver b u) → v = u

def Terminal (M : Mdl P V) : Prop :=
  (M ⊨ᵀ ThyLive (σ V).liveSymb) ∧
  (∀ l v : V, PaddedEcho.HappyCase M l v →
    ∀ p, IsLive (σ V) M p M.history.val → OccursAt M p ((σ V).deliver l v)) ∧
  (∀ a b v : V, (∀ p, Correlated M (σ V).correlationSymb (finalWorld M p) a b) →
    (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive (σ V) M p M.history.val) →
    Occurs M ((σ V).deliver a v) → ∀ p, IsLive (σ V) M p M.history.val →
      OccursAt M p ((σ V).deliver b v))

/-- Only a concrete target reply, a free proposal, or a reply to a previously
supported finite prefix can contribute a tuple. A finite prefix has finitely
many non-null worlds and one event label per world. -/
inductive Built (E : Mdl P V → Prop) (reply : Request P V X → H P V) : W P V → Prop
  | target (x : X) {w} (mem : w ∈ (reply (.target x)).val) : Built E reply w
  | proposal (h k : H P V) (w : W P V) (v : V) (label : w.event = .some ⟨.propose,[v]⟩)
      (added : ∀ t, t ∈ k.val ↔ t ∈ h.val ∨ t = w) (mem : w ∈ k.val)
      (prior : ∀ s ∈ h.val, ∀ A, s.event = .some A → Built E reply s) : Built E reply w
  | extend (h : H P V) (L : Set P) (cut : List (W P V)) (mode : Mode)
      (env : Compatible E h) (legal : Legal h L cut mode)
      (prior : ∀ s ∈ h.val, ∀ A, s.event = .some A → Built E reply s)
      {w} (mem : w ∈ (reply (.extend h L cut mode)).val) : Built E reply w

def Supported (E : Mdl P V → Prop) (reply : Request P V X → H P V) (h : H P V) : Prop :=
  ∀ s ∈ h.val, ∀ A, s.event = .some A → Built E reply s

def Due (E : Mdl P V → Prop) (reply : Request P V X → H P V) : Request P V X → Prop
  | .target _ => True
  | .extend h L cut mode => Compatible E h ∧ Legal h L cut mode ∧ Supported E reply h

/-- A table is accepted by checking terminal replies and ruling out a pair of
conflicting deliveries in any finite graft of derived tuples. -/
structure Passes (E : Mdl P V → Prop) (goal : X → Mdl P V → Prop)
    (reply : Request P V X → H P V) : Prop where
  safe : ∀ M, E M → Supported E reply M.history → Safety M
  answers : ∀ R, Due E reply R → ∃ M, M.history = reply R ∧ E M ∧ Terminal M ∧ Response goal R M

def Feasible (E : Mdl P V → Prop) (goal : X → Mdl P V → Prop) : Prop :=
  ∃ reply, Passes E goal reply

/-- Here a protocol is chosen once for every target of the instance. -/
def Realizable (E : Mdl P V → Prop) (goal : X → Mdl P V → Prop) : Prop :=
  ∃ Proto : Protocol (signature V) P (σ V),
    Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = E ∧
    (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (σ V).liveSymb) ∧
    ∀ x, ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ goal x M

private theorem terminal_of_correct (P₀ : Protocol (signature V) P (σ V)) (correct : P₀.Correct)
    (network : ∀ M, P₀.fair M → M ⊨ᵀ ThyLive (σ V).liveSymb)
    {M : Mdl P V} (exec : M ∈ P₀.executions) (env : P₀.env M) (fair : P₀.fair M) :
    Terminal M := by
  refine ⟨network M fair,?_,correct.2.2 M exec env fair⟩
  intro l v hh
  exact correct.2.1 M exec env fair l v hh.1 hh.2.1 hh.2.2

theorem table_of_protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (E : Mdl P V → Prop) (fixed : ∀ M, E M → M.learner = T ∧ corrOf (σ V) M = κ)
    (goal : X → Mdl P V → Prop) (hP : Realizable E goal) : Feasible E goal := by
  classical
  obtain ⟨P₀,hcorrect,hhide,hEnv,hnet,goals⟩ := hP
  let accepts (R : Request P V X) (M : Mdl P V) :=
    M ∈ P₀.executions ∧ P₀.env M ∧ P₀.fair M ∧ Response goal R M
  let reply (R : Request P V X) : H P V :=
    if h : ∃ M, accepts R M then (Classical.choose h).history else emptyHist
  have answer (R : Request P V X) (h : ∃ M, accepts R M) :
      ∃ M, M.history = reply R ∧ accepts R M := by
    exact ⟨Classical.choose h,by simp only [reply,dite_eq_left h],Classical.choose_spec h⟩
  let appears (w : W P V) := ∃ M ∈ P₀.executions, M.learner = T ∧ corrOf (σ V) M = κ ∧ w ∈ M.history.val
  have graft (M : Mdl P V) (ht : M.learner = T) (hk : corrOf (σ V) M = κ)
      (ha : ∀ w ∈ M.history.val, ∀ A, w.event = .some A → appears w) : M ∈ P₀.executions := by
    apply P₀.local_closure
    intro w hw A hA
    obtain ⟨N,hN,hT,hκ,hwN⟩ := ha w hw A hA
    exact ⟨N,hN,hT.trans ht.symm,hκ.trans hk.symm,hwN⟩
  have source {h : H P V} {L cut mode} (he : Compatible E h) (hl : Legal h L cut mode)
      (ha : ∀ w ∈ h.val, ∀ A, w.event = .some A → appears w) :
      ∃ N, accepts (.extend h L cut mode) N := by
    obtain ⟨M,hM,rfl⟩ := he
    obtain ⟨ht,hk⟩ := fixed M hM
    have hx := graft M ht hk ha
    have heM := hEnv ▸ hM
    cases mode with
    | ordinary =>
      obtain ⟨N,hN,hf,hen,_,_,live,sub,ctrl⟩ := P₀.fair_completion M hx heM L hl.1
      exact ⟨N,hN,hen,hf,live,sub,ctrl⟩
    | hidden =>
      obtain ⟨N,hN,hf,hen,_,_,live,sub,ctrl⟩ := hhide M hx heM L (fun w => w ∈ cut) hl.1 hl.2.1 hl.2.2
      exact ⟨N,hN,hen,hf,live,sub,ctrl⟩
  have appears_reply {R : Request P V X} (ok : ∃ M, accepts R M) {w} (hw : w ∈ (reply R).val) : appears w := by
    obtain ⟨N,hn,hx,he,_,_⟩ := answer R ok
    obtain ⟨ht,hk⟩ := fixed N (hEnv ▸ he)
    exact ⟨N,hx,ht,hk,hn ▸ hw⟩
  have sound {w : W P V} (hw : Built E reply w) : appears w := by
    induction hw with
    | target x mem => exact appears_reply (R := .target x) (goals x) mem
    | proposal h k w v label added mem prior ih =>
      let N := PaddedEcho.run T κ ∅ k
      let M := PaddedEcho.run T κ ∅ h
      have hx := graft M rfl (PaddedEcho.run_corr ..) ih
      exact ⟨N,P₀.propose_free M N hx rfl rfl w v label added,rfl,PaddedEcho.run_corr ..,mem⟩
    | extend h L cut m he hl old mem ih => exact appears_reply (source he hl ih) mem
  refine ⟨reply,?_,?_⟩
  · intro M he hs
    obtain ⟨ht,hk⟩ := fixed M he
    have hx := graft M ht hk (fun w hw A hA => sound (hs w hw A hA))
    exact hcorrect.1 M hx (hEnv ▸ he)
  · intro R due
    have ok : ∃ M, accepts R M := by
      cases R with
      | target x => exact goals x
      | extend h L cut m =>
        exact source due.1 due.2.1 (fun w hw A hA => sound (due.2.2 w hw A hA))
    obtain ⟨M,hr,hx,he,hf,ans⟩ := answer R ok
    exact ⟨M,hr,hEnv ▸ he,terminal_of_correct P₀ hcorrect hnet hx he hf,ans⟩

theorem protocol_of_table (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (E : Mdl P V → Prop) (fixed : ∀ M, E M → M.learner = T ∧ corrOf (σ V) M = κ)
    (goal : X → Mdl P V → Prop) (feas : Feasible E goal) : Realizable E goal := by
  classical
  obtain ⟨reply,pass⟩ := feas
  have respond {M : Mdl P V} (supported : Supported E reply M.history) (he : E M)
      {L cut mode} (hl : Legal M.history L cut mode) :
      ∃ N, Supported E reply N.history ∧ Terminal N ∧ E N ∧
      N.learner = M.learner ∧ corrOf (σ V) N = corrOf (σ V) M ∧ Marks N L ∧
      Extends M.history N.history L cut mode := by
    let R : Request P V X := .extend M.history L cut mode
    have compatible : Compatible E M.history := ⟨M,he,rfl⟩
    obtain ⟨N,hist,hE,ht,hmarks,hext⟩ := pass.answers R ⟨compatible,hl,supported⟩
    obtain ⟨hT,hκ⟩ := fixed N hE
    obtain ⟨mT,mκ⟩ := fixed M he
    exact ⟨N,fun _ hw _ _ => .extend _ _ _ _ compatible hl supported (hist ▸ hw),
      ht,hE,hT.trans mT.symm,hκ.trans mκ.symm,hmarks,hext⟩
  let P₀ : Protocol (signature V) P (σ V) := {
    executions := fun M => Supported E reply M.history
    env := E
    fair := Terminal
    fair_sequential := fun M hf p hp =>
      thyLive_liveSeq hf.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) hp
    fair_observes := by
      intro M hf p hp w hw A hA hl
      have h := thyLive_knowledgeDiamond hf.1 [] (.ofEvent A) (.event A)
        (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
      have pre : ⟪finalWorld M p⟫ ⊨[M] ⤒ᶠ (♢ᶠ↓[[]] ((σ V).live ∧ᶠ .ofEvent A)) := by
        apply (Sat.atEnd ..).mpr
        exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w hl (ofEvent_iff.mpr ⟨hA,hw⟩)⟩
      obtain ⟨t,ht,htp,ho⟩ := (Sat.sometime ..).mp (h pre hp)
      exact ⟨t,ht,htp,observedAt_iff.mpr ho⟩
    local_closure := by
      intro M all w hw A hA
      obtain ⟨N,hn,_,_,hwn⟩ := all w hw A hA
      exact hn w hwn A hA
    propose_free := by
      intro M N hm _ _ w v label added t ht A hA
      rcases (added t).mp ht with old | rfl
      · exact hm t old A hA
      · exact .proposal M.history N.history _ v label added ht hm
    fair_completion := by
      intro M hx he L hl
      obtain ⟨N,hN,hf,hen,hT,hκ,hlive,ext⟩ :=
        respond hx he (cut := []) (mode := .ordinary) ⟨hl,trivial⟩
      exact ⟨N,hN,hf,hen,hT,hκ,hlive,ext.1,ext.2⟩ }
  refine ⟨P₀,⟨fun M hs he => pass.safe M he hs,?_,?_⟩,?_,rfl,fun _ hf => hf.1,?_⟩
  · intro M _ _ hf l v hq hu ho
    exact hf.2.1 l v ⟨hq,hu,ho⟩
  · intro M _ _ hf
    exact hf.2.2
  · intro M hx he L Vis hl down vis
    let cut := M.history.val.toList.filter (fun t => decide (t ∈ Vis))
    have mem (t : W P V) : t ∈ cut ↔ t ∈ M.history.val ∧ t ∈ Vis := by simp [cut,mem_toList]
    have legal : Legal M.history L cut .hidden := ⟨hl,
      fun t ht hc u hu => (mem u).mpr ⟨M.history.time_subset ht u hu,down t ht ((mem t).mp hc).2 u hu⟩,
      fun t ht hp => (mem t).mpr ⟨ht,vis t ht hp⟩⟩
    obtain ⟨N,hN,hf,hen,hT,hκ,hlive,ext⟩ := respond hx he legal
    exact ⟨N,hN,hf,hen,hT,hκ,hlive,ext.1,fun w hw hn =>
      ⟨(ext.2 w hw hn).1,fun u hu hM => ((mem u).mp ((ext.2 w hw hn).2 u hu hM)).2⟩⟩
  · intro x
    obtain ⟨M,hh,he,hf,hg⟩ := pass.answers (.target x) trivial
    exact ⟨M,fun _ hw _ _ => .target x (hh ▸ hw),he,hf,hg⟩

theorem iff_protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (E : Mdl P V → Prop) (fixed : ∀ M, E M → M.learner = T ∧ corrOf (σ V) M = κ)
    (goal : X → Mdl P V → Prop) : Feasible E goal ↔ Realizable E goal :=
  ⟨protocol_of_table T κ E fixed goal,table_of_protocol T κ E fixed goal⟩

/-- A legal good-case target fixes a learner, value, quorum and delivery author. -/
structure Target (T : Topology (signature V) P) where
  learner : V
  value : V
  quorum : Set P
  quorum_ok : quorum ∈ (T learner).quorums
  deliverer : P
  member : deliverer ∈ quorum
  other : ∃ p ∈ quorum, p ≠ deliverer

/-- The unique proposal author may be chosen by the schedule. -/
def Within {T : Topology (signature V) P} (cap : Nat) (x : Target T) (M : Mdl P V) : Prop :=
  Marks M x.quorum ∧ PaddedEcho.HappyCase M x.learner x.value ∧
  (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[x.value]⟩ ∧
    ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
  ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (σ V).deliver x.learner x.value) ∧ d.place = x.deliverer ∧
    UsesOnly x.quorum d ∧ HonestCone d ∧ AfterProposal (σ V) d ∧ worldDepth d ≤ cap

/-- Finite list of candidate numbers; feasibility of each candidate is the
potentially infinite reply-table condition. -/
noncomputable def first (E : Mdl P V → Prop) (T : Topology (signature V) P) (bound : Nat) : Option Nat := by
  classical
  exact (List.range (bound+1)).find? fun n => decide (Feasible E (Within (T := T) n))

theorem first_spec (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (E : Mdl P V → Prop) (fixed : ∀ M, E M → M.learner = T ∧ corrOf (σ V) M = κ)
    (bound : Nat) (attained : Realizable E (Within (T := T) bound)) :
    ∃ n, first E T bound = some n ∧ n ≤ bound ∧ Realizable E (Within (T := T) n) ∧
      ∀ k, Realizable E (Within (T := T) k) → n ≤ k := by
  classical
  have atBound := (iff_protocol T κ E fixed _).mpr attained
  cases hf : first E T bound with
  | none =>
    have f := List.find?_range_eq_none.mp hf bound (Nat.lt_succ_self _)
    simp [atBound] at f
  | some n =>
    obtain ⟨hf₁,hm,hl⟩ := List.find?_range_eq_some.mp hf
    have yes : Feasible E (Within (T := T) n) := of_decide_eq_true hf₁
    have small := List.mem_range.mp hm
    refine ⟨n,rfl,by omega,(iff_protocol T κ E fixed _).mp yes,?_⟩
    intro k hk
    by_cases h : k < n
    · have no := hl k h
      have pass := (iff_protocol T κ E fixed _).mpr hk
      simp [pass] at no
    · omega

/-- The per-instance minimax optimum for a nonempty schedule-stable positive
budget is exactly the first passing finite-history synthesis test. It is
attained by one protocol simultaneously for every eligible target.
On a vacuous family of targets the minimum is zero. -/
theorem optimum (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (stable : HBB4.FrozenRecovery.Concrete.EnvStable T κ r)
    (tick : HBB4.Local.Hiding.TickInvariant κ)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (seed : ∃ M, HBB4.FrozenRecovery.Concrete.Environment T κ r M) :
    let E := HBB4.FrozenRecovery.Concrete.Environment T κ r
    ∃ n, first E T (r+1+3) = some n ∧ n ≤ r+1+3 ∧ Realizable E (Within (T := T) n) ∧
      (∀ k, Realizable E (Within (T := T) k) → n ≤ k) ∧ (Nonempty (Target T) → 2 ≤ n) := by
  let E := HBB4.FrozenRecovery.Concrete.Environment T κ r
  have fixed (M : Mdl P V) (he : E M) := he.2
  obtain ⟨proto,correct,hide,env,net,exact⟩ :=
    HBB4.FrozenRecovery.Concrete.exists_protocol T κ r stable tick ps allP vs allV seed
  have upper : Realizable E (Within (T := T) (r+1+3)) := by
    refine ⟨proto,correct,hide,env,net,?_⟩
    intro x
    obtain ⟨p,hp,hn⟩ := x.other
    obtain ⟨M,hx,he,hf,_,_,hl,hh,hu,d,hd,hD,hplace,hcone,hhon,hafter,hdepth⟩ :=
      exact x.learner x.value x.quorum x.quorum_ok p x.deliverer hp x.member hn
    exact ⟨M,hx,he,hf,hl,hh,hu,d,hd,hD,hplace,hcone,hhon,hafter,Nat.le_of_eq hdepth⟩
  obtain ⟨n,he,hn,hyes,hmin⟩ := first_spec T κ E fixed (r+1+3) upper
  refine ⟨n,he,hn,hyes,hmin,?_⟩
  rintro ⟨x⟩
  obtain ⟨_,_,_,_,_,each⟩ := hyes
  obtain ⟨_,_,_,_,_,_,_,d,_,_,_,_,_,after,depth⟩ := each x
  exact Nat.le_trans (after_lower after) depth

/-- The exposure-based class uses the original last-tuple stability premise. -/
theorem optimum_of_exposure (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (exposure : HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ)
    (stable : HBB4.Local.Hiding.EnvStable T κ (r+1))
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (seed : ∃ M, HBB4.FrozenRecovery.Concrete.Environment T κ r M) :
    let E := HBB4.FrozenRecovery.Concrete.Environment T κ r
    ∃ n, first E T (r+1+3) = some n ∧ n ≤ r+1+3 ∧ Realizable E (Within (T := T) n) ∧
      (∀ k, Realizable E (Within (T := T) k) → n ≤ k) ∧ (Nonempty (Target T) → 2 ≤ n) :=
  optimum T κ r (HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.of_exposure exposure stable)
    (HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.tick_of_exposure exposure) ps allP vs allV seed

end ModalDistribution.LowerBound.TopologyDepth.Synthesis
