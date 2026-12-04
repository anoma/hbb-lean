import ModalDistribution.LowerBound.HBB4Analysis.CrossedFuseHiding
import ModalDistribution.LowerBound.FiniteHistories.QuorumRounds

/-!
# A scheduling-stable crossed-fuse topology

Two self-correlated learners impose the fault restriction used by the bounded
crossed-fuse search. Their principal quorums are `{f1,f2}` and `{s}`.
The other five learners retain their quorums and correlation. All seven
learners receive the ordinary Agreement and termination guarantees.
-/

namespace ModalDistribution.LowerBound.CrossedFuseStable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (distinct_symbols)
open scoped Formula PreHistory

abbrev P := CrossedFuseHiding.Participant
open CrossedFuseHiding.Participant

inductive Learner | c | a1 | a2 | cc1 | cc2 | fusePair | singleS
  deriving DecidableEq, Inhabited

open Learner
abbrev Sig := signature Learner
abbrev σ := (symbols (V := Learner) 1).toBase
abbrev W := World P Sig.EventType
abbrev H := History P Sig.EventType
abbrev Past := PreHistory P Sig.EventType

def base : Learner → List P
  | .c => [x,y]
  | .a1 => [f1,x,t]
  | .a2 => [f2,y,t]
  | .cc1 => [f1,y,s]
  | .cc2 => [f2,x,s]
  | .fusePair => [f1,f2]
  | .singleS => [s]

def T : Topology Sig P := fun l =>
  HidingClockExclusion.principal (fun p => p ∈ base l) (by
    change ∃ p, p ∈ base l
    cases l <;> first
      | exact ⟨x, by decide⟩
      | exact ⟨y, by decide⟩
      | exact ⟨f1, by decide⟩
      | exact ⟨s, by decide⟩)

def active (h : Past) : Learner → Prop
  | .cc1 => isSequential f1 h
  | .cc2 => isSequential f2 h
  | .fusePair | .singleS => False
  | _ => True

def κ : Correlation Sig P := fun _ h a b => a = b ∨ active h a ∧ active h b

private theorem corr {M : Model Sig P} (hk : corrOf σ M = κ) (w : W) (a b : Learner) :
    Correlated M σ.correlationSymb w a b ↔ a = b ∨ active w.time a ∧ active w.time b := by
  change corrOf σ M _ _ _ _ ↔ _
  rw [hk]
  rfl

theorem coherent {M : Model Sig P} (hk : corrOf σ M = κ) : Coherent σ M := by
  have monoActive {h k : Past} (sub : h ⊆ k) (a : Learner) : active k a → active h a := by
    cases a <;> first | exact id | exact Params.isSequential_mono sub
  have mono {w u : W} (hw : w.time ⪯ M.history.val) (hu : u ≪ w) {a b : Learner}
      (hab : Correlated M σ.correlationSymb w a b) : Correlated M σ.correlationSymb u a b := by
    rw [corr hk] at hab ⊢
    exact hab.imp_right (fun h => ⟨monoActive (Params.time_subset_of_accessible hw hu) _ h.1,
      monoActive (Params.time_subset_of_accessible hw hu) _ h.2⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w _ a b hab
    rw [corr hk] at hab ⊢
    exact hab.imp Eq.symm And.symm
  · intro w _ a b d hab hbd
    rw [corr hk] at hab hbd ⊢
    rcases hab with rfl | hab
    · exact hbd
    rcases hbd with rfl | hbd
    · exact Or.inr hab
    exact Or.inr ⟨hab.1, hbd.2⟩
  · intro w hw a b hab u hu _
    exact mono hw hu hab
  · intro w hw a b hab u hu
    exact mono hw hu hab

structure Allowed (h : Past) : Prop where
  xSeq : isSequential x h
  ySeq : isSequential y h
  tSeq : isSequential t h
  sSeq : isSequential s h
  fuse : isSequential f1 h ∨ isSequential f2 h

theorem Allowed.preserve {h k : Past} (a : Allowed h)
    (keep : ∀ p, isSequential p h → isSequential p k) : Allowed k :=
  ⟨keep _ a.xSeq, keep _ a.ySeq, keep _ a.tSeq, keep _ a.sSeq,
    a.fuse.imp (keep _) (keep _)⟩

theorem allowed_of_env {M : Model Sig P} (hT : M.learner = T) (hk : corrOf σ M = κ)
    (he : EnvOK σ M) : Allowed M.history.val := by
  let F := finalWorld M x
  have inter (a b : Learner) (hab : a = b ∨ active F.time a ∧ active F.time b) :
      ∃ p, (p ∈ base a ∧ p ∈ base b) ∧ isSequential p M.history.val := by
    have ec := he (PreHistory.happensBeforeEq_refl _) ((corr hk F a b).mpr hab)
    exact (sat_diamond_pair_iff M F a b Formula.seq).mp ec
      (fun p => p ∈ base a) (by rw [hT]; exact fun _ hp => hp)
      (fun p => p ∈ base b) (by rw [hT]; exact fun _ hp => hp)
  have only {a b : Learner} (hab : a = b ∨ active F.time a ∧ active F.time b)
      (q : P) (hq : ∀ p, p ∈ base a → p ∈ base b → p = q) :
      isSequential q M.history.val := by
    obtain ⟨p,hp,hs⟩ := inter a b hab
    exact hq p hp.1 hp.2 ▸ hs
  refine ⟨only (a := c) (b := a1) (Or.inr ⟨trivial,trivial⟩) x ?_,
    only (a := c) (b := a2) (Or.inr ⟨trivial,trivial⟩) y ?_,
    only (a := a1) (b := a2) (Or.inr ⟨trivial,trivial⟩) t ?_,
    only (a := singleS) (b := singleS) (Or.inl rfl) s ?_, ?_⟩
  · intro p; cases p <;> simp [base]
  · intro p; cases p <;> simp [base]
  · intro p; cases p <;> simp [base]
  · intro p; cases p <;> simp [base]
  · obtain ⟨p,hp,hs⟩ := inter fusePair fusePair (Or.inl rfl)
    have mem : p = f1 ∨ p = f2 := by simpa [base] using hp.1
    rcases mem with rfl | rfl
    · exact Or.inl hs
    · exact Or.inr hs

theorem env_of_allowed {M : Model Sig P} (hT : M.learner = T) (hk : corrOf σ M = κ)
    (ha : Allowed M.history.val) : EnvOK σ M := by
  intro w hw a b hab
  have hs := ha.preserve (fun _ => isSequential_of_possible hw)
  rw [corr hk] at hab
  have inter : ∃ p, p ∈ base a ∧ p ∈ base b ∧ isSequential p w.time := by
    cases a <;> cases b <;> simp [active] at hab <;> first
      | exact ⟨x, by decide, by decide, hs.xSeq⟩
      | exact ⟨y, by decide, by decide, hs.ySeq⟩
      | exact ⟨t, by decide, by decide, hs.tSeq⟩
      | exact ⟨s, by decide, by decide, hs.sSeq⟩
      | exact ⟨f1, by decide, by decide, hab⟩
      | exact ⟨f2, by decide, by decide, hab⟩
      | exact hs.fuse.elim (fun h => ⟨f1, by decide, by decide, h⟩)
          (fun h => ⟨f2, by decide, by decide, h⟩)
  obtain ⟨p,hp,hq,hseq⟩ := inter
  apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
  intro U hU V hV
  rw [hT] at hU hV
  exact ⟨p, ⟨hU p hp,hV p hq⟩, hseq⟩

theorem environment_iff {M : Model Sig P} (hT : M.learner = T) (hk : corrOf σ M = κ) :
    EnvOK σ M ↔ Allowed M.history.val :=
  ⟨allowed_of_env hT hk, env_of_allowed hT hk⟩

theorem depth_one {M : Model Sig P} (hk : corrOf σ M = κ)
    (ha : Allowed M.history.val) : DepthLE σ M 1 := by
  classical
  intro l
  obtain ⟨ws,possible,_,distinct⟩ := maxDepth_attained M (Correlated M σ.correlationSymb) l
  apply Classical.byContradiction
  intro hn
  let n := maxDepth M (Correlated M σ.correlationSymb) l
  let i : Fin (n+1) := ⟨0, by omega⟩
  let j : Fin (n+1) := ⟨1, by dsimp [n]; omega⟩
  let k : Fin (n+1) := ⟨2, by dsimp [n]; omega⟩
  have eqRow {u v : W} (h1 : isSequential f1 u.time ↔ isSequential f1 v.time)
      (h2 : isSequential f2 u.time ↔ isSequential f2 v.time) :
      correlationRow (Correlated M σ.correlationSymb) l u =
        correlationRow (Correlated M σ.correlationSymb) l v := by
    have activeEq (a : Learner) : active u.time a ↔ active v.time a := by
      cases a <;> first | exact Iff.rfl | exact h1 | exact h2
    funext a
    apply propext
    exact ((corr hk u l a).trans (or_congr Iff.rfl (and_congr (activeEq l) (activeEq a)))).trans
      (corr hk v l a).symm
  have somePair (p : P) (lift : ∀ r s : Fin (n+1),
      (isSequential p (ws r).time ↔ isSequential p (ws s).time) →
      correlationRow (Correlated M σ.correlationSymb) l (ws r) =
        correlationRow (Correlated M σ.correlationSymb) l (ws s)) : False := by
    have two (A B C : Prop) : (A ↔ B) ∨ (A ↔ C) ∨ (B ↔ C) := by
      by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp [ha,hb,hc]
    rcases two (isSequential p (ws i).time) (isSequential p (ws j).time)
      (isSequential p (ws k).time) with h | h | h
    · exact distinct i j (by exact Nat.zero_lt_succ _) (lift i j h)
    · exact distinct i k (by exact Nat.zero_lt_succ _) (lift i k h)
    · exact distinct j k (by exact Nat.lt_succ_self _) (lift j k h)
  rcases ha.fuse with h | h
  · exact somePair f2 (fun r s hh => eqRow (iff_of_true
      (isSequential_of_possible (possible r) h) (isSequential_of_possible (possible s) h)) hh)
  · exact somePair f1 (fun r s hh => eqRow hh (iff_of_true
      (isSequential_of_possible (possible r) h) (isSequential_of_possible (possible s) h)))

theorem envStable : HBB4.Local.Hiding.EnvStable T κ 1 := by
  intro M he hT hk Live H _ keep
  have ha := (allowed_of_env hT hk he.1.correlationSeq).preserve keep
  have hk' := HBB4.Local.Hiding.model_correlation T κ 1 Live H
  exact HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) _
    (env_of_allowed rfl hk' ha) (coherent hk') (depth_one hk' ha)

theorem tickInvariant : HBB4.Local.Hiding.TickInvariant κ := by
  intro q H ps
  have same (a : Learner) : active (ObservationClosure.layer H ps).val a ↔ active H.val a := by
    cases a <;> first | exact Iff.rfl | exact ObservationClosure.sequential_layer_iff
  funext a b
  exact propext (or_congr Iff.rfl (and_congr (same a) (same b)))

private def participants : List P := [x,y,t,s,f1,f2]
private def learners : List Learner := [c,a1,a2,cc1,cc2,fusePair,singleS]
private theorem allP (p : P) : p ∈ participants := by cases p <;> decide
private theorem allL (l : Learner) (_ : l ∈ (Set.univ : Set Learner)) : l ∈ learners := by
  cases l <;> decide

theorem completion : HBB4.Local.Completion (symbols 1) Set.univ T κ :=
  HBB4.Local.Hiding.completion envStable tickInvariant participants allP learners allL

def protocol : Protocol Sig P σ :=
  HBB4.Local.localProtocol (symbols 1) Set.univ (distinct_symbols 1) T κ completion

theorem correct : protocol.Correct :=
  HBB4.Local.localProtocol_correct (symbols 1) (distinct_symbols 1) T κ completion

theorem hidingCompletion : protocol.HidingCompletion :=
  HBB4.Local.Hiding.hidingCompletion envStable tickInvariant participants allP learners allL completion

theorem covers (M : Model Sig P) (hT : M.learner = T) (hk : corrOf σ M = κ)
    (he : EnvOK σ M) (hc : Coherent σ M) (hd : DepthLE σ M 1) : protocol.env M :=
  ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) _ he hc hd,hT,hk⟩

open HBB4.Stable.Construction (append append_mem append_subset mem_append
  append_sequential_iff backward_of_local local_of_backward)

def Q : Set P := fun p => p ∈ base c

namespace Witness

private def voters : List P := base c
private def rounds (v : Learner) : H := QuorumRounds.history voters x c v 4
private def run (h : H) := HBB4.Local.Hiding.model T κ ∅ h
private def delivery (v : Learner) : W := (y,.some ⟨.deliverSlow,[c,v]⟩,(rounds v).val)
private def history (v : Learner) : H := append (rounds v) y (.some ⟨.deliverSlow,[c,v]⟩)
private def proposal (v : Learner) : W := QuorumRounds.event voters x c v 0 x

private theorem quorum : Q ∈ (T c).quorums := fun _ h => h

private theorem certificate (v : Learner) :
    HBB4.HasCert T c (delivery v) ⟨.vote 1,[c,v]⟩ := by
  refine ⟨Q,quorum,fun p hp => ?_⟩
  exact ⟨QuorumRounds.event voters x c v 3 p,
    Layers.event_mem _ _ (by decide) (by exact hp), rfl, rfl⟩

private theorem backward (v : Learner) : run (history v) ∈ protocol.executions := by
  have hb : ThyHBB4C.BackwardRules (run (rounds v)) (symbols 1) :=
    QuorumRounds.backward voters x c v (fun _ => Iff.rfl) quorum 1 _ rfl rfl
  apply backward_of_local
  intro w hw
  rcases mem_append.mp hw with rfl | hw
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro _ hh; cases hh
    · intro _ _ hh; cases hh
    · intro _ _ _ hh; cases hh
    · intro l u he
      have hh : c = l ∧ v = u := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj he); simp at hs; exact hs
      obtain ⟨rfl,rfl⟩ := hh
      exact certificate v
    · intro _ _ hh; cases hh
    · intro _ _ hh; cases hh
    · intro _ _ _ _ _ hh; cases hh
  · have old := local_of_backward hb hw
    rw [show corrOf σ (run (rounds v)) = κ from HBB4.Local.Hiding.model_correlation T κ 1 _ _] at old
    rw [show corrOf σ (run (history v)) = κ from HBB4.Local.Hiding.model_correlation T κ 1 _ _]
    exact old

private theorem geometry (v : Learner) :
    UsesOnly Q (delivery v) ∧ AfterProposal σ (delivery v) ∧ worldDepth (delivery v) = 5 := by
  have hactor (k : Nat) : x ∈ QuorumRounds.actors voters x k := by
    by_cases hk : k = 0 <;> simp [QuorumRounds.actors, hk, voters, base]
  refine ⟨⟨by change y ∈ base c; decide, ?_⟩, ?_, ?_⟩
  · intro w hw
    obtain ⟨k,_,p,hp,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
    by_cases hk : k = 0
    · subst k
      have hpx : p = x := by simpa [QuorumRounds.actors] using hp
      subst p
      change x ∈ base c
      decide
    · exact (by simpa [QuorumRounds.actors, hk] using hp : p ∈ voters)
  · intro w hw hp
    refine ⟨proposal v,?_,v,rfl⟩
    rcases mem_cone.mp hw with rfl | hw
    · exact Layers.event_mem _ _ (by decide) (hactor 0)
    · obtain ⟨k,_,p,ha,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
      have hpos : 0 < k := by
        cases k with
        | zero =>
          have hpx : p = x := by simpa [QuorumRounds.actors] using ha
          have hpy : p = y := hp
          exact (by decide : x ≠ y) (hpx.symm.trans hpy) |>.elim
        | succ k => omega
      exact Layers.event_mem _ _ hpos (hactor 0)
  · exact Layers.height_time _ _ (fun k => ⟨x,hactor k⟩) 4

private theorem proposals (v : Learner) {w : W} (hw : w ∈ (history v).val) {u : Learner}
    (he : w.event = .some ⟨.propose,[u]⟩) : u = v := by
  rcases mem_append.mp hw with rfl | hw
  · cases he
  · obtain ⟨k,_,p,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
    match k with
    | 0 =>
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj he) |>.symm
      simp at hs; exact hs
    | 1 | k+2 => simp [Layers.event,QuorumRounds.label] at he

/-- The silent first fuse creates incomparable null observations, one at
empty time and one seeing the unique proposal by x. -/
private def initialNull : W := (f1,†,.mk [])
private def laterNull (v : Learner) : W := (f1,†,(singleHist x (.some ⟨.propose,[v]⟩)).val)
private def exposedHistory (v : Learner) : H :=
  unionHist (history v) (unionHist (singleHist f1 †)
    (append (singleHist x (.some ⟨.propose,[v]⟩)) f1 †))

private theorem proposal_mem (v : Learner) : proposal v ∈ (history v).val :=
  append_subset _ _ _ _ (Layers.event_mem _ _ (by decide) (by simp [QuorumRounds.actors]))

private theorem mem_exposed {v : Learner} {w : W} : w ∈ (exposedHistory v).val ↔
    w ∈ (history v).val ∨ w = initialNull ∨ w = laterNull v := by
  change w ∈ (unionHist _ (unionHist _ (append _ _ _))).val ↔ _
  rw [mem_unionHist,mem_unionHist,mem_singleHist,mem_append,mem_singleHist]
  refine ⟨?_,?_⟩
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (h ▸ proposal_mem v)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

private theorem exposed_backward (v : Learner) : run (exposedHistory v) ∈ protocol.executions := by
  apply protocol.local_closure
  intro w hw E he
  rcases mem_exposed.mp hw with ho | rfl | rfl
  · exact ⟨run (history v),backward v,rfl,rfl,ho⟩
  · cases he
  · cases he

private theorem not_seq {v : Learner} {h : Past} (h₀ : initialNull ∈ h) (h₁ : laterNull v ∈ h) :
    ¬ isSequential f1 h := by
  intro seq
  rcases seq _ _ h₀ h₁ rfl rfl with h | h | h
  · have eq := mem_singleHist.mp h
    have bad : f1 = x := congrArg World.place eq
    contradiction
  · exact List.not_mem_nil h
  · have bad := congrArg World.time h
    have lens := congrArg (fun k : Past => k.toList.length) bad
    exact (by decide : (0 : Nat) ≠ 1) lens

private theorem unique_source {v : Learner} {w : W} (hw : w ∈ (history v).val)
    {u : Learner} (he : w.event = .some ⟨.propose,[u]⟩) : w = proposal v := by
  rcases mem_append.mp hw with rfl | hw
  · cases he
  · obtain ⟨k,_,p,hp,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
    match k with
    | 0 =>
      have eq : p = x := by simpa [QuorumRounds.actors] using hp
      rw [eq]; rfl
    | 1 | k+2 => simp [Layers.event, QuorumRounds.label] at he

/-- For every proposed value there is a fair execution with precisely x and y
live, one proposed value seen by a live participant, and an honest, quorum-only
slow delivery for c by y after the proposal at exactly depth five. Its
central correlation row actually changes once, and no fast delivery occurs. -/
theorem exact (v : Learner) :
    ∃ M ∈ protocol.executions, protocol.env M ∧ protocol.fair M ∧
      (∀ p h, IsLive σ M p h ↔ p ∈ Q) ∧ PaddedEcho.HappyCase M c v ∧
      maxDepth M (Correlated M σ.correlationSymb) c = 1 ∧
      (∃ p ∈ M.history.val, p.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = p) ∧
      (∀ l u, ¬ Occurs M ((symbols 1).deliverFast l u)) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 1).deliverSlow c v) ∧
        d.place = y ∧ UsesOnly Q d ∧ HonestCone d ∧ AfterProposal σ d ∧ worldDepth d = 5 := by
  let M₀ := run (exposedHistory v)
  have origSeq (p : P) : isSequential p (history v).val :=
    append_sequential_iff.mpr (Layers.sequential _ _ 4 _)
  have hseq (p : P) (hn : p ≠ f1) : isSequential p M₀.history.val := by
    apply isSequential_of_events_in (H' := (history v).val) ?_ (origSeq p)
    intro w hw hp
    rcases mem_exposed.mp hw with ho | rfl | rfl
    · exact ho
    · exact (hn hp.symm).elim
    · exact (hn hp.symm).elim
  have ha : Allowed M₀.history.val :=
    ⟨hseq _ (by decide),hseq _ (by decide),hseq _ (by decide),hseq _ (by decide),
     Or.inr (hseq _ (by decide))⟩
  have hk := HBB4.Local.Hiding.model_correlation T κ 1 (∅ : Set P) (exposedHistory v)
  have he := covers M₀ rfl hk (env_of_allowed rfl hk ha) (coherent hk) (depth_one hk ha)
  obtain ⟨M,hM,hfair,henv,hT,hκ',hLive,hsub,hnew⟩ :=
    protocol.fair_completion M₀ (exposed_backward v) he Q (by
      intro p hp
      apply hseq
      intro heq
      subst p
      exact (by decide : f1 ∉ base c) hp)
  have hκ := hκ'.trans hk
  have origSub {w : W} (hw : w ∈ (history v).val) : w ∈ M₀.history.val :=
    mem_exposed.mpr (Or.inl hw)
  have hd₀ : delivery v ∈ (history v).val := append_mem _ _ _
  have hd := hsub _ (origSub hd₀)
  have hp := hsub _ (origSub (proposal_mem v))
  have origin {w : W} (hw : w ∈ M.history.val) {u : Learner}
      (he : w.event = .some ⟨.propose,[u]⟩) : w ∈ (history v).val := by
    by_cases old : w ∈ M₀.history.val
    · rcases mem_exposed.mp old with h | rfl | rfl
      · exact h
      · cases he
      · cases he
    · exact ((hnew w hw old).2 u he).elim
  have hhappy : PaddedEcho.HappyCase M c v := by
    refine ⟨⟨Q,?_,fun p h => (hLive _ _).mpr h⟩,
      ⟨v,⟨proposal v,hp,ofEvent_iff.mpr ⟨rfl,hp⟩⟩,?_⟩,?_⟩
    · rw [hT]
      exact quorum
    · rintro u ⟨w,hw,he⟩
      exact proposals v (origin hw (ofEvent_iff.mp he).1) (ofEvent_iff.mp he).1
    · let e := QuorumRounds.event voters x c v 1 x
      have he₀ : e ∈ (history v).val := append_subset _ _ _ _
        (Layers.event_mem _ _ (by decide) (by simp [QuorumRounds.actors,voters,base]))
      refine ⟨e,hsub e (origSub he₀),(hLive _ _).mpr ?_,proposal v,?_,ofEvent_iff.mpr ⟨rfl,hp⟩⟩
      · change x ∈ base c
        decide
      · exact Layers.event_mem _ _ (by decide) (by simp [QuorumRounds.actors])
  have hon : HonestCone (delivery v) := by
    intro p
    apply isSequential_of_events_in (H' := (history v).val) ?_ (origSeq p)
    intro w hw _
    rcases mem_cone.mp hw with rfl | h
    · exact hd₀
    · exact (history v).time_subset hd₀ _ h
  obtain ⟨hu,hp',hdep⟩ := geometry v
  have exposure : ¬ isSequential f1 M.history.val := not_seq (v := v)
    (hsub _ (mem_exposed.mpr (Or.inr (Or.inl rfl))))
    (hsub _ (mem_exposed.mpr (Or.inr (Or.inr rfl))))
  have rowDepth : maxDepth M (Correlated M σ.correlationSymb) c = 1 := by
    have start := endingDepthChain_zero (R := Correlated M σ.correlationSymb) (a := c)
      (M.time_le_of_mem hp)
    have chain := endingDepthChain_append (w := finalWorld M x) start hp
      (PreHistory.happensBeforeEq_refl _) (by
        intro u h rows
        rcases h with h | rfl
        · exact List.not_mem_nil h
        · have startRow : Correlated M σ.correlationSymb (proposal v) c cc1 :=
            (corr hκ _ _ _).mpr (Or.inr ⟨trivial,Ctx.isSequential_empty _⟩)
          have finalRow := (corr hκ (finalWorld M x) c cc1).mp (Eq.mp (congrFun rows cc1) startRow)
          rcases finalRow with h | h
          · contradiction
          · exact exposure h.2)
    exact Nat.le_antisymm (henv.1.1.depthBound_dominates _) (endingDepthChain_le chain)
  have noF2 : ∀ w ∈ M.history.val, w.place ≠ f2 := by
    intro w hw hplace
    by_cases old : w ∈ M₀.history.val
    · rcases mem_exposed.mp old with orig | rfl | rfl
      · rcases mem_append.mp orig with rfl | orig
        · contradiction
        · have qmem := hu.2 w orig
          exact (by decide : f2 ∉ base c) (hplace ▸ qmem)
      · contradiction
      · contradiction
    · exact (by decide : f2 ∉ base c) (hplace ▸ (hnew _ hw old).1)
  have noFast (l u : Learner) : ¬ Occurs M ((symbols 1).deliverFast l u) := by
    rintro ⟨w,hw,fast⟩
    obtain ⟨g,hg,hp,_⟩ := (local_of_backward (M := M)
      (σ := symbols 1) hM hw).fast l u (ofEvent_iff.mp fast).1 f2 (by
        intro a b ha _ hap _
        exact (noF2 _ (M.history.time_subset hw _ ha) hap).elim)
    exact noF2 _ (M.history.time_subset hw _ hg) hp
  exact ⟨M,hM,henv,hfair,hLive,hhappy,rowDepth,
    ⟨proposal v,hp,rfl,fun _ hw _ he => unique_source (origin hw he) he⟩,noFast,
    delivery v,hd,ofEvent_iff.mpr ⟨rfl,hd⟩,rfl,hu,hon,hp',hdep⟩

end Witness

/-- info: 'ModalDistribution.LowerBound.CrossedFuseStable.hidingCompletion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hidingCompletion

/-- info: 'ModalDistribution.LowerBound.CrossedFuseStable.correct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct

/-- info: 'ModalDistribution.LowerBound.CrossedFuseStable.Witness.exact' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.exact

end ModalDistribution.LowerBound.CrossedFuseStable
