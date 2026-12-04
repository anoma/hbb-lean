import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryOptimality

/-! # A hereditary clock with an arbitrary finite-history evidence predicate

The topology is fixed. Evidence is an explicit predicate of finite histories.
The environment and budget statements need no evidence assumptions; null and
slow-delivery recoding invariance have their precise evidence premises.
-/

namespace ModalDistribution.LowerBound.PayloadHistoryClock

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

abbrev P := InvariantHistoryOptimality.P
abbrev V := InvariantHistoryOptimality.V
abbrev Sig := InvariantHistoryOptimality.Sig
abbrev σ := InvariantHistoryOptimality.σ
abbrev W := InvariantHistoryOptimality.W
abbrev H := InvariantHistoryOptimality.H
abbrev Past := InvariantHistoryOptimality.Past
abbrev Mdl := InvariantHistoryOptimality.Mdl
abbrev Trigger := InvariantHistoryOptimality.Trigger
abbrev T := InvariantHistoryOptimality.T
abbrev base := InvariantHistoryOptimality.base
abbrev Core := InvariantHistoryOptimality.Core
abbrev Allowed := InvariantHistoryOptimality.Allowed

open InvariantHistoryOptimality (trigger_mono trigger_layer_iff trigger_relabel_iff
  no_trigger_of_no_two principal allowed_preserve base_intersection participants values allP allV)

def Gate (E : Past → Prop) (h : Past) : Prop := ¬ Trigger h ∨ E h

noncomputable def K (E : Past → Prop) : Past → Prop :=
  PreHistory.happensBefore_wellFounded.fix
    (fun h rec => Gate E h ∧ ∀ h' : Past, ∀ hb : h' ≺− h, rec h' hb)

theorem K_unfold (E : Past → Prop) (h : Past) :
    K E h ↔ Gate E h ∧ ∀ h' : Past, h' ≺− h → K E h' := by
  classical
  unfold K
  simpa using (PreHistory.happensBefore_wellFounded.fix_eq
    (fun h rec => Gate E h ∧ ∀ h' : Past, ∀ hb : h' ≺− h, rec h' hb) h)

theorem K_iff (E : Past → Prop) (h : Past) :
    K E h ↔ Gate E h ∧ ∀ w : W, w ∈ h → K E w.time := by
  rw [K_unfold]
  constructor
  · rintro ⟨hg,hh⟩
    exact ⟨hg,fun w hw => hh w.time (History.happensBefore_of_mem hw)⟩
  · rintro ⟨hg,hh⟩
    refine ⟨hg,?_⟩
    rintro h' ⟨p,e,ht⟩
    exact hh (p,e,h') ht

theorem k_desc {E : Past → Prop} {h : Past} (hk : K E h) {w : W} (hw : w ∈ h) :
    K E w.time := ((K_iff E h).mp hk).2 w hw

theorem k_of_no_trigger (E : Past → Prop) {h : Past}
    (hered : isHereditarilyTransitive h) (none : ¬ Trigger h) : K E h := by
  have go : ∀ h : Past, isHereditarilyTransitive h → ¬ Trigger h → K E h := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh hn
    apply (K_unfold E h).mpr
    refine ⟨Or.inl hn,fun h' hb => ih h' hb (hh.desc hb) ?_⟩
    exact fun ht => hn (trigger_mono (hh.trans h' hb) ht)
  exact go h hered none

theorem k_of_evidence (E : Past → Prop) {h : Past} (hit : E h)
    (past : ∀ w ∈ h, K E w.time) : K E h :=
  (K_iff E h).mpr ⟨Or.inr hit,past⟩

theorem k_no_trigger {E : Past → Prop} {h : Past} (none : ¬ E h)
    (hk : K E h) : ¬ Trigger h := by
  rcases ((K_iff E h).mp hk).1 with hn | he
  · exact hn
  · exact (none he).elim

theorem k_layer_iff (E : Past → Prop)
    (mono : ∀ {h k : Past}, h ⊆ k → E h → E k) (h : H) (ps : List P) :
    K E (ObservationClosure.layer h ps).val ↔ K E h.val := by
  constructor
  · intro hk
    cases ps with
    | nil =>
      have same : (ObservationClosure.layer h []).val = h.val := by
        cases h with | mk h hh => cases h; rfl
      rwa [same] at hk
    | cons p ps =>
      exact k_desc hk (ObservationClosure.tick_mem (show p ∈ p :: ps from List.mem_cons_self))
  · intro hk
    apply (K_iff E _).mpr
    refine ⟨?_,?_⟩
    · rcases ((K_iff E h.val).mp hk).1 with hn | he
      · exact Or.inl (fun ht => hn ((trigger_layer_iff h ps).mp ht))
      · exact Or.inr (mono
          (ObservationClosure.subset_layer h ps) he)
    · intro w hw
      rcases ObservationClosure.mem_layer.mp hw with ⟨p,_,rfl⟩ | hold
      · exact hk
      · exact k_desc hk hold

theorem k_relabel_iff (E : Past → Prop)
    (f : MaybeEvent Sig.EventType → MaybeEvent Sig.EventType)
    (null : ∀ e, f e = † ↔ e = †)
    (evidence : ∀ h, E (HistoryRelabel.history f h) ↔ E h) (h : Past) :
    K E (HistoryRelabel.history f h) ↔ K E h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  rw [K_iff E _,K_iff E h]
  have gates : Gate E (HistoryRelabel.history f h) ↔ Gate E h :=
    or_congr (not_congr (trigger_relabel_iff f null h)) (evidence h)
  refine and_congr gates ⟨?_,?_⟩
  · intro all w hw
    exact (ih w.time (History.happensBefore_of_mem hw)).mp
      (all (HistoryRelabel.world f w) (HistoryRelabel.mem_map f hw))
  · intro all w hw
    obtain ⟨w₀,hw₀,rfl⟩ := (HistoryRelabel.mem_iff f h w).mp hw
    exact (ih w₀.time (History.happensBefore_of_mem hw₀)).mpr (all w₀ hw₀)

def κ (E : Past → Prop) : Correlation Sig P := fun _ h a b =>
  a = b ∨ (Core a ∧ Core b ∧ K E h)

theorem corr {E : Past → Prop} {M : Mdl} (hk : corrOf σ M = κ E)
    (w : W) (a b : V) :
    Correlated M σ.correlationSymb w a b ↔ a = b ∨ (Core a ∧ Core b ∧ K E w.time) := by
  change corrOf σ M _ _ _ _ ↔ _
  rw [hk]
  rfl

theorem coherent (E : Past → Prop) {M : Mdl} (hk : corrOf σ M = κ E) : Coherent σ M := by
  have mono {w u : W} (hu : u ≪ w) {a b : V}
      (hab : Correlated M σ.correlationSymb w a b) : Correlated M σ.correlationSymb u a b := by
    rw [corr hk] at hab ⊢
    exact hab.imp_right (fun h => ⟨h.1,h.2.1,k_desc h.2.2 hu⟩)
  refine ⟨?_,?_,?_,?_⟩
  · intro w _ a b hab
    rw [corr hk] at hab ⊢
    exact hab.imp Eq.symm (fun h => ⟨h.2.1,h.1,h.2.2⟩)
  · intro w _ a b c hab hbc
    rw [corr hk] at hab hbc ⊢
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr ⟨hab.1,hbc.2.1,hab.2.2⟩
  · intro w _ a b hab u hu _
    exact mono hu hab
  · intro w _ a b hab u hu
    exact mono hu hab

theorem depth_one (E : Past → Prop) {M : Mdl} (hk : corrOf σ M = κ E) : DepthLE σ M 1 := by
  classical
  intro a
  obtain ⟨ws,_,_,distinct⟩ := ThyHBB4.maxDepth_attained M (Correlated M σ.correlationSymb) a
  apply Classical.byContradiction
  intro hn
  let n := ThyHBB4.maxDepth M (Correlated M σ.correlationSymb) a
  let i : Fin (n+1) := ⟨0,by omega⟩
  let j : Fin (n+1) := ⟨1,by dsimp [n]; omega⟩
  let k : Fin (n+1) := ⟨2,by dsimp [n]; omega⟩
  have rows {u v : W} (same : K E u.time ↔ K E v.time) :
      ThyHBB4.correlationRow (Correlated M σ.correlationSymb) a u =
        ThyHBB4.correlationRow (Correlated M σ.correlationSymb) a v := by
    funext b
    apply propext
    change Correlated M σ.correlationSymb u a b ↔ Correlated M σ.correlationSymb v a b
    rw [corr hk,corr hk,same]
  have pair (A B C : Prop) : (A ↔ B) ∨ (A ↔ C) ∨ (B ↔ C) := by
    by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [a,b,c]
  rcases pair (K E (ws i).time) (K E (ws j).time) (K E (ws k).time) with h | h | h
  · exact distinct i j (by exact Nat.zero_lt_succ _) (rows h)
  · exact distinct i k (by exact Nat.zero_lt_succ _) (rows h)
  · exact distinct j k (by exact Nat.lt_succ_self _) (rows h)

theorem allowed_of_env {E : Past → Prop} {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ E) (he : EnvOK σ M) : Allowed M.history.val := by
  have single (a : V) (p : P) (only : base a = [p]) : isSequential p M.history.val := by
    let f := finalWorld M (0 : P)
    have ec := he (PreHistory.happensBeforeEq_refl _) ((corr hk f a a).mpr (Or.inl rfl))
    have hq : (fun p => p ∈ base a) ∈ (M.learner a).quorums := by
      rw [ht]; exact fun _ hp => hp
    obtain ⟨q,hq,hs⟩ := (sat_diamond_pair_iff M f a a Formula.seq).mp ec _ hq _ hq
    have eq : q = p := by have hs := hq.1; simp [only] at hs; exact hs
    exact eq ▸ hs
  exact ⟨single 3 0 (by decide),single 4 1 (by decide),single 5 2 (by decide)⟩

theorem env_of_allowed {E : Past → Prop} {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ E) (allowed : Allowed M.history.val) : EnvOK σ M := by
  intro w hw a b hab
  have hs := allowed_preserve allowed (fun _ => ThyHBB4.isSequential_of_possible hw)
  rw [corr hk] at hab
  have inter : ∃ p, p ∈ base a ∧ p ∈ base b ∧ isSequential p w.time := by
    obtain ⟨p,hp,hq,hpseq⟩ := base_intersection a b
      (hab.imp_right (fun h => ⟨h.1,h.2.1⟩))
    refine ⟨p,hp,hq,?_⟩
    rcases hpseq with rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
  obtain ⟨p,hp,hq,seq⟩ := inter
  apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
  intro Q hQ U hU
  rw [ht] at hQ hU
  exact ⟨p,⟨hQ p hp,hU p hq⟩,seq⟩

theorem env_iff_sequential {E : Past → Prop} {M : Mdl}
    (ht : M.learner = T) (hk : corrOf σ M = κ E) : EnvOK σ M ↔ Allowed M.history.val :=
  ⟨allowed_of_env ht hk,env_of_allowed ht hk⟩

abbrev standard (E : Past → Prop) := HBB4.FrozenRecovery.Concrete.Environment T (κ E) 0

theorem environment_of_allowed (E : Past → Prop) {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ E) (allowed : Allowed M.history.val) : standard E M :=
  ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) _
    (env_of_allowed ht hk allowed) (coherent E hk) (depth_one E hk),ht,hk⟩

theorem stable (E : Past → Prop) : HBB4.Local.Hiding.EnvStable T (κ E) 1 := by
  intro M he ht hk Live H _ keep
  have allowed := allowed_preserve (allowed_of_env ht hk he.1.correlationSeq) keep
  exact (environment_of_allowed E rfl (HBB4.Local.Hiding.model_correlation T (κ E) 1 Live H) allowed).1

theorem tickInvariant (E : Past → Prop)
    (mono : ∀ {h k : Past}, h ⊆ k → E h → E k) : HBB4.Local.Hiding.TickInvariant (κ E) := by
  intro p H ps
  funext a b
  apply propext
  unfold κ
  rw [k_layer_iff E mono]

theorem invariant (E : Past → Prop)
    (recode : ∀ h, E (HistoryRelabel.history
      HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode h) ↔ E h) :
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.Invariant (κ E) := by
  intro p h
  funext a b
  apply propext
  unfold κ
  have null (e : MaybeEvent Sig.EventType) :
      HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode e = † ↔ e = † := by
    cases e with
    | none => exact Iff.rfl
    | some e => rcases e with ⟨s,xs⟩; cases s <;>
        simp [HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode]
  rw [k_relabel_iff E _ null recode]

theorem seed (E : Past → Prop) : ∃ M, standard E M := by
  refine ⟨PaddedEcho.run T (κ E) ∅ emptyHist,environment_of_allowed E rfl (PaddedEcho.run_corr ..) ?_⟩
  have seq (p : P) : isSequential p (emptyHist : H).val := by
    intro w u hw; exact (mem_emptyHist w hw).elim
  exact ⟨seq 0,seq 1,seq 2⟩

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.stable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stable

end ModalDistribution.LowerBound.PayloadHistoryClock
