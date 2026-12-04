import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityObstruction

/-! # A delivery-invariant bounded-computation clock

The trigger is a non-null action that observes a non-null action authored by
participant two. Every correlation query inspects only the finite history.
The environment is independent of the clock: participants zero, one and two
must be sequential. The optional correlation clique changes only the semantic
agreement and cascade obligations.
-/

namespace ModalDistribution.LowerBound.InvariantHistoryOptimality

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

abbrev P := Fin 4
abbrev V := Fin 6
abbrev Sig := signature V
abbrev σ := (symbols (V := V) 1).toBase
abbrev W := World P Sig.EventType
abbrev H := History P Sig.EventType
abbrev Past := PreHistory P Sig.EventType
abbrev Mdl := Model Sig P

def Trigger (h : Past) : Prop :=
  ∃ w ∈ h, w.event ≠ † ∧ ∃ u ∈ w.time, u.place = 2 ∧ u.event ≠ †

theorem trigger_mono {h k : Past} (sub : h ⊆ k) : Trigger h → Trigger k := by
  rintro ⟨w,hw,hn,u,hu,hp,he⟩
  exact ⟨w,sub w hw,hn,u,hu,hp,he⟩

abbrev Evidence (R : Nat → Prop) (h : Past) := HistoryOptimalityObstruction.Evidence R h

def Gate (R : Nat → Prop) (h : Past) : Prop := ¬ Trigger h ∨ Evidence R h

noncomputable def K (R : Nat → Prop) : Past → Prop :=
  PreHistory.happensBefore_wellFounded.fix
    (fun h rec => Gate R h ∧ ∀ h' : Past, ∀ hb : h' ≺− h, rec h' hb)

theorem K_unfold (R : Nat → Prop) (h : Past) :
    K R h ↔ Gate R h ∧ ∀ h' : Past, h' ≺− h → K R h' := by
  classical
  unfold K
  simpa using (PreHistory.happensBefore_wellFounded.fix_eq
    (fun h rec => Gate R h ∧ ∀ h' : Past, ∀ hb : h' ≺− h, rec h' hb) h)

theorem K_iff (R : Nat → Prop) (h : Past) :
    K R h ↔ Gate R h ∧ ∀ w : W, w ∈ h → K R w.time := by
  rw [K_unfold]
  constructor
  · rintro ⟨hg,hh⟩
    exact ⟨hg,fun w hw => hh w.time (History.happensBefore_of_mem hw)⟩
  · rintro ⟨hg,hh⟩
    refine ⟨hg,?_⟩
    rintro h' ⟨p,e,ht⟩
    exact hh (p,e,h') ht

theorem k_desc {R : Nat → Prop} {h : Past} (hk : K R h) {w : W} (hw : w ∈ h) :
    K R w.time := ((K_iff R h).mp hk).2 w hw

theorem k_of_no_trigger (R : Nat → Prop) {h : Past}
    (hered : isHereditarilyTransitive h) (none : ¬ Trigger h) : K R h := by
  have go : ∀ h : Past, isHereditarilyTransitive h → ¬ Trigger h → K R h := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh hn
    apply (K_unfold R h).mpr
    refine ⟨Or.inl hn,fun h' hb => ih h' hb (hh.desc hb) ?_⟩
    exact fun ht => hn (trigger_mono (hh.trans h' hb) ht)
  exact go h hered none

theorem k_of_evidence (R : Nat → Prop) {h : Past} (hit : Evidence R h)
    (past : ∀ w ∈ h, K R w.time) : K R h :=
  (K_iff R h).mpr ⟨Or.inr hit,past⟩

theorem k_no_trigger_of_none {R : Nat → Prop} (none : ∀ n, ¬ R n)
    {h : Past} (hk : K R h) : ¬ Trigger h := by
  rcases ((K_iff R h).mp hk).1 with hn | ⟨w,hw,n,hn,hit⟩
  · exact hn
  · exact (none n hit).elim

theorem no_trigger_of_no_two {h : Past} (hered : isHereditarilyTransitive h)
    (none : ∀ w ∈ h, w.place ≠ (2 : P)) : ¬ Trigger h := by
  rintro ⟨w,hw,_,u,hu,hp,_⟩
  exact none u (hered.trans w.time (History.happensBefore_of_mem hw) u hu) hp

theorem trigger_layer_iff (h : H) (ps : List P) :
    Trigger (ObservationClosure.layer h ps).val ↔ Trigger h.val := by
  constructor
  · rintro ⟨w,hw,hn,u,hu,hp,he⟩
    rcases ObservationClosure.mem_layer.mp hw with ⟨p,_,rfl⟩ | hold
    · exact (hn rfl).elim
    · exact ⟨w,hold,hn,u,hu,hp,he⟩
  · exact trigger_mono (ObservationClosure.subset_layer h ps)

theorem k_layer_iff (R : Nat → Prop) (h : H) (ps : List P) :
    K R (ObservationClosure.layer h ps).val ↔ K R h.val := by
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
    apply (K_iff R _).mpr
    refine ⟨?_,?_⟩
    · rcases ((K_iff R h.val).mp hk).1 with hn | he
      · exact Or.inl (fun ht => hn ((trigger_layer_iff h ps).mp ht))
      · exact Or.inr (HistoryOptimalityObstruction.evidence_mono R
          (ObservationClosure.subset_layer h ps) he)
    · intro w hw
      rcases ObservationClosure.mem_layer.mp hw with ⟨p,_,rfl⟩ | hold
      · exact hk
      · exact k_desc hk hold

theorem trigger_relabel_iff (f : MaybeEvent Sig.EventType → MaybeEvent Sig.EventType)
    (null : ∀ e, f e = † ↔ e = †) (h : Past) :
    Trigger (HistoryRelabel.history f h) ↔ Trigger h := by
  constructor
  · rintro ⟨w,hw,hn,u,hu,hp,he⟩
    obtain ⟨w₀,hw₀,rfl⟩ := (HistoryRelabel.mem_iff f h w).mp hw
    obtain ⟨u₀,hu₀,rfl⟩ := (HistoryRelabel.mem_iff f w₀.time u).mp hu
    exact ⟨w₀,hw₀,fun eq => hn ((null w₀.event).mpr eq),u₀,hu₀,hp,
      fun eq => he ((null u₀.event).mpr eq)⟩
  · rintro ⟨w,hw,hn,u,hu,hp,he⟩
    exact ⟨HistoryRelabel.world f w,HistoryRelabel.mem_map f hw,
      fun eq => hn ((null w.event).mp eq),HistoryRelabel.world f u,
      HistoryRelabel.mem_map f hu,hp,fun eq => he ((null u.event).mp eq)⟩

theorem evidence_relabel_iff (R : Nat → Prop)
    (f : MaybeEvent Sig.EventType → MaybeEvent Sig.EventType) (h : Past) :
    Evidence R (HistoryRelabel.history f h) ↔ Evidence R h := by
  constructor
  · rintro ⟨w,hw,n,hn,hit⟩
    obtain ⟨w₀,hw₀,rfl⟩ := (HistoryRelabel.mem_iff f h w).mp hw
    have dep : worldDepth (HistoryRelabel.world f w₀) = worldDepth w₀ :=
      HistoryRelabel.height f w₀.time
    exact ⟨w₀,hw₀,n,dep ▸ hn,hit⟩
  · rintro ⟨w,hw,n,hn,hit⟩
    refine ⟨HistoryRelabel.world f w,HistoryRelabel.mem_map f hw,n,?_,hit⟩
    change n ≤ PreHistory.height (HistoryRelabel.history f w.time)
    rwa [HistoryRelabel.height]

theorem k_relabel_iff (R : Nat → Prop)
    (f : MaybeEvent Sig.EventType → MaybeEvent Sig.EventType)
    (null : ∀ e, f e = † ↔ e = †) (h : Past) :
    K R (HistoryRelabel.history f h) ↔ K R h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  rw [K_iff R _,K_iff R h]
  have gates : Gate R (HistoryRelabel.history f h) ↔ Gate R h :=
    or_congr (not_congr (trigger_relabel_iff f null h)) (evidence_relabel_iff R f h)
  refine and_congr gates ⟨?_,?_⟩
  · intro all w hw
    exact (ih w.time (History.happensBefore_of_mem hw)).mp
      (all (HistoryRelabel.world f w) (HistoryRelabel.mem_map f hw))
  · intro all w hw
    obtain ⟨w₀,hw₀,rfl⟩ := (HistoryRelabel.mem_iff f h w).mp hw
    exact (ih w₀.time (History.happensBefore_of_mem hw₀)).mpr (all w₀ hw₀)

def base (a : V) : List P :=
  if a = 0 then [0,2] else if a = 1 then [1,2] else if a = 2 then [0,1]
  else if a = 3 then [0] else if a = 4 then [1] else [2]

theorem value_cases (a : V) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
  simp only [Fin.ext_iff]
  omega

def T : Topology Sig P := fun a => HidingClockExclusion.principal
  (fun p => p ∈ base a) (by
    change ∃ p, p ∈ base a
    rcases value_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩)

theorem principal (a : V) (Q : Set P) :
    Q ∈ (T a).quorums ↔ ∀ p ∈ base a, p ∈ Q := Iff.rfl

def Core (a : V) : Prop := a.val < 3

def κ (R : Nat → Prop) : Correlation Sig P := fun _ h a b =>
  a = b ∨ (Core a ∧ Core b ∧ K R h)

theorem corr {R : Nat → Prop} {M : Mdl} (hk : corrOf σ M = κ R)
    (w : W) (a b : V) :
    Correlated M σ.correlationSymb w a b ↔ a = b ∨ (Core a ∧ Core b ∧ K R w.time) := by
  change corrOf σ M _ _ _ _ ↔ _
  rw [hk]
  rfl

theorem coherent (R : Nat → Prop) {M : Mdl} (hk : corrOf σ M = κ R) : Coherent σ M := by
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

theorem depth_one (R : Nat → Prop) {M : Mdl} (hk : corrOf σ M = κ R) : DepthLE σ M 1 := by
  classical
  intro a
  obtain ⟨ws,_,_,distinct⟩ := ThyHBB4.maxDepth_attained M (Correlated M σ.correlationSymb) a
  apply Classical.byContradiction
  intro hn
  let n := ThyHBB4.maxDepth M (Correlated M σ.correlationSymb) a
  let i : Fin (n+1) := ⟨0,by omega⟩
  let j : Fin (n+1) := ⟨1,by dsimp [n]; omega⟩
  let k : Fin (n+1) := ⟨2,by dsimp [n]; omega⟩
  have rows {u v : W} (same : K R u.time ↔ K R v.time) :
      ThyHBB4.correlationRow (Correlated M σ.correlationSymb) a u =
        ThyHBB4.correlationRow (Correlated M σ.correlationSymb) a v := by
    funext b
    apply propext
    change Correlated M σ.correlationSymb u a b ↔ Correlated M σ.correlationSymb v a b
    rw [corr hk,corr hk,same]
  have pair (A B C : Prop) : (A ↔ B) ∨ (A ↔ C) ∨ (B ↔ C) := by
    by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [a,b,c]
  rcases pair (K R (ws i).time) (K R (ws j).time) (K R (ws k).time) with h | h | h
  · exact distinct i j (by exact Nat.zero_lt_succ _) (rows h)
  · exact distinct i k (by exact Nat.zero_lt_succ _) (rows h)
  · exact distinct j k (by exact Nat.lt_succ_self _) (rows h)

def Allowed (h : Past) : Prop :=
  isSequential (0 : P) h ∧ isSequential (1 : P) h ∧ isSequential (2 : P) h

theorem allowed_preserve {h k : Past} (a : Allowed h)
    (keep : ∀ p, isSequential p h → isSequential p k) : Allowed k :=
  ⟨keep _ a.1,keep _ a.2.1,keep _ a.2.2⟩

theorem allowed_of_env {R : Nat → Prop} {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ R) (he : EnvOK σ M) : Allowed M.history.val := by
  have single (a : V) (p : P) (only : base a = [p]) : isSequential p M.history.val := by
    let f := finalWorld M (0 : P)
    have ec := he (PreHistory.happensBeforeEq_refl _) ((corr hk f a a).mpr (Or.inl rfl))
    have hq : (fun p => p ∈ base a) ∈ (M.learner a).quorums := by
      rw [ht]; exact fun _ hp => hp
    obtain ⟨q,hq,hs⟩ := (sat_diamond_pair_iff M f a a Formula.seq).mp ec _ hq _ hq
    have eq : q = p := by have hs := hq.1; simp [only] at hs; exact hs
    exact eq ▸ hs
  exact ⟨single 3 0 (by decide),single 4 1 (by decide),single 5 2 (by decide)⟩

theorem base_intersection (a b : V) (hc : a = b ∨ Core a ∧ Core b) :
    ∃ p : P, p ∈ base a ∧ p ∈ base b ∧ (p = 0 ∨ p = 1 ∨ p = 2) := by
  have table : ∀ a b : V, (a = b ∨ Core a ∧ Core b) →
      ∃ p : P, p ∈ base a ∧ p ∈ base b ∧ (p = 0 ∨ p = 1 ∨ p = 2) := by
    unfold Core
    decide
  exact table a b hc

theorem env_of_allowed {R : Nat → Prop} {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ R) (allowed : Allowed M.history.val) : EnvOK σ M := by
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

theorem env_iff_sequential {R : Nat → Prop} {M : Mdl}
    (ht : M.learner = T) (hk : corrOf σ M = κ R) : EnvOK σ M ↔ Allowed M.history.val :=
  ⟨allowed_of_env ht hk,env_of_allowed ht hk⟩

abbrev standard (R : Nat → Prop) := HBB4.FrozenRecovery.Concrete.Environment T (κ R) 0

theorem environment_of_allowed (R : Nat → Prop) {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ R) (allowed : Allowed M.history.val) : standard R M :=
  ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) _
    (env_of_allowed ht hk allowed) (coherent R hk) (depth_one R hk),ht,hk⟩

theorem stable (R : Nat → Prop) : HBB4.Local.Hiding.EnvStable T (κ R) 1 := by
  intro M he ht hk Live H _ keep
  have allowed := allowed_preserve (allowed_of_env ht hk he.1.correlationSeq) keep
  exact (environment_of_allowed R rfl (HBB4.Local.Hiding.model_correlation T (κ R) 1 Live H) allowed).1

theorem tickInvariant (R : Nat → Prop) : HBB4.Local.Hiding.TickInvariant (κ R) := by
  intro p H ps
  funext a b
  apply propext
  unfold κ
  rw [k_layer_iff]

theorem invariant (R : Nat → Prop) :
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.Invariant (κ R) := by
  intro p h
  funext a b
  apply propext
  unfold κ
  have null (e : MaybeEvent Sig.EventType) :
      HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode e = † ↔ e = † := by
    cases e with
    | none => exact Iff.rfl
    | some e => rcases e with ⟨s,xs⟩; cases s <;> simp [HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode]
  rw [k_relabel_iff R _ null]

/-- The clock ignores all non-null label contents, a stronger restriction than
the required slow-delivery padding invariance. -/
theorem relabel (R : Nat → Prop)
    (f : MaybeEvent Sig.EventType → MaybeEvent Sig.EventType)
    (null : ∀ e, f e = † ↔ e = †) (p : P) (h : Past) :
    κ R p (HistoryRelabel.history f h) = κ R p h := by
  funext a b
  apply propext
  unfold κ
  rw [k_relabel_iff R f null]

theorem factorsThroughMask (R : Nat → Prop) :
    HBB4.FrozenRecovery.Concrete.DeliveryInvariant.FactorsThroughMask (κ R) := by
  intro p h k eq
  let mask := HBB4.FrozenRecovery.Concrete.DeliveryInvariant.mask (V := V)
  have null (e : MaybeEvent Sig.EventType) : mask e = † ↔ e = † := by
    cases e with
    | none => exact Iff.rfl
    | some e =>
      rcases e with ⟨s,xs⟩
      cases s <;> simp [mask,HBB4.FrozenRecovery.Concrete.DeliveryInvariant.mask]
  exact (relabel R mask null p h).symm.trans ((congrArg (κ R p) eq).trans (relabel R mask null p k))

def participants : List P := List.finRange 4
def values : List V := List.finRange 6
theorem allP (p : P) : p ∈ participants := List.mem_ofFn.mpr ⟨p,rfl⟩
theorem allV (v : V) : v ∈ values := List.mem_ofFn.mpr ⟨v,rfl⟩

theorem seed (R : Nat → Prop) : ∃ M, standard R M := by
  refine ⟨PaddedEcho.run T (κ R) ∅ emptyHist,environment_of_allowed R rfl (PaddedEcho.run_corr ..) ?_⟩
  have seq (p : P) : isSequential p (emptyHist : H).val := by
    intro w u hw; exact (mem_emptyHist w hw).elim
  exact ⟨seq 0,seq 1,seq 2⟩

open HBB4.Stable.Construction (append mem_append append_mem)

def padding : Nat → H
  | 0 => emptyHist
  | n+1 => append (padding n) 3 †

theorem padding_labels (n : Nat) {w : W} (hw : w ∈ (padding n).val) :
    w.place = 3 ∧ w.event = † := by
  induction n with
  | zero => exact (mem_emptyHist w hw).elim
  | succ n ih =>
    rcases mem_append.mp hw with rfl | hw
    · exact ⟨rfl,rfl⟩
    · exact ih hw

theorem padding_height (n : Nat) : n+1 ≤ PreHistory.height (padding n).val := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have lt := PreHistory.height_lt_of_happensBefore
      (History.happensBefore_of_mem (append_mem (padding n) 3 († : MaybeEvent Sig.EventType)))
    change PreHistory.height (padding n).val < PreHistory.height (padding (n+1)).val at lt
    omega

theorem padding_evidence (R : Nat → Prop) (n : Nat) (hit : R n) : Evidence R (padding (n+1)).val :=
  ⟨(3,†,(padding n).val),append_mem (padding n) 3 †,n,
    Nat.le_trans (Nat.le_succ n) (padding_height n),hit⟩

theorem padding_no_trigger (n : Nat) : ¬ Trigger (padding n).val := by
  rintro ⟨w,hw,hn,_⟩
  exact hn (padding_labels n hw).2

theorem no_trigger_pasts_of_depth (C : H)
    (lower : ∀ u ∈ C.val, u.place = 2 → 2 ≤ worldDepth u)
    (cap : ∀ w ∈ C.val, worldDepth w ≤ 3) :
    ∀ w ∈ C.val, ¬ Trigger w.time := by
  rintro w hw ⟨v,hv,_,u,hu,hp,_⟩
  have uv := worldDepth_lt_of_accessible hu
  have vw := worldDepth_lt_of_accessible hv
  have umem := C.time_subset (C.time_subset hw v hv) u hu
  have lo := lower u umem hp
  have hi := cap w hw
  omega

theorem no_trigger_of_depth (C : H)
    (lower : ∀ u ∈ C.val, u.place = 2 → 2 ≤ worldDepth u)
    (cap : ∀ w ∈ C.val, worldDepth w ≤ 2) : ¬ Trigger C.val := by
  rintro ⟨w,hw,_,u,hu,hp,_⟩
  have lt := worldDepth_lt_of_accessible hu
  have lo := lower u (C.time_subset hw u hu) hp
  have hi := cap w hw
  omega

/-- Every tuple in a depth-three good cone has a trigger-free strict past. -/
theorem cone_pasts_no_trigger {M : Mdl} {d : W} (hd : d ∈ M.history.val)
    (place : d.place = 2) (after : AfterProposal σ d) (depth : worldDepth d ≤ 3) :
    ∀ w ∈ cone d, ¬ Trigger w.time := by
  apply no_trigger_pasts_of_depth (coneHist M.history d hd)
  · intro u hu hp
    obtain ⟨s,hs,_⟩ := after u hu (hp.trans place.symm)
    have lo := worldDepth_pos s
    have lt := worldDepth_lt_of_accessible hs
    omega
  · intro w hw
    rcases mem_cone.mp hw with rfl | before
    · exact depth
    · have lt := worldDepth_lt_of_accessible before
      omega

/-- At depth two the whole good cone is trigger-free. -/
theorem cone_no_trigger {M : Mdl} {d : W} (hd : d ∈ M.history.val)
    (place : d.place = 2) (after : AfterProposal σ d) (depth : worldDepth d ≤ 2) :
    ¬ Trigger (cone d) := by
  apply no_trigger_of_depth (coneHist M.history d hd)
  · intro u hu hp
    obtain ⟨s,hs,_⟩ := after u hu (hp.trans place.symm)
    have lo := worldDepth_pos s
    have lt := worldDepth_lt_of_accessible hs
    omega
  · intro w hw
    rcases mem_cone.mp hw with rfl | before
    · exact depth
    · have lt := worldDepth_lt_of_accessible before
      omega

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.invariant' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invariant

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.stable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stable

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.tickInvariant' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tickInvariant

end ModalDistribution.LowerBound.InvariantHistoryOptimality
