import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyRules
import ModalDistribution.LowerBound.ConstantTotal.RichSeedFiniteSlices

/-! # One fast protocol for every payload of an infinite ambient type

Each finite execution is compared with a finite rich-seed slice over its
actual arguments and one unused payload. Completion schedules only the
actual argument pool and protected learner names. Its support theorem keeps
the additional guard payload unused, so the same finite slice remains exact
throughout ordinary and hiding completion.
-/

namespace ModalDistribution.LowerBound.RichSeedFamilyFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedProjection ExposureSeedExtension
open RichSeedFamilySafety (Template family)
open RichSeedFiniteSlices (finiteHistory Eligible)
open GuardedLearnerFast.ValuePool (ArgumentsIn arguments arguments_cover)
open PayloadEnumerationObstruction (eventValues historyValues)
open SeedClass.Fast.Completion (Fair)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

abbrev T (L : Semifilter P) : Topology (signature V) P := fun _ => L

omit [Nonempty P] [DecidableEq P] in
theorem eventValues_covered {H : Hist P V} {values : List V}
    (bounded : ArgumentsIn H values) {w : W P V} (member : w ∈ H.val)
    {v : V} (argument : v ∈ eventValues w) : v ∈ values := by
  unfold eventValues at argument
  cases label : w.event with
  | none => rw [label] at argument; exact (List.not_mem_nil argument).elim
  | some E => rw [label] at argument; exact bounded w member E label v argument

omit [Nonempty P] [DecidableEq P] in
theorem historyValues_covered {H : Hist P V} {values : List V}
    (bounded : ArgumentsIn H values) {v : V} (member : v ∈ historyValues H) : v ∈ values := by
  obtain ⟨w,present,argument⟩ := List.mem_flatMap.mp member
  exact eventValues_covered bounded (mem_toList.mp present) argument

theorem slice_rules
    (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (learners : Set V) (anchor : V) (H : Hist P V)
    (values : List V) (fresh : V) (absent : fresh ∉ values)
    (bounded : ArgumentsIn H values) :
    Rules templates (T L) B learners anchor H ↔
      SeedReady.Fast.Rules (finiteHistory templates (fresh :: values)) (T L) κTop B learners
        anchor (SeedReady.freshTag (finiteHistory templates (fresh :: values))) H := by
  have hasValue : ∃ v, v ∈ fresh :: values := ⟨fresh,List.mem_cons_self ..⟩
  rw [RichSeedFiniteSlices.tag_eq_two L templates eligible hasTemplate _ hasValue]
  apply rules_iff_finite templates _ H (T L) B learners anchor
    (RichSeedFiniteSlices.depth_eq_three L templates eligible hasTemplate _ hasValue)
  · intro w member
    exact (RichSeedFiniteSlices.member_iff templates (fresh :: values) w
      (fun _ argument => List.mem_cons_of_mem fresh (eventValues_covered bounded member argument))).symm
  · intro w member v label
    have value : v ∈ values := bounded w member _ label v (by simp [SeedReady.Fast.echoAtom])
    have pastArgs : ArgumentsIn ⟨w.time,H.time_hered member⟩ values :=
      bounded.sub (H.time_subset member)
    apply RichSeedFiniteSlices.safe_iff_finiteHistory templates
      (fun t listed => (eligible t listed).2.2.1) (T L) B stable _ anchor v fresh _
    · exact fun present => absent (historyValues_covered pastArgs present)
    · exact fun same => absent (same ▸ value)
    · intro u selected
      rcases List.mem_cons.mp selected with rfl | rest
      · exact List.mem_cons_of_mem fresh value
      · rcases List.mem_cons.mp rest with rfl | argument
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem fresh (historyValues_covered pastArgs argument)

variable [DecidableEq (W P V)]

theorem complete
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    (M : Model (signature V) P)
    (rules : Rules templates (T L) B (fun a => a ∈ learners) anchor M.history)
    (valid : Environment B (T L) κTop 0 M)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      Rules templates (T L) B (fun a => a ∈ learners) anchor N.history ∧
      Fair learners N ∧ Environment B (T L) κTop 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩ := by
  let values := learners ++ arguments M.history
  let selected := fresh values :: values
  let F := finiteHistory templates selected
  have shape := RichSeedFiniteSlices.shaped L templates eligible selected
  have clean := RichSeedFiniteSlices.clean templates selected
  have input := DoubleTripleSeedSafety.seed_input L F shape
  have names : ∀ a ∈ learners, a ∈ values := fun _ member => List.mem_append.mpr (Or.inl member)
  have oldArgs : ArgumentsIn M.history values :=
    (arguments_cover M.history).mono (fun _ member => List.mem_append.mpr (Or.inr member))
  have run := (slice_rules L templates eligible hasTemplate B stable
    (fun a => a ∈ learners) anchor M.history values (fresh values) (fresh_spec values) oldArgs).mp rules
  have checks := DoubleTripleSeedSafety.checks L triple B F shape participants values learners
  obtain ⟨N,next,fair,env,top,corr,marks,sub,control,bounded⟩ :=
    SeedReady.Fast.ValuePool.complete F (T L) κTop B participants allP values learners anchor
      (by intro _ _ _ _; rfl) stable (by intro _ _ _ _; trivial) checks clean input
      M run valid names oldArgs Live sequential
  have global := (slice_rules L templates eligible hasTemplate B stable
    (fun a => a ∈ learners) anchor N.history values (fresh values) (fresh_spec values) bounded).mpr next
  exact ⟨N,global,fair,env,top,corr,marks,sub,control⟩

theorem complete_hidden
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    (M : Model (signature V) P)
    (rules : Rules templates (T L) B (fun a => a ∈ learners) anchor M.history)
    (valid : Environment B (T L) κTop 0 M)
    (Live : Set P) (Vis : Set (W P V))
    (sequential : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ w ∈ M.history.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ M.history.val, w.place ∈ Live → w ∈ Vis) :
    ∃ N : Model (signature V) P,
      Rules templates (T L) B (fun a => a ∈ learners) anchor N.history ∧
      Fair learners N ∧ Environment B (T L) κTop 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  let values := learners ++ arguments M.history
  let selected := fresh values :: values
  let F := finiteHistory templates selected
  have shape := RichSeedFiniteSlices.shaped L templates eligible selected
  have clean := RichSeedFiniteSlices.clean templates selected
  have input := DoubleTripleSeedSafety.seed_input L F shape
  have names : ∀ a ∈ learners, a ∈ values := fun _ member => List.mem_append.mpr (Or.inl member)
  have oldArgs : ArgumentsIn M.history values :=
    (arguments_cover M.history).mono (fun _ member => List.mem_append.mpr (Or.inr member))
  have run := (slice_rules L templates eligible hasTemplate B stable
    (fun a => a ∈ learners) anchor M.history values (fresh values) (fresh_spec values) oldArgs).mp rules
  have checks := DoubleTripleSeedSafety.checks L triple B F shape participants values learners
  obtain ⟨N,next,fair,env,top,corr,marks,sub,control,bounded⟩ :=
    SeedReady.Fast.ValuePool.complete_hidden F (T L) κTop B participants allP values learners anchor
      (by intro _ _ _ _; rfl) stable (by intro _ _ _ _; trivial) checks clean input
      M run valid names oldArgs Live Vis sequential down visible
  have global := (slice_rules L templates eligible hasTemplate B stable
    (fun a => a ∈ learners) anchor N.history values (fresh values) (fresh_spec values) bounded).mpr next
  exact ⟨N,global,fair,env,top,corr,marks,sub,control⟩

omit [DecidableEq (W P V)] in
theorem agreement
    (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : Set V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    {M : Model (signature V) P}
    (rules : Rules templates (T L) B learners anchor M.history)
    (valid : Environment B (T L) κTop 0 M)
    {a b v u : V} (left : Occurs M ((symbols 0).toBase.deliver a v))
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u := by
  let values := arguments M.history
  let selected := fresh values :: values
  let F := finiteHistory templates selected
  have shape := RichSeedFiniteSlices.shaped L templates eligible selected
  have clean := RichSeedFiniteSlices.clean templates selected
  have early := DoubleTripleSeedSafety.seed_agreement L B F shape
  have run := (slice_rules L templates eligible hasTemplate B stable learners anchor
    M.history values (fresh values) (fresh_spec values) (arguments_cover M.history)).mp rules
  exact SeedReady.Fast.agreement (SeedReady.Fast.freshTag_spec clean) early
    (by intro _ _ _ _; rfl) stable participants allP (by intro _ _ _ _; trivial)
    run valid left right

omit [DecidableEq (W P V)] in
theorem fast_rule
    {templates : List (Template P V)} {H : Hist P V}
    {T₀ : Topology (signature V) P} {B : V → Nat} {learners : Set V} {anchor : V}
    (rules : Rules templates T₀ B learners anchor H)
    {w : W P V} (member : w ∈ H.val) {a v : V}
    (label : w.event = .some ⟨.deliverFast,[a,v]⟩) :
    a ∈ learners ∧ HubFast.CanFast w.time v := by
  cases rules w member _ label with
  | seed old =>
    obtain ⟨t,_,u,present⟩ := (RichSeedFamilySafety.family_member templates w).mp old
    exact ((DoubleTripleSeedConstruction.clean t.participants t.proposer t.deliverer
      t.learner u w present).2 a v label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo u echo _ _ _ _ => cases label.symm.trans echo
  | ready u ready _ _ => cases label.symm.trans ready
  | slow b u slow _ _ _ => cases label.symm.trans slow
  | fast b u fast learner guard =>
    have equal : a = b ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans fast))
      simp at hs
      exact hs
    obtain ⟨rfl,rfl⟩ := equal
    exact ⟨learner,guard⟩
  | startup startup _ => cases label.symm.trans startup

omit [DecidableEq (W P V)] in
theorem fast_agreement
    (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : Set V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    {M : Model (signature V) P}
    (rules : Rules templates (T L) B learners anchor M.history)
    (valid : Environment B (T L) κTop 0 M)
    {a b v u : V} (left : Occurs M ((symbols 0).deliverFast a v))
    (right : Occurs M ((symbols 0).deliver b u)) : v = u := by
  let values := arguments M.history
  let selected := fresh values :: values
  let F := finiteHistory templates selected
  have clean := RichSeedFiniteSlices.clean templates selected
  have run := (slice_rules L templates eligible hasTemplate B stable learners anchor
    M.history values (fresh values) (fresh_spec values) (arguments_cover M.history)).mp rules
  exact SeedReady.Fast.fast_agreement clean (SeedReady.Fast.freshTag_spec clean)
    (by intro _ _ _ _; rfl) stable participants allP (by intro _ _ _ _; trivial)
    run valid left right

def protocol
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values) :
    Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => Rules templates (T L) B (fun a => a ∈ learners) anchor M.history
  env := Environment B (T L) κTop 0
  fair := Fair learners
  fair_sequential := by
    intro M fair p live
    exact thyLive_liveSeq fair.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) live
  fair_observes := by
    intro M fair p live w hw A label liveW
    have knowledge := thyLive_knowledgeDiamond fair.1 [] (.ofEvent A) (.event A)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have known : ⟪finalWorld M p⟫ ⊨[M]
        ⤒ᶠ (♢ᶠ↓[[]] ((symbols 0).toBase.live ∧ᶠ .ofEvent A)) := by
      apply (Sat.atEnd ..).mpr
      exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w liveW (ofEvent_iff.mpr ⟨label,hw⟩)⟩
    obtain ⟨e,he,author,seen⟩ := (Sat.sometime ..).mp (knowledge known live)
    exact ⟨e,he,author,observedAt_iff.mpr seen⟩
  local_closure := by
    intro M all w hw A label
    obtain ⟨N,run,_,_,mem⟩ := all w hw A label
    exact run w mem A label
  propose_free := by
    intro M N run _ _ w v label added t ht A lab
    rcases (added t).mp ht with old | rfl
    · exact run t old A lab
    · exact .proposal v label
  fair_completion := complete L triple templates eligible hasTemplate B stable participants allP
    learners anchor fresh fresh_spec

theorem protocol_correct
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values) :
    HBB4.Local.CorrectOn
      (protocol L triple templates eligible hasTemplate B stable participants allP
        learners anchor fresh fresh_spec) (fun a => a ∈ learners) := by
  refine ⟨?_,?_,?_⟩
  · intro M run env _ _ _ _ _ left right
    exact agreement L templates eligible hasTemplate B stable participants allP
      (fun a => a ∈ learners) anchor fresh fresh_spec run env left right
  · intro M _ _ fair b v member quorum unique seen
    exact fair.2.1 b member v ⟨quorum,unique,seen⟩
  · intro M _ _ fair a b v member edge quorum delivery
    exact fair.2.2.1 a b v member edge quorum delivery

theorem protocol_hiding
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values) :
    (protocol L triple templates eligible hasTemplate B stable participants allP
      learners anchor fresh fresh_spec).HidingCompletion :=
  complete_hidden L triple templates eligible hasTemplate B stable participants allP
    learners anchor fresh fresh_spec

theorem protocol_preserves_seed
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    {t : Template P V} (listed : t ∈ templates) (v : V) :
    SeedPermissions (protocol L triple templates eligible hasTemplate B stable participants allP
      learners anchor fresh fresh_spec) (T L) κTop (t.history v) := by
  intro w member A _
  exact ⟨PaddedEcho.run (T L) κTop ∅ (t.history v),
    seed_execution templates (T L) B (fun a => a ∈ learners) anchor listed v,
    rfl,PaddedEcho.run_corr ..,member⟩

theorem protocol_fastGuarantees
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0)
      (protocol L triple templates eligible hasTemplate B stable participants allP
        learners anchor fresh fresh_spec) (fun a => a ∈ learners) := by
  constructor
  · intro M rules w hw a v hv
    obtain ⟨label,member⟩ := ofEvent_iff.mp hv
    exact (HubFast.fast_permission_iff hw v).mp (fast_rule rules member label).2
  · intro M rules valid a b v u _ _ left right
    exact fast_agreement L templates eligible hasTemplate B stable participants allP
      (fun a => a ∈ learners) anchor fresh fresh_spec rules valid left right
  · intro M _ _ fair a b v member _ _ quorum delivery p live
    exact fair.2.2.2.1 a b v member quorum delivery p live
  · intro M fair p live t ht author a member v guard
    exact fair.2.2.2.2.1 p live t ht author a member v guard
  · intro M _ fair allLive unique a member v proposed p
    exact fair.2.2.2.2.2 allLive unique a member v proposed p

/- The protocol statements retain the original environment and liveness. -/
/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_correct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct
/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_hiding' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_hiding
/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_fastGuarantees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_fastGuarantees

end ModalDistribution.LowerBound.RichSeedFamilyFast
