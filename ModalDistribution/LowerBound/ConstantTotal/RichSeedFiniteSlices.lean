import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilySafety

/-! # Exact finite slices of the canonical rich family

The finite histories in this file retain the original ambient learner and
payload sort. Enlarging the selected payload list changes neither the fixed
late tag nor the fixed depth bound. A slice covering all arguments of a query
history and one unused payload computes the infinite family's exact guard.
-/

namespace ModalDistribution.LowerBound.RichSeedFiniteSlices

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.Stable.Construction (mem_append append_subset)
open SeedReady.Fast.Witness (mem_parallel)
open RichSeedFamilySafety
open PayloadEnumerationObstruction (eventValues historyValues)
open scoped Formula PreHistory

variable {P V : Type} [DecidableEq P]

def unions : List (Hist P V) → Hist P V
  | [] => emptyHist
  | H :: rest => unionHist H (unions rest)

omit [DecidableEq P] in
theorem mem_unions (histories : List (Hist P V)) (w : W P V) :
    w ∈ (unions histories).val ↔ ∃ H ∈ histories, w ∈ H.val := by
  induction histories with
  | nil => simp only [unions,mem_emptyHist,List.not_mem_nil,false_and,exists_false]
  | cons H rest ih =>
    simp only [unions,mem_unionHist,ih,List.mem_cons]
    constructor
    · rintro (member | ⟨J,listed,member⟩)
      · exact ⟨H,Or.inl rfl,member⟩
      · exact ⟨J,Or.inr listed,member⟩
    · rintro ⟨J,equal | listed,member⟩
      · exact Or.inl (equal ▸ member)
      · exact Or.inr ⟨J,listed,member⟩

def finiteHistory (templates : List (Template P V)) (values : List V) : Hist P V :=
  unions (templates.flatMap fun t => values.map t.history)

theorem finiteHistory_member (templates : List (Template P V)) (values : List V) (w : W P V) :
    w ∈ (finiteHistory templates values).val ↔
      ∃ t ∈ templates, ∃ v ∈ values, w ∈ (t.history v).val := by
  simp only [finiteHistory,mem_unions,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨H,⟨t,listed,v,selected,rfl⟩,member⟩
    exact ⟨t,listed,v,selected,member⟩
  · rintro ⟨t,listed,v,selected,member⟩
    exact ⟨t.history v,⟨t,listed,v,selected,rfl⟩,member⟩

theorem finiteHistory_within (templates : List (Template P V)) (values : List V)
    {w : W P V} (member : w ∈ (finiteHistory templates values).val) :
    (family templates).member w := by
  obtain ⟨t,listed,v,_,present⟩ := (finiteHistory_member templates values w).mp member
  exact (family_member templates w).mpr ⟨t,listed,v,present⟩

theorem finiteHistory_mono (templates : List (Template P V)) {values more : List V}
    (subset : ∀ v ∈ values, v ∈ more) :
    (finiteHistory templates values).val ⊆ (finiteHistory templates more).val := by
  intro w member
  obtain ⟨t,listed,v,selected,present⟩ := (finiteHistory_member templates values w).mp member
  exact (finiteHistory_member templates more w).mpr ⟨t,listed,v,subset v selected,present⟩

/-- A tuple whose arguments belong to the selected pool has exactly the same
seed permission in the finite slice and the infinite family. -/
theorem member_iff (templates : List (Template P V)) (values : List V) (w : W P V)
    (arguments : ∀ v ∈ eventValues w, v ∈ values) :
    w ∈ (finiteHistory templates values).val ↔ (family templates).member w := by
  constructor
  · exact finiteHistory_within templates values
  · intro member
    obtain ⟨t,listed,v,present⟩ := (family_member templates w).mp member
    exact (finiteHistory_member templates values w).mpr
      ⟨t,listed,v,arguments v (payload_marked t v present),present⟩

def Eligible (L : Semifilter P) (t : Template P V) : Prop :=
  (fun p => p ∈ t.participants) ∈ L.quorums ∧
    t.proposer ∈ t.participants ∧ t.deliverer ∈ t.participants ∧ t.proposer ≠ t.deliverer

theorem shaped (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (values : List V) :
    DoubleTripleSeedSafety.Shaped L (finiteHistory templates values) := by
  intro w member a v label
  obtain ⟨t,listed,u,_,present⟩ := (finiteHistory_member templates values w).mp member
  exact DoubleTripleSeedConstruction.shaped L t.participants t.proposer t.deliverer t.learner u
    (eligible t listed).1 (eligible t listed).2.1 (eligible t listed).2.2.2 w present a v label

theorem clean (templates : List (Template P V)) (values : List V) :
    SeedReady.Fast.Clean (finiteHistory templates values) := by
  intro w member
  obtain ⟨t,_,u,_,present⟩ := (finiteHistory_member templates values w).mp member
  exact DoubleTripleSeedConstruction.clean t.participants t.proposer t.deliverer t.learner u w present

theorem unary (templates : List (Template P V)) (values : List V) :
    SeedReady.Startup.Unary (finiteHistory templates values) := by
  intro d member a v label s before u proposal
  obtain ⟨t,_,z,_,present⟩ := (finiteHistory_member templates values d).mp member
  exact DoubleTripleSeedConstruction.unary t.participants t.proposer t.deliverer t.learner z
    d present a v label s before u proposal

theorem template_depth_le_three (L : Semifilter P) (t : Template P V)
    (eligible : Eligible L t) (v : V) {w : W P V} (member : w ∈ (t.history v).val) :
    worldDepth w ≤ 3 := by
  have depth := DoubleTripleSeedConstruction.depth t.participants t.proposer t.deliverer t.learner v
    eligible.2.1 eligible.2.2.2
  rcases mem_append.mp member with rfl | before
  · exact Nat.le_of_eq depth
  · have accessible : w ≪ t.root v := before
    have strict := worldDepth_lt_of_accessible accessible
    change worldDepth (t.root v) = 3 at depth
    omega

omit [DecidableEq P] in
theorem seedDepth_le {ws : List (W P V)} {bound : Nat}
    (each : ∀ w ∈ ws, worldDepth w ≤ bound) : ExposureSeedExtension.seedDepth ws ≤ bound := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    exact Nat.max_le.mpr ⟨each w (List.mem_cons_self ..),
      ih (fun t ht => each t (List.mem_cons_of_mem w ht))⟩

theorem depth_eq_three (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (values : List V) (hasValue : ∃ v, v ∈ values) :
    ExposureSeedExtension.seedDepth (finiteHistory templates values).val.toList = 3 := by
  apply Nat.le_antisymm
  · apply seedDepth_le
    intro w member
    obtain ⟨t,listed,v,_,present⟩ :=
      (finiteHistory_member templates values w).mp (mem_toList.mp member)
    exact template_depth_le_three L t (eligible t listed) v present
  · obtain ⟨t,listed⟩ := hasTemplate
    obtain ⟨v,selected⟩ := hasValue
    have member : t.root v ∈ (finiteHistory templates values).val :=
      (finiteHistory_member templates values _).mpr ⟨t,listed,v,selected,root_member t v⟩
    have lower := ExposureSeedExtension.le_seedDepth (mem_toList.mpr member)
    have exactDepth := DoubleTripleSeedConstruction.depth t.participants t.proposer t.deliverer
      t.learner v (eligible t listed).2.1 (eligible t listed).2.2.2
    change worldDepth (t.root v) = 3 at exactDepth
    rwa [exactDepth] at lower

theorem voteIndex_le_one (t : Template P V) (v : V) {w : W P V}
    (member : w ∈ (t.history v).val) : SeedReady.voteIndex w ≤ 1 := by
  rcases mem_append.mp member with rfl | old
  · exact Nat.zero_le _
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | initial
    · exact Nat.le_refl _
    · rcases (DoubleTripleSeedConstruction.initial_ok t.participants t.proposer t.deliverer v initial).2
        with proposal | vote
      · unfold SeedReady.voteIndex
        rw [proposal]
        exact Nat.zero_le _
      · unfold SeedReady.voteIndex
        rw [vote]
        exact Nat.zero_le _

omit [DecidableEq P] in
theorem maxVote_le {ws : List (W P V)} {bound : Nat}
    (each : ∀ w ∈ ws, SeedReady.voteIndex w ≤ bound) : SeedReady.maxVote ws ≤ bound := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    exact Nat.max_le.mpr ⟨each w (List.mem_cons_self ..),
      ih (fun t ht => each t (List.mem_cons_of_mem w ht))⟩

theorem tag_eq_two (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (values : List V) (hasValue : ∃ v, v ∈ values) :
    SeedReady.freshTag (finiteHistory templates values) = 2 := by
  have upper : SeedReady.maxVote (finiteHistory templates values).val.toList ≤ 1 := by
    apply maxVote_le
    intro w member
    obtain ⟨t,_,v,_,present⟩ :=
      (finiteHistory_member templates values w).mp (mem_toList.mp member)
    exact voteIndex_le_one t v present
  obtain ⟨t,listed⟩ := hasTemplate
  obtain ⟨v,selected⟩ := hasValue
  let w := DoubleTripleSeedConstruction.ack t.participants t.proposer t.deliverer v t.proposer
  have present : w ∈ (t.history v).val := append_subset _ _ _ _
    (DoubleTripleSeedConstruction.ack_mem t.participants t.proposer t.deliverer v (eligible t listed).2.1)
  have member : w ∈ (finiteHistory templates values).val :=
    (finiteHistory_member templates values w).mpr ⟨t,listed,v,selected,present⟩
  have lower := SeedReady.voteIndex_le (mem_toList.mpr member)
  have index : SeedReady.voteIndex w = 1 := rfl
  rw [index] at lower
  unfold SeedReady.freshTag
  omega

variable [Nonempty P]

theorem finite_safe_iff_roots (templates : List (Template P V)) (values : List V)
    (T : Topology (signature V) P) (B : V → Nat) (H : Hist P V) (a query : V) :
    ExposureSeedSafety.Safe (finiteHistory templates values) H T κTop B a query ↔
      ∀ t ∈ templates, ∀ payload ∈ values, RootSafe T B H query t payload := by
  constructor
  · intro safe t listed payload selected valid
    have member : t.root payload ∈ (finiteHistory templates values).val :=
      (finiteHistory_member templates values _).mpr ⟨t,listed,payload,selected,root_member t payload⟩
    have same : coneHist (finiteHistory templates values) (t.root payload) member = t.history payload := by
      apply History.ext
      rfl
    have answer := safe (t.root payload) member t.learner payload (root_label t payload)
    rw [same] at answer
    exact answer valid (fun _ => correlated_of_top (PaddedEcho.run_corr ..) _ _ _)
  · intro each d member b payload label
    dsimp only
    intro valid _
    obtain ⟨t,listed,v,selected,present⟩ := (finiteHistory_member templates values d).mp member
    obtain ⟨rfl,rfl,rfl⟩ := only_delivery t v present label
    have same : coneHist (finiteHistory templates values) (t.root v) member = t.history v := by
      apply History.ext
      rfl
    rw [same] at valid
    exact each t listed v selected valid

/-- Exact finite-slice evaluation on the original ambient type and original
environment. Selected payloads may include values unused by the actual run. -/
theorem safe_iff_finiteHistory (templates : List (Template P V))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (T : Topology (signature V) P) (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (H : Hist P V) (a query fresh : V) (values : List V)
    (absent : fresh ∉ historyValues H) (different : query ≠ fresh)
    (selected : ∀ v ∈ testValues H query fresh, v ∈ values) :
    SeedFamilySafety.Safe (family templates) H T κTop B a query ↔
      ExposureSeedSafety.Safe (finiteHistory templates values) H T κTop B a query := by
  constructor
  · intro safe
    exact (SeedFamilySafety.safe_iff_slices (family templates) H T κTop B a query).mp safe
      (finiteHistory templates values) (fun _ member => finiteHistory_within templates values member)
  · intro safe
    apply (safe_iff_finite templates receivers T B stable H a query fresh absent different).mpr
    intro t listed v member
    exact (finite_safe_iff_roots templates values T B H a query).mp safe t listed v (selected v member)

/-- info: 'ModalDistribution.LowerBound.RichSeedFiniteSlices.safe_iff_finiteHistory' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safe_iff_finiteHistory

/-- info: 'ModalDistribution.LowerBound.RichSeedFiniteSlices.depth_eq_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_eq_three

end ModalDistribution.LowerBound.RichSeedFiniteSlices
