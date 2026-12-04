import ModalDistribution.LowerBound.ConstantTotal.DoubleTripleSeedConstruction
import ModalDistribution.LowerBound.SeedCompiler.SeedFamilySafety
import ModalDistribution.LowerBound.ExposureCorrelation.FiniteEnvironmentCertificate
import ModalDistribution.LowerBound.ConstantTotal.PayloadEnumerationObstruction

/-! # A finite safety evaluator for the canonical infinite rich seed family

Every tuple of a rich seed records that seed's payload in its event arguments.
A payload absent from the arguments of a finite query history therefore gives
a disjoint seed. Its graft sequentiality profile depends only on the template's
authors, not on the absent payload. One fresh payload consequently suffices to
test every absent payload. The ambient learner and payload type is unchanged.
-/

namespace ModalDistribution.LowerBound.RichSeedFamilySafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.Stable.Construction (mem_append append_subset)
open SeedReady.Fast.Witness (mem_parallel parallel_subset)
open PayloadEnumerationObstruction (eventValues historyValues)
open scoped Formula PreHistory

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

structure Template (P V : Type) where
  participants : List P
  proposer : P
  deliverer : P
  learner : V

variable {P V : Type} [DecidableEq P]

def Template.history (t : Template P V) (v : V) : Hist P V :=
  DoubleTripleSeedConstruction.history t.participants t.proposer t.deliverer t.learner v

def Template.root (t : Template P V) (v : V) : W P V :=
  DoubleTripleSeedConstruction.delivery t.participants t.proposer t.deliverer t.learner v

theorem root_member (t : Template P V) (v : V) : t.root v ∈ (t.history v).val :=
  DoubleTripleSeedConstruction.delivery_mem ..

theorem root_label (t : Template P V) (v : V) :
    (t.root v).event = .some ⟨.deliverSlow,[t.learner,v]⟩ := rfl

theorem cone_eq (t : Template P V) (v : V) :
    coneHist (t.history v) (t.root v) (root_member t v) = t.history v := by
  apply History.ext
  rfl

theorem only_delivery (t : Template P V) (v : V) {w : W P V}
    (member : w ∈ (t.history v).val) {a u : V}
    (label : w.event = .some ⟨.deliverSlow,[a,u]⟩) :
    w = t.root v ∧ t.learner = a ∧ v = u :=
  DoubleTripleSeedConstruction.only_delivery t.participants t.proposer t.deliverer t.learner v member label

theorem payload_marked (t : Template P V) (v : V) {w : W P V}
    (member : w ∈ (t.history v).val) : v ∈ eventValues w := by
  rcases mem_append.mp member with rfl | old
  · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | initial
    · exact List.mem_singleton.mpr rfl
    · rcases (DoubleTripleSeedConstruction.initial_ok t.participants t.proposer t.deliverer v initial).2 with
        proposal | vote
      · unfold eventValues
        rw [proposal]
        exact List.mem_singleton.mpr rfl
      · unfold eventValues
        rw [vote]
        exact List.mem_singleton.mpr rfl

omit [DecidableEq P] in
theorem values_member {H : Hist P V} {w : W P V}
    (member : w ∈ H.val) {v : V} (argument : v ∈ eventValues w) : v ∈ historyValues H :=
  List.mem_flatMap.mpr ⟨w,mem_toList.mpr member,argument⟩

theorem fresh_disjoint (t : Template P V) (H : Hist P V) {v : V}
    (fresh : v ∉ historyValues H) : ∀ w ∈ H.val, w ∉ (t.history v).val :=
  fun _ member candidate => fresh (values_member member (payload_marked t v candidate))

theorem author_iff (t : Template P V) (receiver : t.deliverer ∈ t.participants)
    (v : V) (p : P) :
    (∃ w ∈ (t.history v).val, w.place = p) ↔ p ∈ t.participants := by
  constructor
  · rintro ⟨w,member,author⟩
    rcases mem_append.mp member with rfl | old
    · exact author ▸ receiver
    · exact author ▸ DoubleTripleSeedConstruction.attestation_author
        t.participants t.proposer t.deliverer v old
  · intro member
    exact ⟨DoubleTripleSeedConstruction.ack t.participants t.proposer t.deliverer v p,
      append_subset _ _ _ _ (DoubleTripleSeedConstruction.ack_mem
        t.participants t.proposer t.deliverer v member),rfl⟩

omit [DecidableEq P] in
theorem sequential_union_disjoint (H C : Hist P V)
    (disjoint : ∀ w ∈ H.val, w ∉ C.val) (sequentialC : ∀ p, isSequential p C.val) (p : P) :
    isSequential p (unionHist H C).val ↔
      isSequential p H.val ∧
      (∀ w ∈ H.val, w.place = p → ∀ z ∈ C.val, z.place ≠ p) := by
  constructor
  · intro sequential
    refine ⟨isSequential_of_events_in (fun w member _ => mem_unionHist.mpr (Or.inl member)) sequential,?_⟩
    intro w member author z candidate same
    rcases sequential w z (mem_unionHist.mpr (Or.inl member))
      (mem_unionHist.mpr (Or.inr candidate)) author same with before | after | equal
    · exact disjoint w member (C.time_subset candidate w before)
    · exact disjoint z (H.time_subset member z after) candidate
    · exact disjoint z (equal ▸ member) candidate
  · rintro ⟨sequentialH,cross⟩ w z memberW memberZ authorW authorZ
    rcases mem_unionHist.mp memberW with leftW | rightW
    · rcases mem_unionHist.mp memberZ with leftZ | rightZ
      · exact sequentialH w z leftW leftZ authorW authorZ
      · exact (cross w leftW authorW z rightZ authorZ).elim
    · rcases mem_unionHist.mp memberZ with leftZ | rightZ
      · exact (cross z leftZ authorZ w rightW authorW).elim
      · exact sequentialC p w z rightW rightZ authorW authorZ

theorem fresh_profile (t : Template P V) (receiver : t.deliverer ∈ t.participants)
    (H : Hist P V) {u v : V} (freshU : u ∉ historyValues H) (freshV : v ∉ historyValues H)
    (p : P) :
    isSequential p (unionHist H (t.history u)).val ↔
      isSequential p (unionHist H (t.history v)).val := by
  rw [sequential_union_disjoint H (t.history u) (fresh_disjoint t H freshU)
    (fun p => DoubleTripleSeedConstruction.sequential t.participants t.proposer t.deliverer t.learner u p),
    sequential_union_disjoint H (t.history v) (fresh_disjoint t H freshV)
      (fun p => DoubleTripleSeedConstruction.sequential t.participants t.proposer t.deliverer t.learner v p)]
  apply and_congr_right
  intro _
  constructor
  · intro cross w member author z candidate same
    have active := (author_iff t receiver v p).mp ⟨z,candidate,same⟩
    obtain ⟨other,inside,otherAuthor⟩ := (author_iff t receiver u p).mpr active
    exact cross w member author other inside otherAuthor
  · intro cross w member author z candidate same
    have active := (author_iff t receiver u p).mp ⟨z,candidate,same⟩
    obtain ⟨other,inside,otherAuthor⟩ := (author_iff t receiver v p).mpr active
    exact cross w member author other inside otherAuthor

def family (templates : List (Template P V)) : SeedFamily P V :=
  SeedFamily.ofHistories (fun i : {t : Template P V // t ∈ templates} × V => i.1.val.history i.2)

theorem family_member (templates : List (Template P V)) (w : W P V) :
    (family templates).member w ↔ ∃ t ∈ templates, ∃ v, w ∈ (t.history v).val := by
  constructor
  · rintro ⟨⟨⟨t,listed⟩,v⟩,member⟩
    exact ⟨t,listed,v,member⟩
  · rintro ⟨t,listed,v,member⟩
    exact ⟨(⟨t,listed⟩,v),member⟩

variable [Nonempty P]

def RootSafe (T : Topology (signature V) P) (B : V → Nat) (H : Hist P V)
    (query : V) (t : Template P V) (payload : V) : Prop :=
  Environment B T κTop 0 (PaddedEcho.run T κTop ∅ (unionHist H (t.history payload))) → query = payload

theorem safe_iff_roots (templates : List (Template P V))
    (T : Topology (signature V) P) (B : V → Nat) (H : Hist P V) (a query : V) :
    SeedFamilySafety.Safe (family templates) H T κTop B a query ↔
      ∀ t ∈ templates, ∀ payload, RootSafe T B H query t payload := by
  constructor
  · intro safe t listed payload valid
    have member : (family templates).member (t.root payload) :=
      (family_member templates _).mpr ⟨t,listed,payload,root_member t payload⟩
    have safeRoot := safe (t.root payload) member t.learner payload (root_label t payload)
    have same : (family templates).cone (t.root payload) member = t.history payload :=
      ((family templates).cone_eq member (t.history payload) (root_member t payload)).trans (cone_eq t payload)
    rw [same] at safeRoot
    exact safeRoot valid (fun _ => correlated_of_top
      (PaddedEcho.run_corr ..) _ _ _)
  · intro each d member b payload label
    dsimp only
    intro valid _
    obtain ⟨t,listed,v,present⟩ := (family_member templates d).mp member
    obtain ⟨rfl,rfl,rfl⟩ := only_delivery t v present label
    have same : (family templates).cone (t.root v) member = t.history v :=
      ((family templates).cone_eq member (t.history v) (root_member t v)).trans (cone_eq t v)
    rw [same] at valid
    exact each t listed v valid

def testValues (H : Hist P V) (query fresh : V) : List V :=
  query :: fresh :: historyValues H

theorem fresh_environment_iff
    (T : Topology (signature V) P) (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (t : Template P V) (receiver : t.deliverer ∈ t.participants) (H : Hist P V)
    {u v : V} (freshU : u ∉ historyValues H) (freshV : v ∉ historyValues H) :
    Environment B T κTop 0 (PaddedEcho.run T κTop ∅ (unionHist H (t.history u))) ↔
      Environment B T κTop 0 (PaddedEcho.run T κTop ∅ (unionHist H (t.history v))) :=
  ExposureProfileEnvironment.environment_iff_same_sequential
    (by intro _ _ _ _; rfl) stable rfl (PaddedEcho.run_corr ..)
    rfl (PaddedEcho.run_corr ..) (fresh_profile t receiver H freshU freshV)

/-- The payloads written in the query history, the queried value, and one
fresh value decide safety against every member of the infinite seed family. -/
theorem safe_iff_finite (templates : List (Template P V))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (T : Topology (signature V) P) (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (H : Hist P V) (a query fresh : V) (absent : fresh ∉ historyValues H) (different : query ≠ fresh) :
    SeedFamilySafety.Safe (family templates) H T κTop B a query ↔
      ∀ t ∈ templates, ∀ u ∈ testValues H query fresh, RootSafe T B H query t u := by
  classical
  rw [safe_iff_roots]
  constructor
  · exact fun each t listed u _ => each t listed u
  · intro finite t listed u valid
    by_cases selected : u ∈ testValues H query fresh
    · exact finite t listed u selected valid
    · have freshU : u ∉ historyValues H := by
        intro member
        exact selected (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
      have freshListed : fresh ∈ testValues H query fresh :=
        List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have validFresh := (fresh_environment_iff T B stable t (receivers t listed) H freshU absent).mp valid
      exact (different (finite t listed fresh freshListed validFresh)).elim

variable [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- Actual seed membership is decidable without enumerating the payload type. -/
def memberCheck (templates : List (Template P V)) (w : W P V) : Bool :=
  templates.any fun t => (eventValues w).any fun v => decide (w ∈ (t.history v).val.toList)

omit [Nonempty P] in
theorem memberCheck_spec (templates : List (Template P V)) (w : W P V) :
    memberCheck templates w = true ↔ (family templates).member w := by
  simp only [memberCheck,List.any_eq_true,decide_eq_true_eq,mem_toList,family_member]
  constructor
  · rintro ⟨t,listed,v,_,member⟩
    exact ⟨t,listed,v,member⟩
  · rintro ⟨t,listed,v,member⟩
    exact ⟨t,listed,v,payload_marked t v member,member⟩

def rootCheck (data : FiniteEnvironmentCertificate.Data P) (participants : List P)
    (H : Hist P V) (query : V) (t : Template P V) (payload : V) : Bool :=
  if query = payload then true else !(data.check participants (unionHist H (t.history payload)))

def safeCheck (templates : List (Template P V))
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P)
    (H : Hist P V) (query fresh : V) : Bool :=
  templates.all fun t => (testValues H query fresh).all fun payload =>
    rootCheck data participants H query t payload

theorem rootCheck_spec (data : FiniteEnvironmentCertificate.Data P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (T : Topology (signature V) P) (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (specified : data.Spec participants T κTop B)
    (H : Hist P V) (query : V) (t : Template P V) (payload : V) :
    rootCheck data participants H query t payload = true ↔ RootSafe T B H query t payload := by
  have valid : data.check participants (unionHist H (t.history payload)) = true ↔
      Environment B T κTop 0 (PaddedEcho.run T κTop ∅ (unionHist H (t.history payload))) :=
    FiniteEnvironmentCertificate.check_spec data participants allP T κTop B
    (by intro _ _ _ _; rfl) stable specified
    (PaddedEcho.run T κTop ∅ (unionHist H (t.history payload))) rfl (PaddedEcho.run_corr ..)
  by_cases equal : query = payload
  · simp [rootCheck,RootSafe,equal]
  · simp only [rootCheck,if_neg equal]
    cases checked : data.check participants (unionHist H (t.history payload)) with
    | false =>
      constructor
      · intro _ admitted
        have yes := valid.mpr admitted
        rw [checked] at yes
        cases yes
      · intro _
        rfl
    | true =>
      constructor
      · intro impossible
        cases impossible
      · intro safe
        exact (equal (safe (valid.mp checked))).elim

/-- This executable evaluator is exact for the original environment and the
infinite family. Its input has no finite list covering the payload type. -/
theorem safeCheck_spec (templates : List (Template P V))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (T : Topology (signature V) P) (B : V → Nat) (stable : LocalEnvStable T κTop B)
    (specified : data.Spec participants T κTop B)
    (H : Hist P V) (a query fresh : V) (absent : fresh ∉ historyValues H) (different : query ≠ fresh) :
    safeCheck templates data participants H query fresh = true ↔
      SeedFamilySafety.Safe (family templates) H T κTop B a query := by
  simp only [safeCheck,List.all_eq_true,
    rootCheck_spec data participants allP T B stable specified]
  exact (safe_iff_finite templates receivers T B stable H a query fresh absent different).symm

omit [DecidableEq P] [Nonempty P] [DecidableEq V] in
/-- The tested list has one entry for each written argument, plus two entries. -/
theorem testValues_length (H : Hist P V) (query fresh : V) :
    (testValues H query fresh).length = (historyValues H).length + 2 := by
  simp only [testValues,List.length_cons]
  rfl

namespace NatPayload

def maximum : List Nat → Nat
  | [] => 0
  | x :: rest => max x (maximum rest)

theorem le_maximum {xs : List Nat} {x : Nat} (member : x ∈ xs) : x ≤ maximum xs := by
  induction xs with
  | nil => cases member
  | cons y rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih member) (Nat.le_max_right ..)

def fresh (H : Hist P Nat) (query : Nat) : Nat := maximum (query :: historyValues H) + 1

omit [DecidableEq P] [Nonempty P] in
theorem fresh_absent (H : Hist P Nat) (query : Nat) : fresh H query ∉ historyValues H := by
  intro member
  have bound := le_maximum (List.mem_cons_of_mem query member)
  unfold fresh at bound
  omega

omit [DecidableEq P] [Nonempty P] in
theorem fresh_different (H : Hist P Nat) (query : Nat) : query ≠ fresh H query := by
  intro equal
  have initial : query ∈ query :: historyValues H := List.mem_cons_self
  have bound := le_maximum initial
  unfold fresh at equal
  omega

def check (templates : List (Template P Nat))
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P)
    (H : Hist P Nat) (query : Nat) : Bool :=
  safeCheck templates data participants H query (fresh H query)

theorem check_spec (templates : List (Template P Nat))
    (receivers : ∀ t ∈ templates, t.deliverer ∈ t.participants)
    (data : FiniteEnvironmentCertificate.Data P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (T : Topology (signature Nat) P) (B : Nat → Nat) (stable : LocalEnvStable T κTop B)
    (specified : data.Spec participants T κTop B)
    (H : Hist P Nat) (a query : Nat) :
    check templates data participants H query = true ↔
      SeedFamilySafety.Safe (family templates) H T κTop B a query :=
  safeCheck_spec templates receivers data participants allP T B stable specified H a query (fresh H query)
    (fresh_absent H query) (fresh_different H query)

end NatPayload

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilySafety.safeCheck_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safeCheck_spec

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilySafety.NatPayload.check_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NatPayload.check_spec

end ModalDistribution.LowerBound.RichSeedFamilySafety
