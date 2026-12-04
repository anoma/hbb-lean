import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationInactiveEnrichment
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationInactiveLearners
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureParameters

/-! # Direct depth-two seeds for initially unrelated protected learners

The added seeds have one proper proposal and one proper slow delivery. They
serve every quorum and designated deliverer of each supplied learner. Adding
them for learners with empty initial rows preserves the original finite
continuation checks and seed agreement.
-/

namespace ModalDistribution.LowerBound.InactiveLearnerSeeds

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_sequential_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open HonestExposureProvenance (EmptyRelated SeedInput)
open FiniteContinuationInactive
open scoped PreHistory

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

def proposal (p : P) (v : V) : W P V := (p,.some ⟨.propose,[v]⟩,PreHistory.empty)
def delivery (p q : P) (a v : V) : W P V :=
  (q,.some ⟨.deliverSlow,[a,v]⟩,(singleHist p (.some ⟨.propose,[v]⟩)).val)
def direct (p q : P) (a v : V) : Hist P V :=
  append (singleHist p (.some ⟨.propose,[v]⟩)) q (.some ⟨.deliverSlow,[a,v]⟩)

def unions : List (Hist P V) → Hist P V
  | [] => emptyHist
  | H :: rest => unionHist H (unions rest)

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

def seed (participants : List P) (values learners : List V) : Hist P V :=
  unions (participants.flatMap fun p => participants.flatMap fun q =>
    learners.flatMap fun a => values.map fun v => direct p q a v)

theorem mem_seed (participants : List P) (values learners : List V) (w : W P V) :
    w ∈ (seed participants values learners).val ↔
      ∃ p ∈ participants, ∃ q ∈ participants, ∃ a ∈ learners, ∃ v ∈ values,
        w = delivery p q a v ∨ w = proposal p v := by
  rw [seed,mem_unions]
  constructor
  · rintro ⟨H,listed,member⟩
    obtain ⟨p,hp,rest⟩ := List.mem_flatMap.mp listed
    obtain ⟨q,hq,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rest
    refine ⟨p,hp,q,hq,a,ha,v,hv,?_⟩
    rcases mem_append.mp member with equal | member
    · exact Or.inl equal
    · exact Or.inr (mem_singleHist.mp member)
  · rintro ⟨p,hp,q,hq,a,ha,v,hv,equal | equal⟩
    all_goals
      refine ⟨direct p q a v,List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr
        ⟨q,hq,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨v,hv,rfl⟩⟩⟩⟩,?_⟩
    · exact mem_append.mpr (Or.inl equal)
    · exact mem_append.mpr (Or.inr (mem_singleHist.mpr equal))

theorem slow (participants : List P) (values learners : List V)
    {d : W P V} (member : d ∈ (seed participants values learners).val)
    {a v : V} (label : d.event = .some ⟨.deliverSlow,[a,v]⟩) :
    a ∈ learners ∧ PaddedEcho.Proposed d.time v := by
  obtain ⟨p,_,q,_,b,hb,u,_,equal | equal⟩ := (mem_seed participants values learners d).mp member
  · subst d
    obtain ⟨rfl,rfl⟩ : b = a ∧ u = v := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj label)
      simp at hs
      exact hs
    exact ⟨hb,proposal p _,mem_singleHist.mpr rfl,rfl⟩
  · subst d
    cases label

variable [Nonempty P]

omit [Nonempty P] in
theorem target (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (t : TopologyDepth.Synthesis.Target T) (member : t.learner ∈ learners)
    (cap : Nat) (two : 2 ≤ cap) :
    SeedReady.SeedTarget (seed participants values learners) cap t := by
  obtain ⟨p,hp,different⟩ := t.other
  let d := delivery p t.deliverer t.learner t.value
  let s := proposal p t.value
  have present : d ∈ (seed participants values learners).val :=
    (mem_seed participants values learners d).mpr
      ⟨p,allP p,t.deliverer,allP _,t.learner,member,t.value,allV _,Or.inl rfl⟩
  have before : s ∈ d.time := mem_singleHist.mpr rfl
  have seq (q : P) : isSequential q (direct p t.deliverer t.learner t.value).val := by
    apply append_sequential_iff.mpr
    intro x y hx hy _ _
    exact Or.inr (Or.inr ((mem_singleHist.mp hx).trans (mem_singleHist.mp hy).symm))
  refine ⟨d,present,rfl,rfl,⟨t.member,fun _ hw => (mem_singleHist.mp hw) ▸ hp⟩,
    ?_,?_,two,s,before,rfl,?_⟩
  · intro q
    exact seq q
  · intro w hw author
    rcases mem_cone.mp hw with rfl | prior
    · exact ⟨s,before,t.value,rfl⟩
    · obtain rfl : w = s := mem_singleHist.mp prior
      exact (different author).elim
  · intro w hw u label
    rcases mem_cone.mp hw with rfl | prior
    · cases label
    · exact mem_singleHist.mp prior

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem parameters
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (active learners inactive : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (coverage : ∀ b ∈ learners, EmptyRelated (fromTable table) b b → b ∈ active)
    (unrelated : ∀ b ∈ inactive, ¬ EmptyRelated (fromTable table) b b)
    (F : Hist P V)
    (onlyActive : ∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      a ∈ active ∧ EmptyRelated (fromTable table) a a)
    (old : ChangingExposureParameters.Parameters T table B participants values active bases F) :
    ChangingExposureParameters.Parameters T table B participants values learners bases
      (unionHist F (seed participants values inactive)) := by
  let G := unionHist F (seed participants values inactive)
  have within : F.val ⊆ G.val := fun _ member => mem_unionHist.mpr (Or.inl member)
  have retained : ∀ d ∈ G.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      EmptyRelated (fromTable table) a a → d ∈ F.val := by
    intro d member a v label related
    rcases mem_unionHist.mp member with prior | fresh
    · exact prior
    · exact (unrelated a (slow participants values inactive fresh label).1 related).elim
  refine ⟨?_,?_,?_⟩
  · intro d member a v label _
    rcases mem_unionHist.mp member with prior | fresh
    · have active := onlyActive d prior a v label
      exact old.1 d prior a v label ⟨a,active.1,active.2⟩
    · exact (slow participants values inactive fresh label).2
  · intro d hd e he a b v u dl el valid edge
    have ad := self_at_empty_of_edge T table B participants allP stable valid
      (edge (Classical.ofNonempty : P))
    have be := right_self_at_empty_of_edge T table B participants allP stable valid
      (edge (Classical.ofNonempty : P))
    exact old.2.1 d (retained d hd a v dl ad) e (retained e he b u el be) a b v u dl el valid edge
  · have restored := FiniteContinuationInactiveLearners.checks_of_active_coverage
      T table B participants allP values allV active learners bases basis stable coverage
      (InitialContinuationAnchors.anchors participants values F) F old.2.2
    exact FiniteContinuationInactiveEnrichment.enrich_inactive T participants allP values allV
      learners bases basis table B stable F G within retained restored

/-- info: 'ModalDistribution.LowerBound.InactiveLearnerSeeds.parameters'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameters

end ModalDistribution.LowerBound.InactiveLearnerSeeds
