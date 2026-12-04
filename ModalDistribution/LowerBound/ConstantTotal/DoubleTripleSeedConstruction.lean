import ModalDistribution.LowerBound.ConstantTotal.DoubleTripleSeedSafety
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastWitness
import ModalDistribution.LowerBound.SeedSearch.SeedTargetEnumeration

/-! # Explicit three-layer certificates with proposal-sensitive initial commitments -/

namespace ModalDistribution.LowerBound.DoubleTripleSeedConstruction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open SeedReady.Fast.Witness (parallel mem_parallel parallel_subset parallel_mem parallel_sequential parallel_height)
open DoubleTripleSeedSafety (Initial Attest Certificate Shaped)
open scoped Formula PreHistory

variable {P V : Type} [DecidableEq P]

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def initialLabel (proposer : P) (v : V) (p : P) : MaybeEvent (signature V).EventType :=
  if p = proposer then .some ⟨.propose,[v]⟩ else .some ⟨.vote 0,[v]⟩

def initial (qs : List P) (proposer deliverer : P) (v : V) : H P V :=
  parallel emptyHist (qs.filter fun p => decide (p ≠ deliverer)) (initialLabel proposer v)

def attestations (qs : List P) (proposer deliverer : P) (v : V) : H P V :=
  parallel (initial qs proposer deliverer v) qs (fun _ => .some ⟨.vote 1,[v]⟩)

def delivery (qs : List P) (proposer deliverer : P) (a v : V) : W P V :=
  (deliverer,.some ⟨.deliverSlow,[a,v]⟩,(attestations qs proposer deliverer v).val)

def history (qs : List P) (proposer deliverer : P) (a v : V) : H P V :=
  append (attestations qs proposer deliverer v) deliverer (.some ⟨.deliverSlow,[a,v]⟩)

def proposal (proposer : P) (v : V) : W P V :=
  (proposer,.some ⟨.propose,[v]⟩,emptyHist.val)

def ack (qs : List P) (proposer deliverer : P) (v : V) (p : P) : W P V :=
  (p,.some ⟨.vote 1,[v]⟩,(initial qs proposer deliverer v).val)

theorem initial_ok (qs : List P) (proposer deliverer : P) (v : V)
    {w : W P V} (mem : w ∈ (initial qs proposer deliverer v).val) : Initial v w := by
  rcases mem_parallel.mp mem with ⟨p,_,rfl⟩ | empty
  · refine ⟨rfl,?_⟩
    by_cases same : p = proposer
    · exact Or.inl (by simp only [World.event,initialLabel,if_pos same])
    · exact Or.inr (by simp only [World.event,initialLabel,if_neg same])
  · exact (mem_emptyHist _ empty).elim

theorem initial_member (qs : List P) (proposer deliverer : P) (v : V)
    {p : P} (member : p ∈ qs) (different : p ≠ deliverer) :
    (p,initialLabel proposer v p,emptyHist.val) ∈ (initial qs proposer deliverer v).val :=
  parallel_mem _ _ _ (List.mem_filter.mpr ⟨member,decide_eq_true different⟩)

theorem proposal_initial (qs : List P) (proposer deliverer : P) (v : V)
    (member : proposer ∈ qs) (different : proposer ≠ deliverer) :
    proposal proposer v ∈ (initial qs proposer deliverer v).val := by
  have hs := initial_member qs proposer deliverer v member different
  rw [initialLabel,if_pos rfl] at hs; exact hs

theorem ack_mem (qs : List P) (proposer deliverer : P) (v : V)
    {p : P} (member : p ∈ qs) : ack qs proposer deliverer v p ∈ (attestations qs proposer deliverer v).val :=
  parallel_mem _ _ _ member

theorem ack_ok (qs : List P) (proposer deliverer : P) (v : V) (p : P) :
    Attest v (ack qs proposer deliverer v p) :=
  ⟨rfl,fun _ mem => initial_ok qs proposer deliverer v mem⟩

theorem delivery_mem (qs : List P) (proposer deliverer : P) (a v : V) :
    delivery qs proposer deliverer a v ∈ (history qs proposer deliverer a v).val := append_mem ..

theorem initial_proposal (qs : List P) (proposer deliverer : P) (v : V)
    {w : W P V} (member : w ∈ (initial qs proposer deliverer v).val) {u : V}
    (label : w.event = .some ⟨.propose,[u]⟩) : w = proposal proposer v := by
  rcases mem_parallel.mp member with ⟨p,_,rfl⟩ | empty
  · by_cases same : p = proposer
    · subst p
      simp [initialLabel,proposal]
    · simp only [World.event,initialLabel,if_neg same] at label
      cases label
  · exact (mem_emptyHist _ empty).elim

theorem unique_proposal (qs : List P) (proposer deliverer : P) (a v : V)
    {w : W P V} (member : w ∈ (history qs proposer deliverer a v).val) {u : V}
    (label : w.event = .some ⟨.propose,[u]⟩) : w = proposal proposer v := by
  rcases mem_append.mp member with rfl | old
  · cases label
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · cases label
    · exact initial_proposal qs proposer deliverer v old label

theorem only_delivery (qs : List P) (proposer deliverer : P) (a v : V)
    {w : W P V} (member : w ∈ (history qs proposer deliverer a v).val) {b u : V}
    (label : w.event = .some ⟨.deliverSlow,[b,u]⟩) :
    w = delivery qs proposer deliverer a v ∧ a = b ∧ v = u := by
  rcases mem_append.mp member with rfl | old
  · refine ⟨rfl,?_⟩
    have hs := congrArg Signature.Event.args (MaybeEvent.some.inj label)
    simp at hs
    exact hs
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · cases label
    · rcases (initial_ok qs proposer deliverer v old).2 with prop | vote
      · cases prop.symm.trans label
      · cases vote.symm.trans label

theorem sequential (qs : List P) (proposer deliverer : P) (a v : V) (p : P) :
    isSequential p (history qs proposer deliverer a v).val :=
  append_sequential_iff.mpr (parallel_sequential (parallel_sequential
    (fun _ _ mem _ _ _ => (mem_emptyHist _ mem).elim)))

theorem depth (qs : List P) (proposer deliverer : P) (a v : V)
    (member : proposer ∈ qs) (different : proposer ≠ deliverer) :
    worldDepth (delivery qs proposer deliverer a v) = 3 := by
  change PreHistory.height (attestations qs proposer deliverer v).val = 3
  rw [attestations,parallel_height _ _ _ member,initial,
    parallel_height _ _ _ (List.mem_filter.mpr ⟨member,decide_eq_true different⟩)]
  rfl

def certificate (L : Semifilter P) (qs : List P) (proposer deliverer : P) (a v : V)
    (quorum : (fun p => p ∈ qs) ∈ L.quorums)
    (member : proposer ∈ qs) (different : proposer ≠ deliverer) :
    Certificate L (delivery qs proposer deliverer a v) v where
  quorum := fun p => p ∈ qs
  quorum_ok := quorum
  ack := ack qs proposer deliverer v
  ack_mem := fun _ mem => ack_mem qs proposer deliverer v mem
  ack_place := fun _ _ => rfl
  ack_ok := fun p _ => ack_ok qs proposer deliverer v p
  proposed := fun _ _ => ⟨proposal proposer v,proposal_initial qs proposer deliverer v member different,rfl⟩
  initial := by
    intro p hp differentP
    let s : W P V := (p,initialLabel proposer v p,emptyHist.val)
    have smem : s ∈ (initial qs proposer deliverer v).val := initial_member qs proposer deliverer v hp differentP
    exact ⟨s,initial_ok qs proposer deliverer v smem,rfl,fun _ _ => smem⟩

theorem shaped (L : Semifilter P) (qs : List P) (proposer deliverer : P) (a v : V)
    (quorum : (fun p => p ∈ qs) ∈ L.quorums)
    (member : proposer ∈ qs) (different : proposer ≠ deliverer) :
    Shaped L (history qs proposer deliverer a v) := by
  intro w hw b u label
  obtain ⟨rfl,rfl,rfl⟩ := only_delivery qs proposer deliverer a v hw label
  exact ⟨certificate L qs proposer deliverer a v quorum member different⟩

theorem clean (qs : List P) (proposer deliverer : P) (a v : V) :
    SeedReady.Fast.Clean (history qs proposer deliverer a v) := by
  intro w hw
  rcases mem_append.mp hw with rfl | old
  · exact ⟨(fun _ h => by cases h),(fun _ _ h => by cases h)⟩
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · exact ⟨(fun _ h => by cases h),(fun _ _ h => by cases h)⟩
    · rcases (initial_ok qs proposer deliverer v old).2 with prop | vote
      · exact ⟨(fun _ h => by cases prop.symm.trans h),(fun _ _ h => by cases prop.symm.trans h)⟩
      · exact ⟨(fun _ h => by cases vote.symm.trans h),(fun _ _ h => by cases vote.symm.trans h)⟩

theorem initial_author (qs : List P) (proposer deliverer : P) (v : V)
    {w : W P V} (mem : w ∈ (initial qs proposer deliverer v).val) :
    w.place ∈ qs ∧ w.place ≠ deliverer := by
  rcases mem_parallel.mp mem with ⟨p,hp,rfl⟩ | empty
  · exact ⟨(List.mem_filter.mp hp).1,of_decide_eq_true (List.mem_filter.mp hp).2⟩
  · exact (mem_emptyHist _ empty).elim

theorem attestation_author (qs : List P) (proposer deliverer : P) (v : V)
    {w : W P V} (mem : w ∈ (attestations qs proposer deliverer v).val) : w.place ∈ qs := by
  rcases mem_parallel.mp mem with ⟨p,hp,rfl⟩ | old
  · exact hp
  · exact (initial_author qs proposer deliverer v old).1

theorem cone_subset (qs : List P) (proposer deliverer : P) (a v : V) :
    cone (delivery qs proposer deliverer a v) ⊆ (history qs proposer deliverer a v).val := by
  intro w hw
  rcases mem_cone.mp hw with rfl | before
  · exact delivery_mem ..
  · exact append_subset _ _ _ w before

theorem after_proposal (qs : List P) (proposer deliverer : P) (a v : V)
    (member : proposer ∈ qs) (different : proposer ≠ deliverer) :
    AfterProposal (symbols 0).toBase (delivery qs proposer deliverer a v) := by
  intro w hw wp
  have prop := proposal_initial qs proposer deliverer v member different
  rcases mem_cone.mp hw with rfl | before
  · exact ⟨proposal proposer v,parallel_subset _ _ _ _ prop,v,rfl⟩
  · rcases mem_parallel.mp before with ⟨p,_,rfl⟩ | old
    · exact ⟨proposal proposer v,prop,v,rfl⟩
    · exact ((initial_author qs proposer deliverer v old).2 wp).elim

theorem witness (qs : List P) (proposer deliverer : P) (a v : V)
    (member : proposer ∈ qs) (receiver : deliverer ∈ qs) (different : proposer ≠ deliverer) :
    SeedTargetEnumeration.Witness 3 ⟨a,v,qs,deliverer⟩ (delivery qs proposer deliverer a v) := by
  refine ⟨rfl,rfl,⟨receiver,?_⟩,?_,after_proposal qs proposer deliverer a v member different,?_,?_⟩
  · intro w hw
    exact attestation_author qs proposer deliverer v hw
  · intro p
    exact isSequential_of_events_in (fun _ hw _ => cone_subset qs proposer deliverer a v _ hw)
      (sequential qs proposer deliverer a v p)
  · exact Nat.le_of_eq (depth qs proposer deliverer a v member different)
  · refine ⟨proposal proposer v,?_,rfl,?_⟩
    · exact parallel_subset _ _ _ _ (proposal_initial qs proposer deliverer v member different)
    · intro w hw u label
      exact unique_proposal qs proposer deliverer a v (cone_subset qs proposer deliverer a v w hw) label

theorem unary (qs : List P) (proposer deliverer : P) (a v : V) :
    SeedReady.Startup.Unary (history qs proposer deliverer a v) := by
  intro d hd b u label s hs z sl
  obtain ⟨rfl,rfl,rfl⟩ := only_delivery qs proposer deliverer a v hd label
  have same := unique_proposal qs proposer deliverer a v
    (cone_subset qs proposer deliverer a v s hs) sl
  subst s
  symm
  have hs := congrArg Signature.Event.args (MaybeEvent.some.inj sl)
  simp at hs
  exact hs

/-- info: 'ModalDistribution.LowerBound.DoubleTripleSeedConstruction.certificate' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certificate
/-- info: 'ModalDistribution.LowerBound.DoubleTripleSeedConstruction.witness' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness

end ModalDistribution.LowerBound.DoubleTripleSeedConstruction
