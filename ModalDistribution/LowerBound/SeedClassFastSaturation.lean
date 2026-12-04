import ModalDistribution.LowerBound.SeedClassFastRules

/-! # Finite saturation of the late echo/ready rules

Only the finite input values already present in the chosen visible prefix are
used. No finiteness assumption on the value type is needed. The construction
retains the hidden old history and preserves its exact sequential profile.
-/

namespace ModalDistribution.LowerBound.SeedClass.Fast.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open ExposureSeedExtension ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

inductive Action (V : Type)
  | echo (classKey : Nat) (value : V)
  | ready (classKey : Nat) (value : V)
  | slow (learner value : V)
  | publicEcho (value : V)
  | fast (learner value : V)

def Action.atom (tag : Nat) : Action V → (signature V).EventType
  | .echo c v => echoAtom tag c v
  | .ready c v => readyAtom tag c v
  | .slow a v => ⟨.deliverSlow,[a,v]⟩
  | .publicEcho v => ⟨.echo,[v]⟩
  | .fast a v => ⟨.deliverFast,[a,v]⟩

def actions (classes : List Nat) (learners values : List V) : List (Action V) :=
  values.flatMap fun v => .publicEcho v :: ((classes.flatMap fun c => [.echo c v,.ready c v]) ++
    learners.flatMap (fun a => [.slow a v,.fast a v]))

theorem echo_mem (classes : List Nat) (learners values : List V) {c : Nat} {v : V}
    (class_mem : c ∈ classes) (member : v ∈ values) :
    Action.echo c v ∈ actions classes learners values := by
  exact List.mem_flatMap.mpr ⟨v,member,List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
    (List.mem_flatMap.mpr ⟨c,class_mem,List.mem_cons_self ..⟩)))⟩

theorem ready_mem (classes : List Nat) (learners values : List V) {c : Nat} {v : V}
    (class_mem : c ∈ classes) (member : v ∈ values) :
    Action.ready c v ∈ actions classes learners values := by
  exact List.mem_flatMap.mpr ⟨v,member,List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
    (List.mem_flatMap.mpr ⟨c,class_mem,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)))⟩

theorem slow_mem (classes : List Nat) (learners values : List V) {a v : V}
    (learner : a ∈ learners) (member : v ∈ values) :
    Action.slow a v ∈ actions classes learners values := by
  exact List.mem_flatMap.mpr ⟨v,member,List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr
    (List.mem_flatMap.mpr ⟨a,learner,List.mem_cons_self ..⟩)))⟩

theorem public_mem (classes : List Nat) (learners values : List V) {v : V} (member : v ∈ values) :
    Action.publicEcho v ∈ actions classes learners values :=
  List.mem_flatMap.mpr ⟨v,member,List.mem_cons_self ..⟩

theorem fast_mem (classes : List Nat) (learners values : List V) {a v : V}
    (learner : a ∈ learners) (member : v ∈ values) :
    Action.fast a v ∈ actions classes learners values := by
  exact List.mem_flatMap.mpr ⟨v,member,List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr
    (List.mem_flatMap.mpr ⟨a,learner,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)))⟩

omit [Nonempty P] in
theorem atom_ne_proposal (tag : Nat) (act : Action V) (v : V) :
    (MaybeEvent.some (act.atom tag)) ≠ .some ⟨.propose,[v]⟩ := by
  cases act <;> intro eq <;> cases eq

def Present (tag : Nat) (H : History P (signature V).EventType) (p : P) (act : Action V) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w.event = .some (act.atom tag)

def Eligible (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) (tag : Nat)
    (Live : Set P) (H : History P (signature V).EventType) (p : P) (act : Action V) : Prop :=
  p ∈ Live ∧ Step F T κ B learners code tag (p,.some (act.atom tag),H.val)

structure Good (F Old Start : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) (tag : Nat)
    (Live : Set P) (values : List V) (H : History P (signature V).EventType) : Prop where
  rules : Rules F T κ B learners code tag H
  subset : Start.val ⊆ H.val
  oldVisible : ∀ w ∈ H.val, w ∈ Old.val → w ∈ Start.val
  newOnly : ∀ w ∈ H.val, w ∉ Start.val → w.place ∈ Live ∧
    ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩
  sequential : ∀ p, isSequential p (unionHist Old H).val ↔ isSequential p Old.val
  seals : DeepSeals F.val.toList H Live
  inputs : ∀ w ∈ H.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → v ∈ values
  early : ∀ w ∈ H.val, w ∈ F.val → ∀ a v : V,
    w.event = .some ⟨.deliverSlow,[a,v]⟩ → w ∈ Old.val

omit [Nonempty P] in
theorem deep_action
    {F H : History P (signature V).EventType} {Live : Set P}
    (seals : DeepSeals F.val.toList H Live) {p : P} (live : p ∈ Live)
    (event : MaybeEvent (signature V).EventType) :
    seedDepth F.val.toList < worldDepth (p,event,H.val) := by
  obtain ⟨s,hs,_,deep⟩ := seals p live
  have upper := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hs)
  have bound : ∀ xs : List (World P (signature V).EventType),
      (∀ x ∈ xs, worldDepth x < worldDepth s) → seedDepth xs < worldDepth s := by
    intro xs
    induction xs with
    | nil => exact fun _ => worldDepth_pos s
    | cons x xs ih =>
      intro all
      simp only [seedDepth]
      have head := all x (List.mem_cons_self ..)
      have tail := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
      omega
  have low := bound F.val.toList deep
  change seedDepth F.val.toList < PreHistory.height H.val
  exact Nat.lt_trans low upper

theorem grow
    {F Old Start H : History P (signature V).EventType}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    {Live : Set P} {values : List V}
    (good : Good F Old Start T κ B learners code tag Live values H)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val)
    {p : P} {act : Action V}
    (eligible : Eligible F T κ B learners code tag Live H p act) :
    ∃ K, Good F Old Start T κ B learners code tag Live values K ∧
      H.val ⊆ K.val ∧ Present tag K p act := by
  let K := append H p (.some (act.atom tag))
  have sub : H.val ⊆ K.val := fun w hw => append_subset H p _ w hw
  have oldAuthor : ∀ w ∈ Old.val, w.place = p → w ∈ H.val := by
    intro w hw author
    exact good.subset w (visible w hw (author ▸ eligible.1))
  have outside : (p,.some (act.atom tag),H.val) ∉ F.val := by
    intro mem
    have bound := le_seedDepth (mem_toList.mpr mem)
    have deep := deep_action good.seals eligible.1 (.some (act.atom tag))
    omega
  refine ⟨K,?_,sub,_,append_mem ..,rfl,rfl⟩
  refine ⟨?_,fun w hw => sub w (good.subset w hw),?_,?_,?_,?_,?_,?_⟩
  · intro w hw A label
    rcases mem_append.mp hw with rfl | old
    · exact eligible.2
    · exact good.rules w old A label
  · intro w hw old
    rcases mem_append.mp hw with rfl | prior
    · exact visible _ old eligible.1
    · exact good.oldVisible w prior old
  · intro w hw fresh
    rcases mem_append.mp hw with rfl | prior
    · exact ⟨eligible.1,atom_ne_proposal tag act⟩
    · exact good.newOnly w prior fresh
  · intro q
    exact (HiddenObservation.union_append_sequential_iff oldAuthor).trans (good.sequential q)
  · intro q live
    obtain ⟨s,hs,author,deep⟩ := good.seals q live
    exact ⟨s,sub s hs,author,deep⟩
  · intro w hw v label
    rcases mem_append.mp hw with rfl | prior
    · exact (atom_ne_proposal tag act v label).elim
    · exact good.inputs w prior v label
  · intro w hw seed a v label
    rcases mem_append.mp hw with rfl | prior
    · exact (outside seed).elim
    · exact good.early w prior seed a v label

theorem saturated
    (F Old Start : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : List V) (code : Code V) (tag : Nat)
    (Live : Set P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V)
    (initial : Good F Old Start T κ B (fun a => a ∈ learners) code tag Live values Start)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) :
    ∃ H, Good F Old Start T κ B (fun a => a ∈ learners) code tag Live values H ∧
      ∀ p ∈ Live, ∀ act ∈ actions code.classes learners values,
        Step F T κ B (fun a => a ∈ learners) code tag (p,.some (act.atom tag),H.val) →
        Present tag H p act := by
  classical
  let pairs := participants.flatMap fun p => (actions code.classes learners values).map fun act => (p,act)
  obtain ⟨H,good,sat⟩ := FiniteSaturation.exists_saturated pairs
    (Good F Old Start T κ B (fun a => a ∈ learners) code tag Live values)
    (fun H x => Present tag H x.1 x.2)
    (fun H x => Eligible F T κ B (fun a => a ∈ learners) code tag Live H x.1 x.2)
    ⟨Start,initial⟩ (by
      intro H hg x _ enabled _
      obtain ⟨K,hk,sub,present⟩ := grow hg visible enabled
      refine ⟨K,hk,?_,present⟩
      rintro y ⟨w,hw,author,label⟩
      exact ⟨w,sub w hw,author,label⟩)
  refine ⟨H,good,?_⟩
  intro p live act member permitted
  exact sat (p,act) (List.mem_flatMap.mpr ⟨p,allP p,
    List.mem_map.mpr ⟨act,member,rfl⟩⟩) ⟨live,permitted⟩

end ModalDistribution.LowerBound.SeedClass.Fast.Completion
