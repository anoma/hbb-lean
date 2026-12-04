import ModalDistribution.LowerBound.GuardedRecovery.FiniteRecoveryExecutable
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerRecoveryRules
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastRules

/-! # Executable action labels for finite guarded recovery

Frozen classes are represented by Boolean masks, so label construction
does not call the noncomputable semantic set encoder. Projection to the
semantic action datatype preserves the exact event label.
-/

namespace ModalDistribution.LowerBound.FiniteRecoveryActionEncoding

open BudgetDepth.Rounds (signature)
open FiniteRecoveryExecutable (Mask asSet masks encodeMask)

variable {V : Type}

inductive MaskAction (V : Type) (r : Nat) where
  | echo (a v : V)
  | vote (a v : V) (n : Fin (r+2))
  | deliver (a v : V)
  | trigger (mask : Mask V) (a : V)
  | seal (mask : Mask V)
  | echoR (mask : Mask V) (v : V)
  | readyR (mask : Mask V) (v : V)

def MaskAction.slow {r : Nat} : MaskAction V r → GuardedLearnerRecovery.Action V r
  | .echo a v => .echo a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger mask a => .trigger (asSet mask) a
  | .seal mask => .seal (asSet mask)
  | .echoR mask v => .echoR (asSet mask) v
  | .readyR mask v => .readyR (asSet mask) v

def MaskAction.fast {r : Nat} : MaskAction V r → GuardedLearnerFast.Action V r
  | .echo a v => .echo a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger mask a => .trigger (asSet mask) a
  | .seal mask => .seal (asSet mask)
  | .echoR mask v => .echoR (asSet mask) v
  | .readyR mask v => .readyR (asSet mask) v

def embed {r : Nat} : GuardedLearnerRecovery.Action V r → GuardedLearnerFast.Action V r
  | .echo a v => .echo a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger C a => .trigger C a
  | .seal C => .seal C
  | .echoR C v => .echoR C v
  | .readyR C v => .readyR C v

theorem MaskAction.fast_eq_embed {r : Nat} (action : MaskAction V r) :
    action.fast = embed action.slow := by
  cases action <;> rfl

def MaskAction.atom {r : Nat} (values : List V) (tag : Nat) :
    MaskAction V r → (signature V).EventType
  | .echo a v => ⟨.echo,[a,v]⟩
  | .vote a v n => ⟨.vote n.val,[a,v]⟩
  | .deliver a v => ⟨.deliverSlow,[a,v]⟩
  | .trigger mask a => ⟨.vote (tag+4*encodeMask values mask),[a]⟩
  | .seal mask => ⟨.vote (tag+4*encodeMask values mask+1),[]⟩
  | .echoR mask v => ⟨.vote (tag+4*encodeMask values mask+2),[v]⟩
  | .readyR mask v => ⟨.vote (tag+4*encodeMask values mask+3),[v]⟩

theorem MaskAction.slow_atom (values : List V) (allV : ∀ v, v ∈ values) (tag : Nat)
    {r : Nat} (action : MaskAction V r) :
    action.slow.atom (HBB4.FrozenRecovery.Concrete.finiteCode values allV) tag =
      action.atom values tag := by
  cases action <;>
    simp only [slow,atom,GuardedLearnerRecovery.Action.atom,GuardedLearner.echoAtom,
      HBB4.FrozenRecovery.Concrete.finiteCode,FiniteRecoveryExecutable.encodeMask_spec]

theorem MaskAction.fast_atom (values : List V) (allV : ∀ v, v ∈ values) (tag : Nat)
    {r : Nat} (action : MaskAction V r) :
    action.fast.atom (HBB4.FrozenRecovery.Concrete.finiteCode values allV) tag =
      action.atom values tag := by
  cases action <;>
    simp only [fast,atom,GuardedLearnerFast.Action.atom,GuardedLearner.echoAtom,
      HBB4.FrozenRecovery.Concrete.finiteCode,FiniteRecoveryExecutable.encodeMask_spec]

def enumerate [DecidableEq V] (values : List V) (r : Nat) : List (MaskAction V r) :=
  values.flatMap (fun a => values.map (MaskAction.echo a)) ++
  values.flatMap (fun a => values.flatMap (fun v => (List.finRange (r+2)).map (MaskAction.vote a v))) ++
  values.flatMap (fun a => values.map (MaskAction.deliver a)) ++
  (masks values).flatMap (fun mask => values.map (MaskAction.trigger mask)) ++
  (masks values).map MaskAction.seal ++
  (masks values).flatMap (fun mask => values.map (MaskAction.echoR mask)) ++
  (masks values).flatMap (fun mask => values.map (MaskAction.readyR mask))

theorem enumerate_slow_complete [DecidableEq V] (values : List V) (allV : ∀ v, v ∈ values)
    (r : Nat) (action : GuardedLearnerRecovery.Action V r) :
    ∃ encoded ∈ enumerate values r, encoded.slow = action := by
  cases action with
  | echo a v =>
    refine ⟨.echo a v,?_,rfl⟩
    simp [enumerate,List.mem_flatMap,List.mem_map,allV]
  | vote a v n =>
    refine ⟨.vote a v n,?_,rfl⟩
    have rank : n ∈ List.finRange (r+2) := List.mem_ofFn.mpr ⟨n,rfl⟩
    simp only [enumerate,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨a,allV a,v,allV v,n,rank,rfl⟩)))))
  | deliver a v =>
    refine ⟨.deliver a v,?_,rfl⟩
    simp [enumerate,List.mem_flatMap,List.mem_map,allV]
  | trigger C a =>
    obtain ⟨mask,member,equal⟩ := FiniteRecoveryExecutable.masks_complete values allV C
    refine ⟨.trigger mask a,?_,?_⟩
    · simp [enumerate,List.mem_flatMap,List.mem_map,allV,member]
    · simp only [MaskAction.slow,equal]
  | «seal» C =>
    obtain ⟨mask,member,equal⟩ := FiniteRecoveryExecutable.masks_complete values allV C
    refine ⟨.seal mask,?_,?_⟩
    · simp [enumerate,List.mem_flatMap,List.mem_map,allV,member]
    · simp only [MaskAction.slow,equal]
  | echoR C v =>
    obtain ⟨mask,member,equal⟩ := FiniteRecoveryExecutable.masks_complete values allV C
    refine ⟨.echoR mask v,?_,?_⟩
    · simp [enumerate,List.mem_flatMap,List.mem_map,allV,member]
    · simp only [MaskAction.slow,equal]
  | readyR C v =>
    obtain ⟨mask,member,equal⟩ := FiniteRecoveryExecutable.masks_complete values allV C
    refine ⟨.readyR mask v,?_,?_⟩
    · simp [enumerate,List.mem_flatMap,List.mem_map,allV,member]
    · simp only [MaskAction.slow,equal]

inductive FastAction (V : Type) (r : Nat) where
  | ordinary (action : MaskAction V r)
  | publicEcho (v : V)
  | fast (a v : V)

def FastAction.semantic {r : Nat} : FastAction V r → GuardedLearnerFast.Action V r
  | .ordinary action => action.fast
  | .publicEcho v => .publicEcho v
  | .fast a v => .fast a v

def FastAction.atom {r : Nat} (values : List V) (tag : Nat) :
    FastAction V r → (signature V).EventType
  | .ordinary action => action.atom values tag
  | .publicEcho v => ⟨.echo,[v]⟩
  | .fast a v => ⟨.deliverFast,[a,v]⟩

theorem FastAction.semantic_atom (values : List V) (allV : ∀ v, v ∈ values) (tag : Nat)
    {r : Nat} (action : FastAction V r) :
    action.semantic.atom (HBB4.FrozenRecovery.Concrete.finiteCode values allV) tag =
      action.atom values tag := by
  cases action with
  | ordinary action => exact action.fast_atom values allV tag
  | publicEcho v => rfl
  | fast a v => rfl

def enumerateFast [DecidableEq V] (values : List V) (r : Nat) : List (FastAction V r) :=
  (enumerate values r).map FastAction.ordinary ++
  values.map FastAction.publicEcho ++
  values.flatMap (fun a => values.map (FastAction.fast a))

theorem enumerate_fast_complete [DecidableEq V] (values : List V) (allV : ∀ v, v ∈ values)
    (r : Nat) (action : GuardedLearnerFast.Action V r) :
    ∃ encoded ∈ enumerateFast values r, encoded.semantic = action := by
  have lift (slow : GuardedLearnerRecovery.Action V r) :
      ∃ encoded ∈ enumerateFast values r, encoded.semantic = embed slow := by
    obtain ⟨encoded,member,equal⟩ := enumerate_slow_complete values allV r slow
    refine ⟨.ordinary encoded,?_,?_⟩
    · simp only [enumerateFast,List.mem_append,List.mem_map,List.mem_flatMap]
      exact Or.inl (Or.inl ⟨encoded,member,rfl⟩)
    · exact encoded.fast_eq_embed.trans (congrArg embed equal)
  cases action with
  | publicEcho v =>
    refine ⟨.publicEcho v,?_,rfl⟩
    simp [enumerateFast,List.mem_flatMap,List.mem_map,allV]
  | fast a v =>
    refine ⟨.fast a v,?_,rfl⟩
    simp [enumerateFast,List.mem_flatMap,List.mem_map,allV]
  | echo a v => exact lift (.echo a v)
  | vote a v n => exact lift (.vote a v n)
  | deliver a v => exact lift (.deliver a v)
  | trigger C a => exact lift (.trigger C a)
  | «seal» C => exact lift (.seal C)
  | echoR C v => exact lift (.echoR C v)
  | readyR C v => exact lift (.readyR C v)

end ModalDistribution.LowerBound.FiniteRecoveryActionEncoding
