import ModalDistribution.LowerBound.FiniteContinuationRepresentatives
import ModalDistribution.LowerBound.FiniteSafetyKernel
import ModalDistribution.LowerBound.ExposureContinuationCascade
import ModalDistribution.LowerBound.ExposureSeedFiniteTest

/-! # The executable continuation safety kernel

Nodes consist of a reachable finite history summary, a learner, and a payload.
The original finite exposure environment filters ordinary extension edges.
Further edges preserve the learner under canonical live normalization and
transfer the value to protected correlated learners with a live quorum.

Every predicate used by the evaluator is a Boolean computation over supplied
finite lists, the original exposure table, and the full budget function.
Original-protocol support is a proof invariant, not an oracle in the evaluator.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationKernel

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure environmentCheck environmentCheck_spec rowCheck)
open ExposureSeedFiniteTest (liveLists)
open ExposureSeedFiniteTest.Executable (worldDecidableEq safeCheck safeCheck_spec quorumCheck quorumCheck_spec)
open FiniteFrontierExtension FiniteContinuationRepresentatives ExposureContinuationSupport
open ExposureSeedProjection ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

structure Node (V : Type) where
  state : FiniteContinuationState.State
  learner : V
  value : V
  deriving DecidableEq

def atHistory (participants : List P) (A H : Hist P V) (a v : V) : Node V :=
  ⟨FiniteContinuationState.summary participants A H,a,v⟩

def nodes (participants : List P) (values : List V) (A : Hist P V) : List (Node V) :=
  (reps participants A).flatMap fun H => values.flatMap fun a => values.map fun v =>
    atHistory participants A H a v

theorem node_mem (participants : List P) (values : List V) (A H : Hist P V)
    (member : H ∈ reps participants A) {a v : V} (learner : a ∈ values) (value : v ∈ values) :
    atHistory participants A H a v ∈ nodes participants values A :=
  List.mem_flatMap.mpr ⟨H,member,List.mem_flatMap.mpr ⟨a,learner,List.mem_map.mpr ⟨v,value,rfl⟩⟩⟩

def baseSafe (participants : List P) (values : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (A F : Hist P V) (n : Node V) : Bool :=
  match lookup participants A n.state with
  | none => false
  | some H => safeCheck F H participants values bases table B n.learner n.value

def crossCheck (participants : List P) (bases : V → List (List P)) (table : Table P V)
    (H : Hist P V) (live : List P) (a b : V) : Bool :=
  live.all (fun p => HubFast.Executable.sequentialCheck p H.val) &&
    participants.all (fun p => rowCheck table p H.val a b) && quorumCheck bases live b

theorem crossCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (table : Table P V)
    (H : Hist P V) (live : List P) (a b : V) :
    crossCheck participants bases table H live a b = true ↔
      (∀ p ∈ live, isSequential p H.val) ∧ (∀ p, fromTable table p H.val a b) ∧
        ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ live := by
  simp only [crossCheck,Bool.and_eq_true,List.all_eq_true,
    HubFast.Executable.sequentialCheck_spec,quorumCheck_spec T bases basis]
  constructor
  · rintro ⟨⟨seq,edge⟩,quorum⟩
    exact ⟨seq,fun p => edge p (allP p),quorum⟩
  · rintro ⟨seq,edge,quorum⟩
    exact ⟨⟨seq,fun p _ => edge p⟩,quorum⟩

def extensionNext (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A H : Hist P V) (a v : V) : List (Node V) :=
  ((FiniteContinuationTransitions.next participants A H).filter
    (environmentCheck participants values bases table B)).map fun N => atHistory participants A N a v

theorem extensionNext_spec (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A H : Hist P V) (a v : V) (n : Node V) :
    n ∈ extensionNext participants values bases table B A H a v ↔
      ∃ N ∈ FiniteContinuationTransitions.next participants A H,
        environmentCheck participants values bases table B N = true ∧ n = atHistory participants A N a v := by
  simp only [extensionNext,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨N,⟨member,valid⟩,equal⟩
    exact ⟨N,member,valid,equal.symm⟩
  · rintro ⟨N,member,valid,equal⟩
    exact ⟨N,⟨member,valid⟩,equal.symm⟩

def normalizationNext (participants : List P) (learners : List V)
    (bases : V → List (List P)) (table : Table P V) (A H : Hist P V) (a v : V) : List (Node V) :=
  if H.val.toList = [] then [] else
    (liveLists participants).flatMap fun live =>
      atHistory participants A (normalized A H live) a v ::
        learners.flatMap fun b => if crossCheck participants bases table H live a b then
          [atHistory participants A (normalized A H live) b v] else []

omit [DecidableEq P] [DecidableEq V] in
private theorem nonempty_of_ne_nil (H : Hist P V) (different : H.val.toList ≠ []) : ∃ w, w ∈ H.val := by
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil H.val.toList different
  exact ⟨w,mem_toList.mp hw⟩

omit [DecidableEq P] [DecidableEq V] in
private theorem ne_nil_of_nonempty (H : Hist P V) (nonempty : ∃ w, w ∈ H.val) : H.val.toList ≠ [] := by
  obtain ⟨w,hw⟩ := nonempty
  intro nil
  have member := mem_toList.mpr hw
  rw [nil] at member
  cases member

theorem normalizationNext_spec (participants : List P) (learners : List V)
    (bases : V → List (List P)) (table : Table P V) (A H : Hist P V) (a v : V) (n : Node V) :
    n ∈ normalizationNext participants learners bases table A H a v ↔
      (∃ w, w ∈ H.val) ∧ ∃ live ∈ liveLists participants,
        n = atHistory participants A (normalized A H live) a v ∨
          ∃ b ∈ learners, crossCheck participants bases table H live a b = true ∧
            n = atHistory participants A (normalized A H live) b v := by
  constructor
  · intro member
    unfold normalizationNext at member
    split at member
    · cases member
    · rename_i nonempty
      obtain ⟨live,listed,member⟩ := List.mem_flatMap.mp member
      refine ⟨nonempty_of_ne_nil H nonempty,live,listed,?_⟩
      rcases List.mem_cons.mp member with equal | cross
      · exact Or.inl equal
      · obtain ⟨b,learner,cross⟩ := List.mem_flatMap.mp cross
        split at cross
        · exact Or.inr ⟨b,learner,‹crossCheck participants bases table H live a b = true›,
            List.mem_singleton.mp cross⟩
        · cases cross
  · rintro ⟨nonempty,live,listed,equal | ⟨b,learner,yes,equal⟩⟩
    · unfold normalizationNext
      rw [if_neg (ne_nil_of_nonempty H nonempty)]
      exact List.mem_flatMap.mpr ⟨live,listed,List.mem_cons.mpr (Or.inl equal)⟩
    · unfold normalizationNext
      rw [if_neg (ne_nil_of_nonempty H nonempty)]
      apply List.mem_flatMap.mpr
      refine ⟨live,listed,List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨b,learner,?_⟩))⟩
      simpa only [yes,if_true,List.mem_singleton] using equal

def successors (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A : Hist P V) (n : Node V) : List (Node V) :=
  match lookup participants A n.state with
  | none => []
  | some H => extensionNext participants values bases table B A H n.learner n.value ++
      normalizationNext participants learners bases table A H n.learner n.value

def kernel (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F : Hist P V) : List (Node V) :=
  FiniteSafetyKernel.kernel (nodes participants values A)
    (baseSafe participants values bases table B A F)
    (successors participants values learners bases table B A)

def kernelCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F : Hist P V) (n : Node V) : Bool :=
  FiniteSafetyKernel.check (nodes participants values A)
    (baseSafe participants values bases table B A F)
    (successors participants values learners bases table B A) n

theorem kernelCheck_sound (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F : Hist P V) (n : Node V)
    (yes : kernelCheck participants values learners bases table B A F n = true) :
    n ∈ nodes participants values A ∧ baseSafe participants values bases table B A F n = true ∧
      ∀ next ∈ successors participants values learners bases table B A n,
        kernelCheck participants values learners bases table B A F next = true :=
  FiniteSafetyKernel.check_sound _ _ _ n yes

variable [Nonempty P]

theorem baseSafe_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) {n : Node V} {H : Hist P V}
    (found : lookup participants A n.state = some H) :
    baseSafe participants values bases table B A F n = true ↔
      Safe F H T (fromTable table) B n.learner n.value := by
  simp only [baseSafe,found]
  exact safeCheck_spec T participants allP values allV bases basis table B stable F H n.learner n.value


/-- Support is a semantic invariant used only to prove necessity of the
computed kernel. It is not queried by any executable definition above. -/
def SupportedNode (Proto : Protocol (signature V) P (symbols 0).toBase)
    (participants : List P) (A : Hist P V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (n : Node V) : Prop :=
  ∃ H, lookup participants A n.state = some H ∧ Supported Proto A T κ B H n.learner n.value

omit [Nonempty P] in
theorem atHistory_eq (participants : List P) (A H : Hist P V) (n : Node V)
    (same : FiniteContinuationState.summary participants A H = n.state) :
    atHistory participants A H n.learner n.value = n := by
  cases n
  simp only [atHistory] at *
  rw [same]

theorem supportedNode_mem (Proto : Protocol (signature V) P (symbols 0).toBase)
    (participants : List P) (values : List V) (allV : ∀ v, v ∈ values)
    (A : Hist P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) {n : Node V} (supported : SupportedNode Proto participants A T κ B n) :
    n ∈ nodes participants values A := by
  obtain ⟨H,found,_⟩ := supported
  obtain ⟨member,same⟩ := lookup_sound participants A found
  rw [← atHistory_eq participants A H n same]
  exact node_mem participants values A H member (allV _) (allV _)

theorem supportedNode_of_history
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (A : Hist P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    {H J : Hist P V} {a v : V}
    (found : lookup participants A (FiniteContinuationState.summary participants A H) = some J)
    (supported : Supported Proto A T κ B H a v) :
    SupportedNode Proto participants A T κ B (atHistory participants A H a v) :=
  ⟨J,found,supported.congr (lookup_same_state participants allP A H found)⟩

/-- Every state already supporting a slow delivery in the original protocol
is closed under all edges of the executable graph and passes its safety test. -/
theorem supportedNode_postfixed
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) (within : F.val ⊆ A.val)
    (permissions : SeedPermissions Proto T (fromTable table) A)
    (environment : Proto.env = Environment B T (fromTable table) 0)
    (correct : HBB4.Local.CorrectOn Proto (fun b => b ∈ learners)) :
    FiniteSafetyKernel.Postfixed (baseSafe participants values bases table B A F)
      (successors participants values learners bases table B A)
      (SupportedNode Proto participants A T (fromTable table) B) := by
  intro n source
  obtain ⟨H,found,supported⟩ := source
  have member := (lookup_sound participants A found).1
  refine ⟨(baseSafe_spec T participants allP values allV bases basis table B stable A F found).mpr
    (supported.safe (table_exposure table) stable permissions environment correct.1 within),?_⟩
  intro target edge
  simp only [successors,found] at edge
  rcases List.mem_append.mp edge with extension | normalization
  · obtain ⟨N,step,valid,rfl⟩ := (extensionNext_spec participants values bases table B A H _ _ target).mp extension
    have initial := FiniteContinuationReachability.step_initialAnchors
      (FiniteContinuationTransitions.next_sound participants A H N step).1
    have admitted := (environmentCheck_spec T participants allP values allV bases basis table B stable
      (PaddedEcho.run T (fromTable table) ∅ N) rfl (PaddedEcho.run_corr ..)).mp valid
    have supportN := supported.extend (table_exposure table) stable permissions initial.1 initial.2 admitted
    obtain ⟨J,lookupJ⟩ := next_covered participants allP A member step
    exact supportedNode_of_history Proto participants allP A T (fromTable table) B lookupJ supportN
  · obtain ⟨nonempty,live,_,kind⟩ :=
      (normalizationNext_spec participants learners bases table A H _ _ target).mp normalization
    obtain ⟨J,lookupJ⟩ := normalized_representative participants allP A member nonempty live
    rcases kind with rfl | ⟨b,learner,guard,rfl⟩
    · exact supportedNode_of_history Proto participants allP A T (fromTable table) B lookupJ
        (supported.normalize (table_exposure table) stable permissions nonempty live)
    · obtain ⟨sequential,correlated,quorum⟩ :=
        (crossCheck_spec T participants allP bases basis table H live _ b).mp guard
      exact supportedNode_of_history Proto participants allP A T (fromTable table) B lookupJ
        (supported.cascade (table_exposure table) stable permissions environment correct
          nonempty live sequential learner correlated quorum)

theorem supportedNode_check
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) (within : F.val ⊆ A.val)
    (permissions : SeedPermissions Proto T (fromTable table) A)
    (environment : Proto.env = Environment B T (fromTable table) 0)
    (correct : HBB4.Local.CorrectOn Proto (fun b => b ∈ learners))
    {n : Node V} (supported : SupportedNode Proto participants A T (fromTable table) B n) :
    kernelCheck participants values learners bases table B A F n = true := by
  apply decide_eq_true
  exact FiniteSafetyKernel.greatest (nodes participants values A)
    (baseSafe participants values bases table B A F)
    (successors participants values learners bases table B A)
    (SupportedNode Proto participants A T (fromTable table) B)
    (fun _ support => supportedNode_mem Proto participants values allV A T (fromTable table) B support)
    (supportedNode_postfixed Proto T participants allP values allV learners bases basis table B stable
      A F within permissions environment correct) _ supported

/-- Necessity at any original history obeying the fixed initial-anchor
condition. Source learners range over every value; only cross targets are
restricted to the protected learner list. -/
theorem supported_check
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) (within : F.val ⊆ A.val)
    (permissions : SeedPermissions Proto T (fromTable table) A)
    (environment : Proto.env = Environment B T (fromTable table) 0)
    (correct : HBB4.Local.CorrectOn Proto (fun b => b ∈ learners))
    {H : Hist P V} {a v : V}
    (initial : FiniteContinuationReachability.InitialAnchors A emptyHist H)
    (supported : Supported Proto A T (fromTable table) B H a v) :
    kernelCheck participants values learners bases table B A F (atHistory participants A H a v) = true := by
  obtain ⟨J,found⟩ := lookup_complete participants allP A H initial
  exact supportedNode_check Proto T participants allP values allV learners bases basis table B stable
    A F within permissions environment correct
    (supportedNode_of_history Proto participants allP A T (fromTable table) B found supported)

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationKernel.supported_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_check

end ModalDistribution.LowerBound.FiniteContinuationKernel
