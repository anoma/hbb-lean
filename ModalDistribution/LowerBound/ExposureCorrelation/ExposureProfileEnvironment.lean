import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryEnvironment
import ModalDistribution.LowerBound.ExposureCorrelation.InitialHistoryDepth
import ModalDistribution.LowerBound.TopologyOptimum.HubFastExecutable

/-! # Exposure environments depend only on the final sequential profile

The original stability predicate ranges over arbitrary rule-respecting
histories, not only extensions of its source. Inert injective label recoding
therefore strengthens it to action-independent upward closure for exposure
correlation. Equal final sequential profiles have equal environment validity.
This is an environment reduction, not a protocol synthesis decision theorem.
-/

namespace ModalDistribution.LowerBound.ExposureProfileEnvironment

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable EnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem strong_stability {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B) :
    EnvStable B T κ 0 := by
  intro M he Live H keep
  apply pullBudget encode encode_injective (invariant_of_exposure exposure) B Live H
  exact stable M he.1 he.2.1 he.2.2 Live (HistoryRelabel.map encode H)
    (inertBudget T κ B Live)
    (fun p hp => HistoryRelabel.sequential_forward encode (keep p hp))

theorem environment_of_sequential_mono {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {M N : Model (signature V) P} (valid : Environment B T κ 0 M)
    (topology : N.learner = T) (correlation : corrOf (symbols 0).toBase N = κ)
    (keep : ∀ p, isSequential p M.history.val → isSequential p N.history.val) :
    Environment B T κ 0 N := by
  have runValid := strong_stability exposure stable M valid ∅ N.history keep
  exact ⟨EnvironmentOperations.env_transfer topology
    (correlation.trans (PaddedEcho.run_corr T κ ∅ N.history).symm) rfl runValid,
    topology,correlation⟩

theorem environment_iff_same_sequential {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {M N : Model (signature V) P}
    (mt : M.learner = T) (mc : corrOf (symbols 0).toBase M = κ)
    (nt : N.learner = T) (nc : corrOf (symbols 0).toBase N = κ)
    (same : ∀ p, isSequential p M.history.val ↔ isSequential p N.history.val) :
    Environment B T κ 0 M ↔ Environment B T κ 0 N :=
  ⟨fun he => environment_of_sequential_mono exposure stable he nt nc (fun p => (same p).mp),
   fun he => environment_of_sequential_mono exposure stable he mt mc (fun p => (same p).mpr)⟩

/-- Two distinct malformed labels provide an exposure witness without a value
inhabitant and without creating a proposal or a delivery. -/
def forkWorld (p : P) (side : Bool) : World P (signature V).EventType :=
  (p, .some ⟨if side then .echo else .propose, []⟩, PreHistory.empty)

def forkList (participants : List P) (profile : P → Bool) :
    List (World P (signature V).EventType) :=
  participants.flatMap fun p =>
    if profile p then [] else [forkWorld p false, forkWorld p true]

omit [Nonempty P] in
theorem mem_forkList {participants : List P} {profile : P → Bool}
    {w : World P (signature V).EventType} :
    w ∈ forkList participants profile ↔
      ∃ p ∈ participants, profile p = false ∧
        (w = forkWorld p false ∨ w = forkWorld p true) := by
  simp only [forkList, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hw⟩
    cases he : profile p with
    | false =>
      exact ⟨p, hp, he, by simpa [he] using hw⟩
    | true => simp [he] at hw
  · rintro ⟨p, hp, he, hw⟩
    exact ⟨p, hp, by simpa [he] using hw⟩

omit [Nonempty P] in
theorem forkList_time {participants : List P} {profile : P → Bool}
    {w : World P (signature V).EventType} (hw : w ∈ forkList participants profile) :
    w.time = PreHistory.empty := by
  obtain ⟨_, _, _, rfl | rfl⟩ := mem_forkList.mp hw <;> rfl

/-- One canonical finite history for each Boolean sequentiality profile. -/
def canonical (participants : List P) (profile : P → Bool) : History P (signature V).EventType :=
  ⟨.mk (forkList participants profile), hered_of_closed _
    (by intro w hw u hu; rw [forkList_time hw] at hu; cases hu)
    (by intro w hw; rw [forkList_time hw]; exact emptyHist.hered)⟩

omit [Nonempty P] in
theorem canonical_initial (participants : List P) (profile : P → Bool) :
    InitialHistoryDepth.Initial (canonical (V := V) participants profile).val :=
  fun _ hw => forkList_time hw

omit [Nonempty P] in
theorem canonical_length_le (participants : List P) (profile : P → Bool) :
    (canonical (V := V) participants profile).val.toList.length ≤ 2 * participants.length := by
  change (forkList participants profile).length ≤ 2 * participants.length
  induction participants with
  | nil => simp [forkList]
  | cons p ps ih =>
    simp only [forkList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    cases profile p <;> simp only [Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil] <;> omega

omit [Nonempty P] in
theorem canonical_sequential (participants : List P) (allP : ∀ p, p ∈ participants)
    (profile : P → Bool) (p : P) :
    isSequential p (canonical (V := V) participants profile).val ↔ profile p = true := by
  constructor
  · intro seq
    cases he : profile p with
    | true => rfl
    | false =>
      have left : forkWorld (V := V) p false ∈ (canonical participants profile).val :=
        mem_forkList.mpr ⟨p, allP p, he, Or.inl rfl⟩
      have right : forkWorld (V := V) p true ∈ (canonical participants profile).val :=
        mem_forkList.mpr ⟨p, allP p, he, Or.inr rfl⟩
      rcases seq _ _ left right rfl rfl with before | after | same
      · cases before
      · cases after
      · have eq := congrArg World.event same
        cases eq
  · intro hp w u hw _ wp _
    obtain ⟨q, _, hq, eq | eq⟩ := mem_forkList.mp hw
    all_goals
      have pq : p = q := wp.symm.trans (congrArg World.place eq)
      rw [pq, hq] at hp
      cases hp

theorem canonical_environment_iff {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (profile : P → Bool) {M : Model (signature V) P}
    (topology : M.learner = T) (correlation : corrOf (symbols 0).toBase M = κ)
    (same : ∀ p, isSequential p M.history.val ↔ profile p = true) :
    Environment B T κ 0 M ↔
      Environment B T κ 0 (PaddedEcho.run T κ ∅ (canonical participants profile)) :=
  environment_iff_same_sequential exposure stable topology correlation rfl
    (PaddedEcho.run_corr ..)
    (fun p => (same p).trans (canonical_sequential participants allP profile p).symm)

/-- A finite list of quorum bases suffices for every intersection test. -/
structure QuorumBasis (T : Topology (signature V) P) (bases : V → List (List P)) : Prop where
  sound : ∀ a Q, Q ∈ bases a → (fun p => p ∈ Q) ∈ (T a).quorums
  covers : ∀ a Q, Q ∈ (T a).quorums →
    ∃ R ∈ bases a, ∀ p ∈ R, p ∈ Q

def TimeClauses (bases : V → List (List P)) (κ : Correlation (signature V) P)
    (h : PreHistory P (signature V).EventType) : Prop :=
  (∀ p a b, κ p h a b → κ p h b a) ∧
  (∀ p a b c, κ p h a b → κ p h b c → κ p h a c) ∧
  ∀ p a b, κ p h a b → ∀ Q ∈ bases a, ∀ R ∈ bases b,
    ∃ q ∈ Q, q ∈ R ∧ isSequential q h

def InitialClauses (bases : V → List (List P)) (κ : Correlation (signature V) P)
    (B : V → Nat) (H : History P (signature V).EventType) : Prop :=
  TimeClauses bases κ PreHistory.empty ∧ TimeClauses bases κ H.val ∧
  (∀ p u, u ∈ H.val → ∀ a b, κ p H.val a b → κ u.place u.time a b) ∧
  ∀ a, B a = 0 → ∀ u ∈ H.val, ∀ p b, κ u.place u.time a b ↔ κ p H.val a b

omit [Nonempty P] in
theorem empty_possible {H : History P (signature V).EventType}
    (initial : InitialHistoryDepth.Initial H.val) : PreHistory.empty ⪯ H.val := by
  cases he : H.val with
  | mk ws =>
    cases ws with
    | nil => exact Or.inr rfl
    | cons w ws =>
      have mem : w ∈ H.val := by rw [he]; exact List.mem_cons_self ..
      have before : World.time w ⪯ H.val := Or.inl (History.happensBefore_of_mem mem)
      rwa [initial w mem, he] at before

/-- Exact finite clauses for any history whose actual worlds have empty past.
No stability hypothesis is used in this local characterization. -/
theorem initial_environment_iff (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (H : History P (signature V).EventType)
    (initial : InitialHistoryDepth.Initial H.val) :
    Environment B T κ 0 (PaddedEcho.run T κ ∅ H) ↔ InitialClauses bases κ B H := by
  let M := PaddedEcho.run T κ ∅ H
  have corr (w : World P (signature V).EventType) (a b : V) :
      Correlated M (symbols 0).correlationSymb w a b ↔ κ w.place w.time a b := by
    change corrOf (symbols 0).toBase M w.place w.time a b ↔ _
    rw [show corrOf (symbols 0).toBase M = κ from PaddedEcho.run_corr ..]
  constructor
  · intro valid
    have localClauses (h : PreHistory P (signature V).EventType) (hp : h ⪯ H.val) :
        TimeClauses bases κ h := by
      refine ⟨?_, ?_, ?_⟩
      · intro p a b hab
        exact (corr (p, †, h) b a).mp
          (valid.1.1.correlationSymm (w := (p, †, h)) hp ((corr (p, †, h) a b).mpr hab))
      · intro p a b c hab hbc
        exact (corr (p, †, h) a c).mp
          (valid.1.1.correlationTrans (w := (p, †, h)) hp ((corr (p, †, h) a b).mpr hab)
            ((corr (p, †, h) b c).mpr hbc))
      · intro p a b hab Q hQ R hR
        obtain ⟨q, hq, seq⟩ := (sat_diamond_pair_iff M (p, †, h) a b Formula.seq).mp
          (valid.1.1.correlationSeq (w := (p, †, h)) hp ((corr (p, †, h) a b).mpr hab))
          (fun q => q ∈ Q) (basis.sound a Q hQ)
          (fun q => q ∈ R) (basis.sound b R hR)
        exact ⟨q, hq.1, hq.2, seq⟩
    refine ⟨localClauses _ (empty_possible initial),
      localClauses _ (PreHistory.happensBeforeEq_refl _), ?_, ?_⟩
    · intro p u hu a b hab
      exact (corr u a b).mp (valid.1.2 (w := finalWorld M p)
        (PreHistory.happensBeforeEq_refl _) ((corr _ a b).mpr hab) hu)
    · intro a zero u hu p b
      have same := (InitialHistoryDepth.budget_iff initial (symbols 0).correlationSymb a (B a)).mp
        (valid.1.1.depthBound_dominates a) zero u hu p
      exact (corr u a b).symm.trans ((Iff.of_eq (congrFun same b)).trans (corr _ a b))
  · rintro ⟨emptyClauses, finalClauses, monotone, budget⟩
    have atTime {h : PreHistory P (signature V).EventType} (hp : h ⪯ H.val) :
        TimeClauses bases κ h := by
      rcases InitialHistoryDepth.possible initial hp with rfl | rfl
      · exact emptyClauses
      · exact finalClauses
    have causal {w : World P (signature V).EventType} (hw : w.time ⪯ H.val)
        {a b : V} (hab : Correlated M (symbols 0).correlationSymb w a b)
        {u : World P (signature V).EventType} (hu : u ≪ w) :
        Correlated M (symbols 0).correlationSymb u a b := by
      rcases InitialHistoryDepth.possible initial hw with he | he
      · change u ∈ w.time at hu
        rw [he] at hu
        cases hu
      · apply (corr u a b).mpr
        exact monotone w.place u (he ▸ hu) a b (he ▸ (corr w a b).mp hab)
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, rfl, PaddedEcho.run_corr ..⟩
    · intro a
      apply (InitialHistoryDepth.budget_iff initial (symbols 0).correlationSymb a (B a)).mpr
      intro zero u hu p
      funext b
      exact propext ((corr u a b).trans
        ((budget a zero u hu p b).trans (corr (finalWorld M p) a b).symm))
    · intro w hw a b hab
      apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
      intro Q hQ R hR
      obtain ⟨Q₀, hQ₀, subQ⟩ := basis.covers a Q hQ
      obtain ⟨R₀, hR₀, subR⟩ := basis.covers b R hR
      obtain ⟨q, hqQ, hqR, seq⟩ := (atTime hw).2.2 w.place a b ((corr w a b).mp hab)
        Q₀ hQ₀ R₀ hR₀
      exact ⟨q, ⟨subQ q hqQ, subR q hqR⟩, seq⟩
    · intro w hw a b hab
      exact (corr w b a).mpr ((atTime hw).1 w.place a b ((corr w a b).mp hab))
    · intro w hw a b c hab hbc
      exact (corr w a c).mpr ((atTime hw).2.1 w.place a b c
        ((corr w a b).mp hab) ((corr w b c).mp hbc))
    · intro w hw a b hab u hu _
      exact causal hw hab hu
    · intro w hw a b hab u hu
      exact causal hw hab hu

section Executable

variable [DecidableEq P] [DecidableEq V]

abbrev Table (P V : Type) := P → (P → Bool) → V → V → Bool

/-- One true entry of a finite exposure truth table. Unlisted entries are false.
The sequential participant set is supplied as a finite list. -/
structure TableEntry (P V : Type) where
  observer : P
  sequential : List P
  leftLearner : V
  rightLearner : V

def fromRows (participants : List P) (rows : List (TableEntry P V)) : Table P V :=
  fun p profile a b => rows.any fun row => decide (
    row.observer = p ∧ row.leftLearner = a ∧ row.rightLearner = b ∧
      ∀ q ∈ participants, profile q = decide (q ∈ row.sequential))

omit [Nonempty P] in
theorem fromRows_spec (participants : List P) (rows : List (TableEntry P V))
    (p : P) (profile : P → Bool) (a b : V) :
    fromRows participants rows p profile a b = true ↔
      ∃ row ∈ rows, row.observer = p ∧ row.leftLearner = a ∧ row.rightLearner = b ∧
        ∀ q ∈ participants, profile q = decide (q ∈ row.sequential) := by
  simp only [fromRows, List.any_eq_true, decide_eq_true_eq]

def rowCheck (table : Table P V) (p : P)
    (h : PreHistory P (signature V).EventType) (a b : V) : Bool :=
  table p (fun q => HubFast.Executable.sequentialCheck q h) a b

def fromTable (table : Table P V) : Correlation (signature V) P :=
  fun p h a b => rowCheck table p h a b = true

omit [Nonempty P] in
private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

omit [Nonempty P] in
theorem table_exposure (table : Table P V) : ExposureBased (fromTable table) := by
  intro p h k same
  have profiles : (fun q => HubFast.Executable.sequentialCheck q h) =
      (fun q => HubFast.Executable.sequentialCheck q k) := by
    funext q
    exact bool_eq_of_true_iff ((HubFast.Executable.sequentialCheck_spec q h).trans
      ((same q).trans (HubFast.Executable.sequentialCheck_spec q k).symm))
  funext a b
  unfold fromTable rowCheck
  rw [profiles]

def timeCheck (participants : List P) (values : List V) (bases : V → List (List P))
    (table : Table P V) (h : PreHistory P (signature V).EventType) : Bool :=
  decide (
    (∀ p ∈ participants, ∀ a ∈ values, ∀ b ∈ values,
      rowCheck table p h a b = true → rowCheck table p h b a = true) ∧
    (∀ p ∈ participants, ∀ a ∈ values, ∀ b ∈ values, ∀ c ∈ values,
      rowCheck table p h a b = true → rowCheck table p h b c = true →
        rowCheck table p h a c = true) ∧
    ∀ p ∈ participants, ∀ a ∈ values, ∀ b ∈ values,
      rowCheck table p h a b = true → ∀ Q ∈ bases a, ∀ R ∈ bases b,
        ∃ q ∈ Q, q ∈ R ∧ HubFast.Executable.sequentialCheck q h = true)

omit [Nonempty P] in
private theorem forall_complete {A : Type} (xs : List A) (all : ∀ a, a ∈ xs)
    (test : A → Prop) : (∀ a ∈ xs, test a) ↔ ∀ a, test a :=
  ⟨fun h a => h a (all a), fun h a _ => h a⟩

omit [Nonempty P] in
theorem timeCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (bases : V → List (List P))
    (table : Table P V) (h : PreHistory P (signature V).EventType) :
    timeCheck participants values bases table h = true ↔ TimeClauses bases (fromTable table) h := by
  simp only [timeCheck, decide_eq_true_eq, forall_complete participants allP,
    forall_complete values allV, HubFast.Executable.sequentialCheck_spec, TimeClauses, fromTable]
  rfl

def initialCheck (participants : List P) (values : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (H : History P (signature V).EventType) : Bool :=
  timeCheck participants values bases table PreHistory.empty &&
    (timeCheck participants values bases table H.val &&
      (decide (∀ p ∈ participants, ∀ u ∈ H.val.toList, ∀ a ∈ values, ∀ b ∈ values,
        rowCheck table p H.val a b = true → rowCheck table u.place u.time a b = true) &&
       decide (∀ a ∈ values, B a = 0 → ∀ u ∈ H.val.toList, ∀ p ∈ participants, ∀ b ∈ values,
         rowCheck table u.place u.time a b = true ↔ rowCheck table p H.val a b = true)))

omit [Nonempty P] in
theorem initialCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (H : History P (signature V).EventType) :
    initialCheck participants values bases table B H = true ↔
      InitialClauses bases (fromTable table) B H := by
  simp only [initialCheck, Bool.and_eq_true, decide_eq_true_eq,
    timeCheck_spec participants allP values allV, forall_complete participants allP,
    forall_complete values allV, mem_toList, InitialClauses, fromTable]
  rfl

/-- A terminating test on one of the finitely many sequential profiles. -/
def canonicalCheck (participants : List P) (values : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (profile : P → Bool) : Bool :=
  initialCheck participants values bases table B (canonical participants profile)

theorem canonicalCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (profile : P → Bool) :
    canonicalCheck participants values bases table B profile = true ↔
      Environment B T (fromTable table) 0
        (PaddedEcho.run T (fromTable table) ∅ (canonical participants profile)) :=
  (initialCheck_spec participants allP values allV bases table B _).trans
    (initial_environment_iff T bases basis _ B _ (canonical_initial participants profile)).symm

/-- Evaluate a well-formed finite history by first computing its sequential profile. -/
def environmentCheck (participants : List P) (values : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (H : History P (signature V).EventType) : Bool :=
  canonicalCheck participants values bases table B
    (fun p => HubFast.Executable.sequentialCheck p H.val)

theorem environmentCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (M : Model (signature V) P) (topology : M.learner = T)
    (correlation : corrOf (symbols 0).toBase M = fromTable table) :
    environmentCheck participants values bases table B M.history = true ↔
      Environment B T (fromTable table) 0 M := by
  exact (canonicalCheck_spec T participants allP values allV bases basis table B _).trans
    (canonical_environment_iff (table_exposure table) stable participants allP _ topology correlation
      (fun p => (HubFast.Executable.sequentialCheck_spec p M.history.val).symm)).symm

/-- Enumerate Boolean profiles on the supplied participant list. -/
def profiles : List P → List (P → Bool)
  | [] => [fun _ => false]
  | p :: ps =>
    (profiles ps).map (fun s q => if q = p then false else s q) ++
    (profiles ps).map (fun s q => if q = p then true else s q)

omit [Nonempty P] [DecidableEq V] in
theorem profiles_length (participants : List P) :
    (profiles participants).length = 2 ^ participants.length := by
  induction participants with
  | nil => rfl
  | cons p ps ih =>
    simp only [profiles, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

omit [Nonempty P] [DecidableEq V] in
theorem profiles_complete_on (participants : List P) (profile : P → Bool) :
    ∃ s ∈ profiles participants, ∀ p ∈ participants, s p = profile p := by
  induction participants with
  | nil => exact ⟨fun _ => false, List.mem_singleton.mpr rfl, fun _ h => nomatch h⟩
  | cons p ps ih =>
    obtain ⟨s, hs, agree⟩ := ih
    let next : P → Bool := fun q => if q = p then profile p else s q
    have member : next ∈ profiles (p :: ps) := by
      cases he : profile p with
      | false =>
        apply List.mem_append.mpr
        exact Or.inl (List.mem_map.mpr ⟨s, hs, by simp only [next, he]⟩)
      | true =>
        apply List.mem_append.mpr
        exact Or.inr (List.mem_map.mpr ⟨s, hs, by simp only [next, he]⟩)
    refine ⟨next, member, ?_⟩
    intro q hq
    by_cases eq : q = p
    · subst q; simp [next]
    · rcases List.mem_cons.mp hq with same | hq
      · exact (eq same).elim
      · simpa only [next, ite_eq_right eq] using agree q hq

omit [Nonempty P] [DecidableEq V] in
theorem profiles_complete (participants : List P) (allP : ∀ p, p ∈ participants)
    (profile : P → Bool) : profile ∈ profiles participants := by
  obtain ⟨s, hs, agree⟩ := profiles_complete_on participants profile
  have same : s = profile := funext (fun p => agree p (allP p))
  exact same ▸ hs

/-- The entire accepted environment is tabulated by at most `2^n` profiles.
The stability premise is needed for its later interpretation on arbitrary
histories, not for computing this list. -/
def validProfiles (participants : List P) (values : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) : List (P → Bool) :=
  (profiles participants).filter (canonicalCheck participants values bases table B)

omit [Nonempty P] in
theorem validProfiles_length (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) :
    (validProfiles participants values bases table B).length ≤ 2 ^ participants.length := by
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (profiles_length participants))

omit [Nonempty P] in
theorem mem_validProfiles (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (bases : V → List (List P)) (table : Table P V)
    (B : V → Nat) (profile : P → Bool) :
    profile ∈ validProfiles participants values bases table B ↔
      canonicalCheck participants values bases table B profile = true := by
  exact ⟨fun h => (List.mem_filter.mp h).2,
    fun h => List.mem_filter.mpr ⟨profiles_complete participants allP profile, h⟩⟩

theorem finite_environment_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (M : Model (signature V) P) (topology : M.learner = T)
    (correlation : corrOf (symbols 0).toBase M = fromTable table) :
    (fun p => HubFast.Executable.sequentialCheck p M.history.val) ∈
        validProfiles participants values bases table B ↔
      Environment B T (fromTable table) 0 M :=
  (mem_validProfiles participants allP values bases table B _).trans
    (environmentCheck_spec T participants allP values allV bases basis table B stable M topology correlation)

/-- info: [[true, false, false], [true, false, true], [true, true, false], [true, true, true]] -/
#guard_msgs in
#eval (validProfiles (P := Fin 3) [0, 1, 2] (V := Fin 2) [0, 1]
  (fun _ => [[0, 1], [0, 2]]) (fun _ _ _ _ => true) (fun _ => 0)).map
    (fun s => [s 0, s 1, s 2])

/-- info: [[true, true, false], [true, true, true]] -/
#guard_msgs in
#eval (validProfiles (P := Fin 3) [0, 1, 2] (V := Fin 2) [0, 1]
  (fun _ => [[0, 1], [0, 2]]) (fun _ s a b => decide (a = b) || s 1) (fun _ => 0)).map
    (fun s => [s 0, s 1, s 2])

/-- info: [[true, false, false], [true, false, true], [true, true, false], [true, true, true]] -/
#guard_msgs in
#eval (validProfiles (P := Fin 3) [0, 1, 2] (V := Fin 2) [0, 1]
  (fun _ => [[0, 1], [0, 2]]) (fun _ s a b => decide (a = b) || s 1) (fun _ => 1)).map
    (fun s => [s 0, s 1, s 2])

/-- Literal finite input: the sole learner is correlated with itself at both
observers and all four sequential profiles. Its sole minimal quorum is `{0,1}`. -/
def exampleRows : List (TableEntry (Fin 2) (Fin 1)) :=
  [⟨0, [], 0, 0⟩, ⟨0, [0], 0, 0⟩, ⟨0, [1], 0, 0⟩, ⟨0, [0, 1], 0, 0⟩,
   ⟨1, [], 0, 0⟩, ⟨1, [0], 0, 0⟩, ⟨1, [1], 0, 0⟩, ⟨1, [0, 1], 0, 0⟩]

/-- info: [[false, true], [true, false], [true, true]] -/
#guard_msgs in
#eval (validProfiles [0, 1] [0] (fun _ => [[0, 1]])
  (fromRows [0, 1] exampleRows) (fun _ => 0)).map (fun s => [s 0, s 1])

end Executable

end ModalDistribution.LowerBound.ExposureProfileEnvironment
