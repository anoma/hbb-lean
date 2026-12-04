import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileOrder

/-! # A quorum obstruction to depth-two delivery

Fix a set `S` whose sequentiality suffices for the protocol environment.
If a depth-two delivery follows the unique proposal, every quorum of a
protected correlated learner must meet `S` at the proposal author or the
delivery author. The proof permits arbitrary initial auxiliary tuples.

Retain those initial tuples, propose an opposing value from within the
quorum, and complete with precisely that quorum live. Grafting back the old
delivery can expose only the proposal and delivery authors that belong to
the live quorum. This gives a necessary finite test, not a sufficient
condition for protocol extension.
-/

namespace ModalDistribution.LowerBound.DepthTwoQuorumObstruction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction
  (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Event (V : Type) := (signature V).EventType
abbrev Base (V : Type) := (symbols (V := V) 0).toBase

/-- A profile-wise obstruction using only Agreement, Happy Termination, and
ordinary completion. `S` need not be the exact final sequential profile. -/
theorem lower_of_profile
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (S : Set P)
    (environment : ∀ N : Model (signature V) P, N.learner = T →
      corrOf (Base V) N = κ →
      (∀ p ∈ S, isSequential p N.history.val) → Proto.env N)
    {a b v u : V} (goodLearner : b ∈ learners) (different : v ≠ u)
    (edge : ∀ H : History P (Event V),
      (∀ p ∈ S, isSequential p H.val) → ∀ p, κ p H.val a b)
    {R : Set P} (quorum : R ∈ (T b).quorums)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (Base V) M = κ)
    {s d : World P (Event V)}
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose, [z]⟩ → w = s)
    (member : d ∈ M.history.val) (delivery : ⟪d⟫ ⊨[M] (Base V).deliver a v)
    (honest : HonestCone d)
    (disjoint : ∀ p ∈ S, p ∈ R → p ≠ s.place ∧ p ≠ d.place) :
    3 ≤ worldDepth d := by
  classical
  apply Classical.byContradiction
  intro shallow
  let C := coneHist M.history d member
  have subC : C.val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun h => h ▸ member) (M.history.time_subset member w)
  have initial {w : World P (Event V)} (hw : w ∈ C.val) (hne : w ≠ d) :
      ∀ z, ¬ z ≪ w := by
    intro z hz
    have before := (mem_cone.mp hw).resolve_left hne
    have h1 := worldDepth_pos z
    have h2 := worldDepth_lt_of_accessible hz
    have h3 := worldDepth_lt_of_accessible before
    omega
  let keep : World P (Event V) → Prop :=
    fun w => w ≠ d ∧ ∀ z, w.event ≠ .some ⟨.propose, [z]⟩
  have down : ∀ w ∈ C.val, keep w → ∀ z, z ≪ w → keep z := by
    intro w hw hk z hz
    exact (initial hw hk.1 z hz).elim
  let A := filterHist C keep down
  have subA : A.val ⊆ M.history.val :=
    fun w hw => subC w (mem_filterHist.mp hw).1
  have seqA (p : P) : isSequential p A.val :=
    isSequential_of_events_in (fun _ hw _ => (mem_filterHist.mp hw).1) (honest p)
  have oldLive {p : P} (ps : p ∈ S) (pr : p ∈ R)
      {w : World P (Event V)} (hw : w ∈ C.val) (wp : w.place = p) : w ∈ A.val := by
    apply mem_filterHist.mpr
    refine ⟨hw, ?_, ?_⟩
    · intro eq
      exact (disjoint p ps pr).2 (wp.symm.trans (congrArg World.place eq))
    · intro z hz
      exact (disjoint p ps pr).1
        (wp.symm.trans (congrArg World.place (unique w (subC w hw) z hz)))
  obtain ⟨r, hr⟩ := Semifilter.quorum_nonempty quorum
  let run (H : History P (Event V)) := PaddedEcho.run T κ ∅ H
  have corrRun (H : History P (Event V)) : corrOf (Base V) (run H) = κ :=
    PaddedEcho.run_corr ..
  have execA : run A ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    exact ⟨M, execution, topology, correlation.trans (corrRun A).symm, subA w hw⟩
  let prop : World P (Event V) := (r, .some ⟨.propose, [u]⟩, A.val)
  let B := append A r (.some ⟨.propose, [u]⟩)
  have propB : prop ∈ B.val := append_mem ..
  have execB : run B ∈ Proto.executions := by
    apply Proto.propose_free (run A) (run B) execA rfl rfl prop u rfl
    intro w
    exact mem_append.trans Or.comm
  let obs : World P (Event V) := (r, †, B.val)
  let K := append B r †
  have obsK : obs ∈ K.val := append_mem ..
  have execK : run K ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw E he
    rcases mem_append.mp hw with rfl | hw
    · cases he
    · exact ⟨run B, execB, rfl, rfl, hw⟩
  have seqK (p : P) : isSequential p K.val :=
    append_sequential_iff.mpr (append_sequential_iff.mpr (seqA p))
  have envK : Proto.env (run K) := environment _ rfl (corrRun K) (fun p _ => seqK p)
  obtain ⟨N, execN, fairN, envN, topN, corrN, liveN, subN, newN⟩ :=
    Proto.fair_completion (run K) execK envK R (fun p _ => seqK p)
  have rLive : IsLive (Base V) N r N.history.val := (liveN r _).mpr hr
  have hkN : corrOf (Base V) N = κ := corrN.trans (corrRun K)
  have propN : prop ∈ N.history.val := subN prop (append_subset _ _ _ prop propB)
  have obsN : obs ∈ N.history.val := subN obs obsK
  have uniqueN {w : World P (Event V)} (hw : w ∈ N.history.val) {z : V}
      (hz : w.event = .some ⟨.propose, [z]⟩) : z = u := by
    by_cases old : w ∈ K.val
    · rcases mem_append.mp old with rfl | hw
      · cases hz
      · rcases mem_append.mp hw with rfl | hw
        · have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hz)).symm
          simp at hs
          exact hs
        · exact ((mem_filterHist.mp hw).2.2 z hz).elim
    · exact ((newN w hw old).2 z hz).elim
  have quorumN : R ∈ (N.learner b).quorums := by rw [topN]; exact quorum
  obtain ⟨e, he, _, delivered⟩ := correct.2.1 N execN envN fairN b u goodLearner
    ⟨R, quorumN, fun p hp => (liveN p _).mpr hp⟩
    ⟨u, ⟨prop, propN, ofEvent_iff.mpr ⟨rfl, propN⟩⟩,
      fun z ⟨w, hw, hwE⟩ => uniqueN hw (ofEvent_iff.mp hwE).1⟩
    ⟨obs, obsN, (liveN r _).mpr hr, prop, propB, ofEvent_iff.mpr ⟨rfl, propN⟩⟩ r rLive
  let F := unionHist N.history C
  have execF : run F ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases mem_unionHist.mp hw with hw | hw
    · exact ⟨N, execN, topN, hkN.trans (corrRun F).symm, hw⟩
    · exact ⟨M, execution, topology, correlation.trans (corrRun F).symm, subC w hw⟩
  have outsideK {w : World P (Event V)} (hw : w ∈ K.val) (outside : w.place ∉ R) :
      w ∈ A.val := by
    rcases mem_append.mp hw with rfl | hw
    · exact (outside hr).elim
    · rcases mem_append.mp hw with rfl | hw
      · exact (outside hr).elim
      · exact hw
  have seqF (p : P) (ps : p ∈ S) : isSequential p F.val := by
    by_cases pr : p ∈ R
    · apply isSequential_of_events_in (H' := N.history.val) _
        (Proto.fair_sequential N fairN p ((liveN p _).mpr pr))
      intro w hw wp
      rcases mem_unionHist.mp hw with hw | hw
      · exact hw
      · exact subN w (append_subset _ _ _ w
          (append_subset _ _ _ w (oldLive ps pr hw wp)))
    · apply isSequential_of_events_in (H' := C.val) _ (honest p)
      intro w hw wp
      rcases mem_unionHist.mp hw with hw | hw
      · have outside : w.place ∉ R := by simpa only [wp] using pr
        by_cases old : w ∈ K.val
        · exact (mem_filterHist.mp (outsideK old outside)).1
        · exact (outside (newN w hw old).1).elim
      · exact hw
  have envF : Proto.env (run F) := environment _ rfl (corrRun F) seqF
  have correlatedF (p : P) : Correlated (run F) (Base V).correlationSymb
      (finalWorld (run F) p) a b := by
    change corrOf (Base V) (run F) p F.val a b
    rw [corrRun]
    exact edge F seqF p
  have hdF : d ∈ F.val := mem_unionHist.mpr (Or.inr (mem_cone.mpr (Or.inl rfl)))
  have heF : e ∈ F.val := mem_unionHist.mpr (Or.inl he)
  exact different (correct.1 _ execF envF a b v u correlatedF
    ⟨d, hdF, ofEvent_transfer delivery hdF⟩ ⟨e, heF, ofEvent_transfer delivered heF⟩)

/-- The obstruction on the original exposure-based standard environment.
The correlation edge is required only at one admitted source profile. -/
theorem exposure_lower
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ)
    (stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (environment : Proto.env = HBB4.HeterogeneousRecovery.Concrete.Environment B T κ 0)
    {A : Model (signature V) P}
    (admitted : HBB4.HeterogeneousRecovery.Concrete.Environment B T κ 0 A)
    {a b v u : V} (goodLearner : b ∈ learners) (different : v ≠ u)
    {observer : P} (edge : κ observer A.history.val a b)
    {R : Set P} (quorum : R ∈ (T b).quorums)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (Base V) M = κ)
    {s d : World P (Event V)}
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose, [z]⟩ → w = s)
    (member : d ∈ M.history.val) (delivery : ⟪d⟫ ⊨[M] (Base V).deliver a v)
    (honest : HonestCone d)
    (disjoint : ∀ p, isSequential p A.history.val → p ∈ R →
      p ≠ s.place ∧ p ≠ d.place) :
    3 ≤ worldDepth d := by
  apply lower_of_profile Proto correct T κ (fun p => isSequential p A.history.val)
    (fun N nt nc keep => environment ▸
      ExposureProfileEnvironment.environment_of_sequential_mono exposure stable admitted nt nc keep)
    goodLearner different
    (fun H keep p => ExposureProfileOrder.correlation_of_sequential_mono exposure stable
      participants allP admitted keep observer p edge)
    quorum execution topology correlation unique member delivery honest disjoint

/-- Every protected correlated quorum must meet an admitted sequential profile
at the proposer or the deliverer of a depth-at-most-two honest delivery. -/
theorem exposure_author_pair_hits_quorum
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ)
    (stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (environment : Proto.env = HBB4.HeterogeneousRecovery.Concrete.Environment B T κ 0)
    {A : Model (signature V) P}
    (admitted : HBB4.HeterogeneousRecovery.Concrete.Environment B T κ 0 A)
    {a b v u : V} (goodLearner : b ∈ learners) (different : v ≠ u)
    {observer : P} (edge : κ observer A.history.val a b)
    {R : Set P} (quorum : R ∈ (T b).quorums)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (Base V) M = κ)
    {s d : World P (Event V)}
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose, [z]⟩ → w = s)
    (member : d ∈ M.history.val) (delivery : ⟪d⟫ ⊨[M] (Base V).deliver a v)
    (honest : HonestCone d) (depth : worldDepth d ≤ 2) :
    ∃ p, isSequential p A.history.val ∧ p ∈ R ∧ (p = s.place ∨ p = d.place) := by
  classical
  apply Classical.byContradiction
  intro missing
  have disjoint (p : P) (ps : isSequential p A.history.val) (pr : p ∈ R) :
      p ≠ s.place ∧ p ≠ d.place :=
    ⟨fun eq => missing ⟨p, ps, pr, Or.inl eq⟩,
     fun eq => missing ⟨p, ps, pr, Or.inr eq⟩⟩
  have lower := exposure_lower Proto correct exposure stable participants allP environment
    admitted goodLearner different edge quorum execution topology correlation unique member
    delivery honest disjoint
  omega

namespace Executable

open ExposureProfileEnvironment

variable [DecidableEq P] [DecidableEq V]

/-- A necessary finite test for a depth-two proposal/delivery author pair.
It checks every admitted profile and every listed protected quorum basis. -/
def pairCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (a : V) (proposer deliverer : P) : Bool :=
  (validProfiles participants values bases table B).all fun profile =>
    decide (∀ observer ∈ participants, ∀ b ∈ learners,
      rowCheck table observer (canonical participants profile).val a b = true →
      ∀ R ∈ bases b, ∃ p ∈ R,
        profile p = true ∧ (p = proposer ∨ p = deliverer))

omit [Nonempty P] in
theorem pairCheck_spec (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (a : V) (proposer deliverer : P) :
    pairCheck participants values learners bases table B a proposer deliverer = true ↔
      ∀ profile ∈ validProfiles participants values bases table B,
        ∀ observer ∈ participants, ∀ b ∈ learners,
          rowCheck table observer (canonical participants profile).val a b = true →
          ∀ R ∈ bases b, ∃ p ∈ R,
            profile p = true ∧ (p = proposer ∨ p = deliverer) := by
  simp only [pairCheck, List.all_eq_true, decide_eq_true_eq]

/-- The finite check is necessary for every honest depth-two delivery of a
value having an opposing payload in the same fixed value sort. -/
theorem pairCheck_of_delivery
    (Proto : Protocol (signature V) P (Base V)) {Λ : Set V}
    (correct : HBB4.Local.CorrectOn Proto Λ)
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (learners : List V) (listed : ∀ b ∈ learners, b ∈ Λ)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat)
    (stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable T (fromTable table) B)
    (environment : Proto.env =
      HBB4.HeterogeneousRecovery.Concrete.Environment B T (fromTable table) 0)
    {a v u : V} (different : v ≠ u)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (Base V) M = fromTable table)
    {s d : World P (Event V)}
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose, [z]⟩ → w = s)
    (member : d ∈ M.history.val) (delivery : ⟪d⟫ ⊨[M] (Base V).deliver a v)
    (honest : HonestCone d) (depth : worldDepth d ≤ 2) :
    pairCheck participants values learners bases table B a s.place d.place = true := by
  apply (pairCheck_spec ..).mpr
  intro profile hp observer _ b hb edge R hr
  let A := PaddedEcho.run T (fromTable table) ∅ (canonical participants profile)
  have admitted : HBB4.HeterogeneousRecovery.Concrete.Environment B T (fromTable table) 0 A :=
    (canonicalCheck_spec T participants allP values allV bases basis table B profile).mp
      ((mem_validProfiles participants allP values bases table B profile).mp hp)
  obtain ⟨p, ps, pr, pair⟩ := exposure_author_pair_hits_quorum Proto correct
    (table_exposure table) stable participants allP environment admitted
    (listed b hb) different (observer := observer) edge (basis.sound b R hr)
    execution topology correlation unique member delivery honest depth
  exact ⟨p, pr, (canonical_sequential participants allP profile p).mp ps, pair⟩

/-- Candidate proposal authors after applying the necessary pair test.
An empty list excludes depth two for a target with this delivery author. -/
def candidateAuthors (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (a : V) (deliverer : P) : List P :=
  participants.filter fun proposer =>
    decide (proposer ≠ deliverer) &&
      pairCheck participants values learners bases table B a proposer deliverer

/- Principal `{0,1}`: the outside delivery author has no candidate proposer. -/
/-- info: [[1], [0], []] -/
#guard_msgs in
#eval ([0, 1, 2] : List (Fin 3)).map fun q =>
  candidateAuthors [0, 1, 2] ([0, 1] : List (Fin 2)) [0, 1]
    (fun _ => [[0, 1]]) (fun _ _ _ _ => true) (fun _ => 0) 0 q

/- The compulsory-hub star passes at every delivery author. -/
/-- info: [[1, 2], [0], [0]] -/
#guard_msgs in
#eval ([0, 1, 2] : List (Fin 3)).map fun q =>
  candidateAuthors [0, 1, 2] ([0, 1] : List (Fin 2)) [0, 1]
    (fun _ => [[0, 1], [0, 2]]) (fun _ _ _ _ => true) (fun _ => 0) 0 q

/- The triangle also passes: the pair test is not sufficient. -/
/-- info: [[1, 2], [0, 2], [0, 1]] -/
#guard_msgs in
#eval ([0, 1, 2] : List (Fin 3)).map fun q =>
  candidateAuthors [0, 1, 2] ([0, 1] : List (Fin 2)) [0, 1]
    (fun _ => [[0, 1], [0, 2], [1, 2]]) (fun _ _ _ _ => true) (fun _ => 0) 0 q

end Executable

end ModalDistribution.LowerBound.DepthTwoQuorumObstruction
