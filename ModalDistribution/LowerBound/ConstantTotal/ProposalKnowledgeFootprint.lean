import ModalDistribution.LowerBound.ConstantTotal.DepthTwoQuorumObstruction

/-! # Proposal-dependent authors must meet every correlated live quorum

The source witness may have arbitrary depth and arbitrary auxiliary labels.
For every admitted sequential profile and every protected correlated quorum,
some sequential member of that quorum authored either the unique proposal
itself or an event whose strict past includes that proposal. The proof uses
only ordinary completion, Agreement and Happy Termination.
-/

namespace ModalDistribution.LowerBound.ProposalKnowledgeFootprint

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction
  (append mem_append append_subset append_mem append_sequential_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Event (V : Type) := (signature V).EventType
abbrev Base (V : Type) := (symbols (V := V) 0).toBase

/-- An author contributes either the proposal tuple or a tuple that has that
exact proposal tuple in its strict past. Auxiliary actions before the proposal
do not satisfy this predicate. -/
def Author (s d : World P (Event V)) (p : P) : Prop :=
  ∃ w ∈ cone d, w.place = p ∧ (w = s ∨ s ≪ w)

/-- A profile-wise necessary condition, with no bound on the source depth. -/
theorem quorum_hits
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
      w.event = .some ⟨.propose,[z]⟩ → w = s)
    (member : d ∈ M.history.val) (delivery : ⟪d⟫ ⊨[M] (Base V).deliver a v)
    (honest : HonestCone d) :
    ∃ p, p ∈ S ∧ p ∈ R ∧ Author s d p := by
  classical
  apply Classical.byContradiction
  intro missing
  let C := coneHist M.history d member
  have subC : C.val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun h => h ▸ member) (M.history.time_subset member w)
  let keep : World P (Event V) → Prop := fun w => w ≠ s ∧ ¬ s ≪ w
  have down : ∀ w ∈ C.val, keep w → ∀ z, z ≪ w → keep z := by
    intro w hw kept z before
    constructor
    · intro same
      subst z
      exact kept.2 before
    · intro earlier
      exact kept.2 (accessible_trans (M.time_le_of_mem (subC w hw)) earlier before)
  let A := filterHist C keep down
  have subA : A.val ⊆ M.history.val :=
    fun w hw => subC w (mem_filterHist.mp hw).1
  have seqA (p : P) : isSequential p A.val :=
    isSequential_of_events_in (fun _ hw _ => (mem_filterHist.mp hw).1) (honest p)
  have noProposal {w : World P (Event V)} (hw : w ∈ A.val) (z : V)
      (label : w.event = .some ⟨.propose,[z]⟩) : False :=
    (mem_filterHist.mp hw).2.1 (unique w (subA w hw) z label)
  have oldLive {p : P} (ps : p ∈ S) (pr : p ∈ R)
      {w : World P (Event V)} (hw : w ∈ C.val) (wp : w.place = p) : w ∈ A.val := by
    apply mem_filterHist.mpr
    refine ⟨hw,?_,?_⟩
    · intro same
      exact missing ⟨p,ps,pr,w,hw,wp,Or.inl same⟩
    · intro before
      exact missing ⟨p,ps,pr,w,hw,wp,Or.inr before⟩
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
        · exact (noProposal hw z hz).elim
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

/-- On the original exposure environment, the reference profile can be any
admitted profile. Only its sequential participants are required to remain
sequential in the comparison execution. -/
theorem exposure_quorum_hits
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (environment : Proto.env = Environment B T κ 0)
    {A : Model (signature V) P} (admitted : Environment B T κ 0 A)
    {a b v u : V} (goodLearner : b ∈ learners) (different : v ≠ u)
    {observer : P} (edge : κ observer A.history.val a b)
    {R : Set P} (quorum : R ∈ (T b).quorums)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (Base V) M = κ)
    {s d : World P (Event V)}
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose,[z]⟩ → w = s)
    (member : d ∈ M.history.val) (delivery : ⟪d⟫ ⊨[M] (Base V).deliver a v)
    (honest : HonestCone d) :
    ∃ p, isSequential p A.history.val ∧ p ∈ R ∧ Author s d p :=
  quorum_hits Proto correct T κ (fun p => isSequential p A.history.val)
    (fun _ nt nc keep => environment ▸
      ExposureProfileEnvironment.environment_of_sequential_mono exposure stable admitted nt nc keep)
    goodLearner different
    (fun _ keep p => ExposureProfileOrder.correlation_of_sequential_mono exposure stable
      participants allP admitted keep observer p edge)
    quorum execution topology correlation unique member delivery honest

omit [Nonempty P] in
/-- At depth two, the general set of proposal-dependent authors reduces to
the proposer and the deliverer. -/
theorem author_at_depth_two {s d : World P (Event V)} {p : P}
    (shallow : worldDepth d ≤ 2) (author : Author s d p) : p = s.place ∨ p = d.place := by
  obtain ⟨w,member,place,related⟩ := author
  rcases mem_cone.mp member with rfl | before
  · exact Or.inr place.symm
  · rcases related with rfl | earlier
    · exact Or.inl place.symm
    · have first := worldDepth_pos s
      have second := worldDepth_lt_of_accessible earlier
      have third := worldDepth_lt_of_accessible before
      omega

/-- info: 'ModalDistribution.LowerBound.ProposalKnowledgeFootprint.exposure_quorum_hits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exposure_quorum_hits

end ModalDistribution.LowerBound.ProposalKnowledgeFootprint
