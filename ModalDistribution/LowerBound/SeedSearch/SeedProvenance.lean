import ModalDistribution.LowerBound.SeedCompiler.SeedReadyParameters
import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # Proposal provenance forced by correctness in honest target cones

For total correlation and two possible payloads, an honest delivery cannot
have a proposal-free strict past. Otherwise append a different sole proposal
and complete with everybody live: Happy Termination contradicts the retained
delivery. In a one-proposal target cone, Agreement then identifies every
retained slow delivery with that proposal's payload.
-/

namespace ModalDistribution.LowerBound.SeedProvenance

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

/-- This provenance lemma uses only Agreement, Happy Termination, free
proposals, local closure, and ordinary completion. -/
theorem proposal_in_honest_delivery_past
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (total : ∀ p h a b, κ p h a b)
    (environment : ∀ N : Model (signature V) P, N.learner = T →
      corrOf (Base V) N = κ → (∀ p, isSequential p N.history.val) → Proto.env N)
    {a b v u : V} (inLearners : b ∈ learners) (different : v ≠ u)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (Base V) M = κ)
    {d : World P (Event V)} (member : d ∈ M.history.val)
    (delivery : d.event = .some ⟨.deliverSlow,[a,v]⟩) (honest : HonestCone d) :
    ∃ z, PaddedEcho.Proposed d.time z := by
  classical
  apply Classical.byContradiction
  intro absent
  let C := coneHist M.history d member
  have subC : C.val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ member) (M.history.time_subset member w)
  have noProposal (w : World P (Event V)) (hw : w ∈ C.val) (z : V)
      (label : w.event = .some ⟨.propose,[z]⟩) : False := by
    rcases mem_cone.mp hw with rfl | before
    · cases delivery.symm.trans label
    · exact absent ⟨z,w,before,label⟩
  let run (H : History P (Event V)) := PaddedEcho.run T κ ∅ H
  have corrRun (H : History P (Event V)) : corrOf (Base V) (run H) = κ :=
    PaddedEcho.run_corr ..
  have execC : run C ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    exact ⟨M,execution,topology,correlation.trans (corrRun C).symm,subC w hw⟩
  let p : P := Classical.ofNonempty
  let prop : World P (Event V) := (p,.some ⟨.propose,[u]⟩,C.val)
  let A := append C p (.some ⟨.propose,[u]⟩)
  have propA : prop ∈ A.val := append_mem ..
  have execA : run A ∈ Proto.executions := by
    apply Proto.propose_free (run C) (run A) execC rfl rfl prop u rfl
    intro w
    exact mem_append.trans Or.comm
  let obs : World P (Event V) := (p,†,A.val)
  let K := append A p †
  have obsK : obs ∈ K.val := append_mem ..
  have execK : run K ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw E label
    rcases mem_append.mp hw with rfl | hw
    · cases label
    · exact ⟨run A,execA,rfl,rfl,hw⟩
  have seqK (q : P) : isSequential q K.val :=
    append_sequential_iff.mpr (append_sequential_iff.mpr (honest q))
  have envK : Proto.env (run K) := environment _ rfl (corrRun K) seqK
  obtain ⟨N,execN,fairN,envN,topN,corrN,liveN,subN,fresh⟩ :=
    Proto.fair_completion (run K) execK envK Set.univ (fun q _ => seqK q)
  have everyone (q : P) : IsLive (Base V) N q N.history.val := (liveN q _).mpr trivial
  have propN : prop ∈ N.history.val := subN prop (append_subset _ _ _ prop propA)
  have obsN : obs ∈ N.history.val := subN obs obsK
  have uniqueN {w : World P (Event V)} (hw : w ∈ N.history.val) {z : V}
      (label : w.event = .some ⟨.propose,[z]⟩) : z = u := by
    by_cases old : w ∈ K.val
    · rcases mem_append.mp old with rfl | old
      · cases label
      · rcases mem_append.mp old with rfl | old
        · have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj label)).symm
          simp at hs
          exact hs
        · exact (noProposal w old z label).elim
    · exact ((fresh w hw old).2 z label).elim
  obtain ⟨Q,hQ⟩ := (T b).nonempty
  have quorumN : Q ∈ (N.learner b).quorums := by rw [topN]; exact hQ
  obtain ⟨e,he,_,delivered⟩ := correct.2.1 N execN envN fairN b u inLearners
    ⟨Q,quorumN,fun q _ => everyone q⟩
    ⟨u,⟨prop,propN,ofEvent_iff.mpr ⟨rfl,propN⟩⟩,
      fun z ⟨w,hw,label⟩ => uniqueN hw (ofEvent_iff.mp label).1⟩
    ⟨obs,obsN,(liveN p _).mpr trivial,prop,propA,ofEvent_iff.mpr ⟨rfl,propN⟩⟩
    p (everyone p)
  have dN : d ∈ N.history.val := subN d (append_subset _ _ _ d
    (append_subset _ _ _ d (mem_cone.mpr (Or.inl rfl))))
  exact different (correct.1 N execN envN a b v u
    (fun q => by
      change corrOf (Base V) N q N.history.val a b
      rw [corrN.trans (corrRun K)]
      exact total ..)
    ⟨d,dN,ofEvent_iff.mpr ⟨delivery,dN⟩⟩ ⟨e,he,delivered⟩)

/-- Every slow delivery in an honest target cone has its delivered payload
proposed in its strict past. No backward rule for the original protocol is
assumed. -/
theorem target_cone_input
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0) (total : ∀ p h a b, κ p h a b)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions) (valid : Proto.env M)
    {a v u : V} (inLearners : a ∈ learners) (different : v ≠ u)
    (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose,[z]⟩ → z = v)
    {d : World P (Event V)} (member : d ∈ M.history.val)
    (delivery : d.event = .some ⟨.deliverSlow,[a,v]⟩) (honest : HonestCone d) :
    ∀ t ∈ cone d, ∀ b z, t.event = .some ⟨.deliverSlow,[b,z]⟩ →
      PaddedEcho.Proposed t.time z := by
  have admitted : Environment B T κ 0 M := environment ▸ valid
  let C := coneHist M.history d member
  have subC : C.val ⊆ M.history.val := by
    intro t ht
    exact (mem_cone.mp ht).elim (fun eq => eq ▸ member) (M.history.time_subset member t)
  intro t ht b z label
  have tM := subC t ht
  have same : z = v := correct.1 M execution valid b a z v
    (fun p => by
      change corrOf (Base V) M p M.history.val b a
      rw [admitted.2.2]
      exact total ..)
    ⟨t,tM,ofEvent_iff.mpr ⟨label,tM⟩⟩ ⟨d,member,ofEvent_iff.mpr ⟨delivery,member⟩⟩
  subst z
  have honestT : HonestCone t := by
    intro p
    apply isSequential_of_events_in (H' := C.val) _ (honest p)
    intro s hs _
    exact (mem_cone.mp hs).elim (fun eq => eq ▸ ht) (C.time_subset ht s)
  obtain ⟨z,s,hs,proposal⟩ := proposal_in_honest_delivery_past Proto correct T κ total
    (fun N topology correlation seq => environment ▸
      ExposureProfileEnvironment.environment_of_sequential_mono exposure stable admitted
        topology correlation (fun p _ => seq p))
    inLearners different execution admitted.2.1 admitted.2.2 tM label honestT
  have value := unique s (M.history.time_subset tM s hs) z proposal
  exact ⟨s,hs,value ▸ proposal⟩

omit [Nonempty P] in
/-- A well-formed seed history assembled from source cones inherits their
proposal provenance, independently of overlap between cones. -/
theorem seedInput_of_cover (F : History P (Event V))
    (covers : ∀ t ∈ F.val, ∃ d : World P (Event V), t ∈ cone d ∧
      ∀ s ∈ cone d, ∀ a v, s.event = .some ⟨.deliverSlow,[a,v]⟩ →
        PaddedEcho.Proposed s.time v) : SeedReady.SeedInput F := by
  intro t ht a v label
  obtain ⟨d,member,input⟩ := covers t ht
  exact input t member a v label

/-- info: 'ModalDistribution.LowerBound.SeedProvenance.target_cone_input' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_cone_input

end ModalDistribution.LowerBound.SeedProvenance
