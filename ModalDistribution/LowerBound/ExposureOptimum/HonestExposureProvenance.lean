import ModalDistribution.LowerBound.SeedCompiler.SeedClassProvenance

/-! # Proposal provenance from honest cones under changing exposure rows

The comparison executions are all-live and remain fully sequential. Their
exposure relation is therefore the empty-history relation. No fixed-row or
SoundRows assumption is needed. Only seed learners related at the empty
history to a protected learner require proposal provenance.
-/

namespace ModalDistribution.LowerBound.HonestExposureProvenance

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction
  (append mem_append append_subset append_mem append_sequential_iff)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedProvenance (Event Base)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def EmptyRelated (κ : Correlation (signature V) P) (a b : V) : Prop :=
  ∀ p, κ p emptyHist.val a b

def SeedInput (κ : Correlation (signature V) P)
    (F : History P (Event V)) (learners : Set V) : Prop :=
  ∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    (∃ b ∈ learners, EmptyRelated κ a b) → PaddedEcho.Proposed d.time v

theorem emptyRelated_of_edge {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {p : P} {a b : V} (edge : κ p M.history.val a b) : EmptyRelated κ a b := by
  intro q
  exact ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
    valid (H := emptyHist) (fun _ _ _ _ impossible => (mem_emptyHist _ impossible).elim) p q edge

theorem SeedInput.proposed_of_edge {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {F : History P (Event V)} {learners : Set V} (input : SeedInput κ F learners)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {d : World P (Event V)} (member : d ∈ F.val) {a b v : V}
    (label : d.event = .some ⟨.deliverSlow,[a,v]⟩) (learner : b ∈ learners)
    {p : P} (edge : κ p M.history.val a b) : PaddedEcho.Proposed d.time v :=
  input d member a v label ⟨b,learner,emptyRelated_of_edge exposure stable participants allP valid edge⟩

theorem proposal_exists
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (environment : ∀ N : Model (signature V) P, N.learner = T →
      corrOf (Base V) N = κ → (∀ p, isSequential p N.history.val) → Proto.env N)
    {a b v u : V}
    (edge : ∀ N : Model (signature V) P, Proto.env N →
      (∀ q, isSequential q N.history.val) → ∀ p,
      Correlated N (symbols 0).correlationSymb (finalWorld N p) a b)
    (inLearners : b ∈ learners) (different : v ≠ u)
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
    (edge N envN (fun q => Proto.fair_sequential N fairN q (everyone q)))
    ⟨d,dN,ofEvent_iff.mpr ⟨delivery,dN⟩⟩ ⟨e,he,delivered⟩)

/-- An honest cone with one proposal value agrees with that value whenever
its delivery learner is related to a protected learner in fully sequential environments. -/
theorem value_of_unique_proposal
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (environment : ∀ N : Model (signature V) P, N.learner = T →
      corrOf (Base V) N = κ → (∀ p, isSequential p N.history.val) → Proto.env N)
    {a b v u : V}
    (edge : ∀ N : Model (signature V) P, Proto.env N →
      (∀ q, isSequential q N.history.val) → ∀ p,
      Correlated N (symbols 0).correlationSymb (finalWorld N p) a b)
    (inLearners : b ∈ learners)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (Base V) M = κ)
    {d : World P (Event V)} (member : d ∈ M.history.val)
    (delivery : d.event = .some ⟨.deliverSlow,[a,u]⟩) (honest : HonestCone d)
    (unique : ∀ w ∈ cone d, ∀ z, w.event = .some ⟨.propose,[z]⟩ → z = v)
    (proposed : PaddedEcho.Proposed d.time v) : u = v := by
  classical
  let C := coneHist M.history d member
  have subC : C.val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ member) (M.history.time_subset member w)
  let run (H : History P (Event V)) := PaddedEcho.run T κ ∅ H
  have corrRun (H : History P (Event V)) : corrOf (Base V) (run H) = κ := PaddedEcho.run_corr ..
  have execC : run C ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    exact ⟨M,execution,topology,correlation.trans (corrRun C).symm,subC w hw⟩
  let p : P := Classical.ofNonempty
  let obs : World P (Event V) := (p,†,C.val)
  let K := append C p †
  have obsK : obs ∈ K.val := append_mem ..
  have execK : run K ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw E label
    rcases mem_append.mp hw with rfl | old
    · cases label
    · exact ⟨run C,execC,rfl,rfl,old⟩
  have seqK (q : P) : isSequential q K.val := append_sequential_iff.mpr (honest q)
  have envK : Proto.env (run K) := environment _ rfl (corrRun K) seqK
  obtain ⟨N,execN,fairN,envN,topN,_,liveN,subN,fresh⟩ :=
    Proto.fair_completion (run K) execK envK Set.univ (fun q _ => seqK q)
  have everyone (q : P) : IsLive (Base V) N q N.history.val := (liveN q _).mpr trivial
  obtain ⟨s,sd,sl⟩ := proposed
  have sC : s ∈ C.val := mem_cone.mpr (Or.inr sd)
  have sN : s ∈ N.history.val := subN s (append_subset _ _ _ s sC)
  have obsN : obs ∈ N.history.val := subN obs obsK
  have uniqueN {w : World P (Event V)} (hw : w ∈ N.history.val) {z : V}
      (label : w.event = .some ⟨.propose,[z]⟩) : z = v := by
    by_cases old : w ∈ K.val
    · rcases mem_append.mp old with rfl | old
      · cases label
      · exact unique w old z label
    · exact ((fresh w hw old).2 z label).elim
  obtain ⟨Q,hQ⟩ := (T b).nonempty
  have quorumN : Q ∈ (N.learner b).quorums := by rw [topN]; exact hQ
  obtain ⟨e,he,_,delivered⟩ := correct.2.1 N execN envN fairN b v inLearners
    ⟨Q,quorumN,fun q _ => everyone q⟩
    ⟨v,⟨s,sN,ofEvent_iff.mpr ⟨sl,sN⟩⟩,
      fun z ⟨w,hw,label⟩ => uniqueN hw (ofEvent_iff.mp label).1⟩
    ⟨obs,obsN,(liveN p _).mpr trivial,s,sC,ofEvent_iff.mpr ⟨sl,sN⟩⟩ p (everyone p)
  have dN : d ∈ N.history.val := subN d
    (append_subset _ _ _ d (mem_cone.mpr (Or.inl rfl)))
  exact correct.1 N execN envN a b u v (edge N envN (fun q => Proto.fair_sequential N fairN q (everyone q)))
    ⟨d,dN,ofEvent_iff.mpr ⟨delivery,dN⟩⟩ ⟨e,he,delivered⟩

theorem target_cone_input
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0)
    (v₀ v₁ : V) (different : v₀ ≠ v₁)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions) (valid : Proto.env M)
    {v : V} (unique : ∀ w ∈ M.history.val, ∀ z,
      w.event = .some ⟨.propose,[z]⟩ → z = v)
    {d : World P (Event V)} (member : d ∈ M.history.val) (honest : HonestCone d) :
    ∀ t ∈ cone d, ∀ a u, t.event = .some ⟨.deliverSlow,[a,u]⟩ →
      (∃ b ∈ learners, EmptyRelated κ a b) → PaddedEcho.Proposed t.time u := by
  classical
  have admitted : Environment B T κ 0 M := environment ▸ valid
  let C := coneHist M.history d member
  intro t ht a u label relevant
  obtain ⟨b,inLearners,related⟩ := relevant
  have tM : t ∈ M.history.val :=
    (mem_cone.mp ht).elim (fun eq => eq ▸ member) (M.history.time_subset member t)
  have honestT : HonestCone t := by
    intro p
    apply isSequential_of_events_in (H' := C.val) _ (honest p)
    intro s hs _
    exact (mem_cone.mp hs).elim (fun eq => eq ▸ ht) (C.time_subset ht s)
  have envHonest (N : Model (signature V) P) (topology : N.learner = T)
      (correlation : corrOf (Base V) N = κ) (seq : ∀ p, isSequential p N.history.val) : Proto.env N :=
    environment ▸ ExposureProfileEnvironment.environment_of_sequential_mono exposure stable admitted
      topology correlation (fun p _ => seq p)
  have edge (N : Model (signature V) P) (env : Proto.env N)
      (sequential : ∀ q, isSequential q N.history.val) (p : P) :
      Correlated N (symbols 0).correlationSymb (finalWorld N p) a b := by
    have validN : Environment B T κ 0 N := environment ▸ env
    change corrOf (Base V) N p N.history.val a b
    rw [validN.2.2]
    have profiles (q : P) : isSequential q N.history.val ↔
        isSequential q (emptyHist : History P (Event V)).val :=
      ⟨fun _ _ _ impossible => (mem_emptyHist _ impossible).elim,fun _ => sequential q⟩
    rw [exposure p N.history.val emptyHist.val profiles]
    exact related p
  have opposite : ∃ z, u ≠ z := by
    by_cases eq : u = v₀
    · exact ⟨v₁,eq ▸ different⟩
    · exact ⟨v₀,eq⟩
  obtain ⟨other,ne⟩ := opposite
  obtain ⟨z,s,st,sl⟩ := proposal_exists Proto correct T κ envHonest edge inLearners ne
    execution admitted.2.1 admitted.2.2 tM label honestT
  have zv := unique s (M.history.time_subset tM s st) z sl
  have proposed : PaddedEcho.Proposed t.time v := ⟨s,st,zv ▸ sl⟩
  have same : u = v := value_of_unique_proposal Proto correct T κ envHonest edge inLearners
    execution admitted.2.1 admitted.2.2 tM label honestT
    (fun w hw z label => unique w
      ((mem_cone.mp hw).elim (fun eq => eq ▸ tM) (M.history.time_subset tM w)) z label)
    proposed
  exact same ▸ proposed

theorem input_of_sources
    (Proto : Protocol (signature V) P (Base V)) {learners : Set V}
    (correct : HBB4.Local.CorrectOn Proto learners)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0)
    (v₀ v₁ : V) (different : v₀ ≠ v₁)
    {cap : Nat} {keys : List (SeedTargetEnumeration.Key P V)}
    {seeds : List (World P (Event V))} {F : History P (Event V)}
    (sources : ∀ d ∈ seeds, ∃ k ∈ keys, SeedWitnessExtraction.Source Proto cap k d)
    (cover : SeedHistoryFinite.Covers seeds F) : SeedInput κ F learners := by
  intro t ht a u label relevant
  obtain ⟨d,hd,member⟩ := (cover t).mp ht
  obtain ⟨_,_,M,execution,valid,dM,witness,unique⟩ := sources d hd
  exact target_cone_input Proto correct exposure stable environment v₀ v₁ different
    execution valid unique dM witness.2.2.2.1 t member a u label relevant

/-- info: 'ModalDistribution.LowerBound.HonestExposureProvenance.target_cone_input'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_cone_input

end ModalDistribution.LowerBound.HonestExposureProvenance
