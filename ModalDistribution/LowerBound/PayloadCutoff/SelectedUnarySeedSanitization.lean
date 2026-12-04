import ModalDistribution.LowerBound.PayloadCutoff.SelectedPayloadSeeds

/-! # Unary sanitization with only selected payload targets

The compilation and sanitization contracts remain those of the full ambient
protocol. Only the roots requested from that protocol are restricted to the
selected payload list. In particular the proof may use free proposals of
ambient values that are not scored.
-/

namespace ModalDistribution.LowerBound.SelectedUnarySeedSanitization

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open HonestExposureProvenance (EmptyRelated)
open ChangingExposureParameters (Parameters)
open InitialContinuationAnchors (anchors)
open TopologyDepth.Synthesis (Target Within)
open UnarySeedSanitization (active inactive mem_active mem_inactive)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem active_seed
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap) :
    ∃ F : Hist P V,
      GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values (active participants table learners) bases F ∧
      SeedReady.SeedInput F ∧
      (∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
        a ∈ active participants table learners ∧ EmptyRelated (fromTable table) a a) ∧
      ∀ x : Target T, x.learner ∈ active participants table learners → x.value ∈ payloads →
        SeedReady.SeedTarget F cap x := by
  let kept := active participants table learners
  have restricted : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      kept payloads cap :=
    SelectedPayloadDepth.learners_mono T _ kept learners payloads
      (fun a member => ((mem_active participants allP table learners a).mp member).1) realized
  obtain ⟨F₀,normal,parameters,targets⟩ := SelectedPayloadSeeds.normalized_seed T table B participants
    allP values allV kept payloads bases basis stable v₀ v₁ different restricted
  let h := GuardedLearnerFast.Compiler.assumptions F₀ T participants allP values allV kept bases basis
    table B stable normal parameters
  let keep : V → Bool := fun a => decide (a ∈ kept)
  let tag := (GuardedLearnerFast.Compiler.config F₀ T participants values allV kept bases table B).ceiling+2
  let f := ProtectedDeliverySwap.iso keep tag
  let Proto := GuardedLearnerFast.protocol h
  let Next := ProtectedDeliverySanitizer.protocol keep tag Proto
  have absent : ProtectedDeliverySwap.NoVote Proto tag := ProtectedDeliverySwap.compiler_noVote h
  have originalCorrect : HBB4.Local.CorrectOn Proto (fun a => keep a = true) := by
    have hs := GuardedLearnerFast.protocol_correct h parameters.2.1
    simp only [keep,decide_eq_true_eq] at hs ⊢
    exact hs
  have nextCorrect : HBB4.Local.CorrectOn Next (fun a => a ∈ kept) := by
    have hs := ProtectedDeliverySwap.correctOn keep tag Proto absent originalCorrect
    simp only [keep,decide_eq_true_eq] at hs
    exact hs
  have hidden : Next.HidingCompletion :=
    SelectiveEventProtocolTransport.hiding_completion f Proto (GuardedLearnerFast.protocol_hiding h)
  have environment : Next.env = Environment B T (fromTable table) 0 :=
    SelectiveEventProtocolTransport.environment_eq f Proto T (fromTable table) B
      (table_exposure table) stable rfl
  have sourceTargets : ∀ x : Target T, x.learner ∈ kept → x.value ∈ payloads →
      ∃ M ∈ Next.executions, Next.env M ∧ Next.fair M ∧ Within cap x M := by
    intro x learner value
    obtain ⟨M,execution,valid,fair,good⟩ :=
      GuardedLearnerFast.seed_target_attained h nonempty (targets x learner value)
    refine ⟨SelectiveEventAutomorphism.model f.toBaseIso M,?_,?_,?_,
      SelectiveEventProtocolTransport.within f x M (decide_eq_true learner) good⟩
    · change SelectiveEventAutomorphism.inverseModel f.toBaseIso
        (SelectiveEventAutomorphism.model f.toBaseIso M) ∈ Proto.executions
      rwa [SelectiveEventAutomorphism.inverse_model]
    · change Proto.env (SelectiveEventAutomorphism.inverseModel f.toBaseIso
        (SelectiveEventAutomorphism.model f.toBaseIso M))
      rwa [SelectiveEventAutomorphism.inverse_model]
    · change Proto.fair (SelectiveEventAutomorphism.inverseModel f.toBaseIso
        (SelectiveEventAutomorphism.model f.toBaseIso M))
      rwa [SelectiveEventAutomorphism.inverse_model]
  obtain ⟨seeds,_,formed,honest,depth,F,builtF,permissions,input,serves⟩ :=
    SelectedPayloadSeeds.select_targets Next T table B participants allP payloads kept bases basis
      nextCorrect stable environment v₀ v₁ different cap sourceTargets
  have onlyActive : ∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      a ∈ kept ∧ EmptyRelated (fromTable table) a a := by
    intro d member a v label
    obtain ⟨M,execution,_,_,present⟩ := permissions d member ⟨.deliverSlow,[a,v]⟩ label
    have retained : a ∈ kept := of_decide_eq_true
      (ProtectedDeliverySwap.transformed_slow_protected keep tag Proto absent execution present label)
    exact ⟨retained,((mem_active participants allP table learners a).mp retained).2⟩
  have fullInput : SeedReady.SeedInput F := by
    intro d member a v label
    have retained := onlyActive d member a v label
    exact input d member a v label ⟨a,retained.1,retained.2⟩
  obtain ⟨lists,labels,fixed,candidates⟩ :=
    SeedHistoryFinite.normalized_assignments participants allP values allV seeds cap formed honest depth
  let e : EventLabelAutomorphism.Iso V := ⟨labels,fixed⟩
  let normalized := seeds.map (SeedNormalizationTransport.world lists e)
  have normalizedFormed : ∀ d ∈ normalized, isHereditarilyTransitive d.time := by
    intro d member
    obtain ⟨w,listed,rfl⟩ := List.mem_map.mp member
    exact SeedNormalizationTransport.hereditary lists e w (formed w listed)
  obtain ⟨G,builtG⟩ := SeedHistoryFinite.build_complete normalized normalizedFormed
  have image : SeedNormalizationTransport.MemberImage lists e F G :=
    SeedNormalizationTransport.image_of_covers lists e
      (SeedHistoryFinite.build_sound builtF).1 (SeedHistoryFinite.build_sound builtG).1
  let Last := SeedNormalizationTransport.protocol lists e Next
  have lastCorrect : HBB4.Local.CorrectOn Last (fun a => a ∈ kept) :=
    SeedNormalizationTransport.correctOn lists e Next _ nextCorrect
  have lastHidden : Last.HidingCompletion :=
    SeedNormalizationTransport.hiding_completion lists e Next hidden
  have lastEnvironment : Last.env = Environment B T (fromTable table) 0 :=
    SeedNormalizationTransport.environment_eq lists e Next T (fromTable table) B
      (table_exposure table) stable environment
  have lastPermissions : ExposureSeedProjection.SeedPermissions Last T (fromTable table) G :=
    SeedNormalizationTransport.seedPermissions lists e Next T (fromTable table)
      (table_exposure table) image permissions
  refine ⟨G,GuardedLearnerFast.Compiler.normalized_of_assignment candidates builtG,
    ⟨ChangingExposureParameters.seedInput_of_image lists e image input,?_,?_⟩,
    SeedNormalizationTransport.seedInput lists e image fullInput,?_,?_⟩
  · exact SeedClass.originalSeedAgreement_of_extension Last T (fromTable table) B
      lastCorrect.1 lastEnvironment G lastPermissions
  · exact FiniteContinuationChecks.checks_of_protocol Last T participants allP values allV kept
      bases basis table B stable (anchors participants values G) G
      (InitialContinuationAnchors.seed_subset participants values G)
      (InitialContinuationAnchors.permissions Last T (fromTable table) participants values G lastPermissions)
      lastEnvironment lastCorrect lastHidden
  · intro d member a v label
    obtain ⟨w,old,rfl⟩ := (image d).mp member
    exact onlyActive w old a v
      ((SeedNormalizationTransport.critical_label lists e w ⟨.deliverSlow,[a,v]⟩ trivial).mp label)
  · intro x learner value
    exact SeedNormalizationTransport.seedTarget lists e image (serves x learner value)

theorem full_seed
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap) :
    ∃ F : Hist P V, GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values learners bases F ∧
      SeedReady.SeedInput F ∧
      (∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ → a ∈ learners) ∧
      ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads → SeedReady.SeedTarget F cap x := by
  obtain ⟨F,normal,parameters,input,only,targets⟩ := active_seed T table B participants allP values allV
    learners payloads bases basis stable nonempty v₀ v₁ different realized
  let excluded := inactive participants table learners
  let G := unionHist F (InactiveLearnerSeeds.seed participants values excluded)
  have parametersG : Parameters T table B participants values learners bases G :=
    InactiveLearnerSeeds.parameters T table B participants allP values allV
      (active participants table learners) learners excluded bases basis stable
      (fun a member self => (mem_active participants allP table learners a).mpr ⟨member,self⟩)
      (fun a member => ((mem_inactive participants allP table learners a).mp member).2) F only parameters
  refine ⟨G,?_,parametersG,?_,?_,?_⟩
  · intro d member
    rcases mem_unionHist.mp member with old | direct
    · exact normal d old
    · obtain ⟨p,_,q,_,a,_,v,_,equal | equal⟩ :=
        (InactiveLearnerSeeds.mem_seed participants values excluded d).mp direct
      all_goals subst d; exact Or.inl trivial
  · intro d member a v label
    rcases mem_unionHist.mp member with old | direct
    · exact input d old a v label
    · exact (InactiveLearnerSeeds.slow participants values excluded direct label).2
  · intro d member a v label
    rcases mem_unionHist.mp member with old | direct
    · exact ((mem_active participants allP table learners a).mp (only d old a v label).1).1
    · exact ((mem_inactive participants allP table learners a).mp
        (InactiveLearnerSeeds.slow participants values excluded direct label).1).1
  · intro x member value
    by_cases self : EmptyRelated (fromTable table) x.learner x.learner
    · obtain ⟨d,present,witness⟩ := targets x
        ((mem_active participants allP table learners x.learner).mpr ⟨member,self⟩) value
      exact ⟨d,mem_unionHist.mpr (Or.inl present),witness⟩
    · have two : 2 ≤ cap := SelectedPayloadDepth.lower_two T _ learners payloads realized
        ⟨x,member,value⟩
      obtain ⟨d,present,witness⟩ := InactiveLearnerSeeds.target T participants allP values allV excluded x
        ((mem_inactive participants allP table learners x.learner).mpr ⟨member,self⟩) cap two
      exact ⟨d,mem_unionHist.mpr (Or.inr present),witness⟩

/-- info: 'ModalDistribution.LowerBound.SelectedUnarySeedSanitization.full_seed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_seed

end ModalDistribution.LowerBound.SelectedUnarySeedSanitization
