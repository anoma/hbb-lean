# Paper to Formalization Mapping

This file maps the numbered items of the paper (as of the current draft) to
their Lean formalizations. The same information is embedded in the sources:
every anchored declaration's doc comment begins with `Paper: <item>.`, so
`grep -rn "Paper: Lemma 4.2.2" ModalDistribution` finds an item directly.

Items are listed in paper order; theory axioms are listed at the position of
the figure that defines them. Declarations inside a theory's namespace are
written without the `ThyHBB<n>.` prefix; e.g. Proposition 6.3.1 is
`ThyHBB1.agreement`.

## Not formalized

- Notation 2.2.1 (finite subsets): implicit — `PreHistory` is list-backed, so
  every prehistory is finite by construction.
- Notations 2.3.6, 3.1.2, 3.3.7, 6.1.3 and the Remarks: prose conventions
  and discussion, no formal content.
- Definitions 1.1.1 and 1.1.2: informal introductory definitions.
- The paper's illustrative Examples (2.2.5, 2.3.8-2.3.10, 3.3.5, 3.3.6, 5.1.1).

## Representation note

This branch amends Figure 6 and Definition 5.2.4: Knowledge bodies are exactly
`E`, `K E`, and `Q_l E` (`KnowledgeBody`), with arbitrary outer learner lists.
Shared lemmas involving Knowledge now require that admissibility premise;
HBB1–3 correctness statements and the finite-history foundation are unchanged.
`FiniteModel.exists_live_event_model` exhibits a finite model of the restricted
shared theory with a live performed event.

`FiniteHistory.no_live_event` in
[FiniteHistory.lean](ModalDistribution/Examples/ThyLive/FiniteHistory.lean)
diagnoses unrestricted Knowledge, explicitly assumed for every causal-depth
formula. It does not apply to the restricted theory. See
[HBB4_FINITE_HISTORIES.md](HBB4_FINITE_HISTORIES.md) for historical context.

`PreHistory` is backed by lists rather than finite sets, so it realises the
paper's inductive-datatype presentation (Section 2.1) instead of the
quotiented set-theoretic Definition 2.2.4: distinct terms can denote the same
intended prehistory. This is benign here because every result is stated
through membership, never through equality of prehistories — exactly the
"little harm will come of it" reading the paper offers for the datatype view.


## Section 2: History Structures

- **Notation 2.2.2 (maybe-sets)** — `MaybeEvent` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.2.4 (Prehistories)** — `PreHistory` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.2.6(1) (event-tuples)** — `World` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.2.6(2)** — `place` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.2.6(2)** — `event` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.2.6(2)** — `time` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.2.6(5) (the "knows of" relation)** — `mem` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Remark 2.2.7 (fixpoint characterisation)** — `prehistory_fixpoint` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.3.1(1) (element-of, ≺−)** — `happensBefore` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.3.1(2) (non-strict element-of, ⪯)** — `happensBeforeEq` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 2.3.2 (transitive prehistories)** — `isTransitive` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 2.3.5** — `isHereditarilyTransitive` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 2.3.5 (history structures)** — `History` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 2.3.11 (element-transitive)** — `isElementTransitive` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Lemma 2.3.12(1)** — `isTransitive.isElementTransitive` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Lemma 2.3.12(2)** — `exists_elementTransitive_not_transitive` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Lemma 2.3.12(3)** — `History.isElementTransitive` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 2.3.13(2)** — `isInitialTuple` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 2.3.13(2)** — `isInitialAt` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 2.3.13(3)** — `isFinalTuple` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 2.3.13(3)** — `isFinalAt` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))

## Section 3: Logic over History Structures

- **Definition 3.1.1(1); values double as learners per Remark 3.3.8** — `Signature` ([ModalDistribution/Core/Model.lean](ModalDistribution/Core/Model.lean))
- **Definition 3.1.1(2) (events over Σ)** — `Event` ([ModalDistribution/Core/Model.lean](ModalDistribution/Core/Model.lean))
- **Definition 3.1.1(2) (atomic predicates over Σ)** — `AtomicPred` ([ModalDistribution/Core/Model.lean](ModalDistribution/Core/Model.lean))
- **Definition 3.1.3 / Figure 2 (syntax of predicates)** — `Formula` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 2 (event atoms)** — `EventAtom` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 2 (predicate atoms)** — `PredicateAtom` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Notation 3.3.1 (≬)** — `intersects` ([ModalDistribution/Core/Semifilter.lean](ModalDistribution/Core/Semifilter.lean))
- **Definition 3.3.2 (semifilters)** — `Semifilter` ([ModalDistribution/Core/Semifilter.lean](ModalDistribution/Core/Semifilter.lean))
- **Definition 3.3.3 (models)** — `Model` ([ModalDistribution/Core/Model.lean](ModalDistribution/Core/Model.lean))
- **Definition 3.4.2(3) (accessibility, ≪)** — `accessible` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 3.4.2(4) (in-place accessibility, ≪⁻)** — `accessibleAtSamePlace` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Lemma 3.4.3** — `happensBefore_of_accessible` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Lemma 3.4.4** — `accessible_happensBefore_history` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Proposition 3.4.5 (irreflexivity)** — `accessible_irrefl` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Proposition 3.4.5 (transitivity)** — `accessible_trans` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 3.4.7 (H at p)** — `historyAt` ([ModalDistribution/Core/Prehistory.lean](ModalDistribution/Core/Prehistory.lean))
- **Definition 3.4.9(1) (p sequential at H)** — `isSequential` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 3.4.9(2) (H sequential)** — `isSequentialAll` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Definition 3.4.10(1) / Figure 3 (possible-world validity)** — `Sat` ([ModalDistribution/Logic/Semantics.lean](ModalDistribution/Logic/Semantics.lean))
- **Definition 3.4.10(2) (end-of-time validity ⊨)** — `EndValid` ([ModalDistribution/Logic/Semantics.lean](ModalDistribution/Logic/Semantics.lean))
- **Definition 3.4.10(3) (all-world validity □W⊨)** — `AllWorldValid` ([ModalDistribution/Logic/Semantics.lean](ModalDistribution/Logic/Semantics.lean))
- **Definition 3.5.1 (active participants)** — `IsActive` ([ModalDistribution/Logic/Semantics.lean](ModalDistribution/Logic/Semantics.lean))
- **Lemma 3.5.3** — `active_iff_past_top` ([ModalDistribution/Logic/Semantics.lean](ModalDistribution/Logic/Semantics.lean))
- **Figure 4 sugar (¬)** — `not` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (⊤)** — `top` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (∧)** — `and` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (∨)** — `or` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (⇔)** — `iff` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (∃)** — `exists_` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (∃01)** — `existsAtMostOne` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (∃1)** — `existsUnique` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (⇓)** — `allPast` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (↕)** — `sometime` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (⇕)** — `everytime` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (□ l₁…lₙ)** — `box` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (♢↓)** — `diamondPast` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (□↓)** — `boxPast` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (♢⇓)** — `diamondAllPast` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Figure 4 sugar (□⇓)** — `boxAllPast` ([ModalDistribution/Logic/Syntax.lean](ModalDistribution/Logic/Syntax.lean))
- **Lemma 3.6.4(1)** — `sometime` ([ModalDistribution/Logic/Semantics.lean](ModalDistribution/Logic/Semantics.lean))
- **Lemma 3.6.4(2)** — `everytime` ([ModalDistribution/Logic/Semantics.lean](ModalDistribution/Logic/Semantics.lean))
- **Lemma 3.6.4(3)** — `sat_diamondPast_iff_quorum_witness` ([ModalDistribution/Logic/Properties/Satisfaction.lean](ModalDistribution/Logic/Properties/Satisfaction.lean))

## Section 4: The Modalities

- **Lemma 4.1.1(1)** — `nWayQuorumIntersectionWitness` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.1.1(2)** — `nWayQuorumIntersectionNonempty` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.1.1(3)** — `quorumWitnessImpliesNonempty` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Notation 4.1.2 (nonempty quorum intersections)** — `hasNonemptyIntersections` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Notation 4.1.2 (sequential quorum intersections)** — `hasSequentialIntersections` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Notation 4.1.2 (live quorum intersections)** — `hasLiveIntersections` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.2.1(1)** — `singletonBoxImpliesDiamond` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.2.1(2)** — `globalSingletonBoxImpliesDiamond` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.2.1(2)** — `quorumBoxImpliesEmptyDiamond` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.2.1(3)** — `box_not_implies_diamondEmpty` ([ModalDistribution/Examples/Counterexamples.lean](ModalDistribution/Examples/Counterexamples.lean))
- **Lemma 4.2.1(4)** — `sat_not_implies_diamond` ([ModalDistribution/Examples/Counterexamples.lean](ModalDistribution/Examples/Counterexamples.lean))
- **Lemma 4.2.2 (the S4 axiom)** — `diamondPast_idem` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.2.3(1)** — `pastBoxCollapsesToPresentBox` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.2.3(2)** — `pastDiamondBoxCollapsesToPresentBox` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Lemma 4.2.3(3)** — `pastBox_does_not_reverse` ([ModalDistribution/Examples/Counterexamples.lean](ModalDistribution/Examples/Counterexamples.lean))

## Section 5: Sequentiality and Liveness

- **Lemma 5.1.2** — `seq_iff_linear_accessible` ([ModalDistribution/Logic/Properties/Sequentiality.lean](ModalDistribution/Logic/Properties/Sequentiality.lean))
- **Lemma 5.1.3** — `accessible_subset_of_accessible` ([ModalDistribution/Logic/Properties/Sequentiality.lean](ModalDistribution/Logic/Properties/Sequentiality.lean))
- **Proposition 5.1.4 (variant)** — `sequentiality_monotone` ([ModalDistribution/Core/History.lean](ModalDistribution/Core/History.lean))
- **Proposition 5.1.4(1)** — `seq_monotone_of_subset` ([ModalDistribution/Logic/Properties/Sequentiality.lean](ModalDistribution/Logic/Properties/Sequentiality.lean))
- **Proposition 5.1.4(2)** — `seq_monotone_allItp` ([ModalDistribution/Logic/Properties/Sequentiality.lean](ModalDistribution/Logic/Properties/Sequentiality.lean))
- **Proposition 5.1.5(1)** — `two_quorums_exists` ([ModalDistribution/Logic/Properties/Sequentiality.lean](ModalDistribution/Logic/Properties/Sequentiality.lean))
- **Proposition 5.1.5(2)** — `seq_two_quorums_events` ([ModalDistribution/Logic/Properties/Sequentiality.lean](ModalDistribution/Logic/Properties/Sequentiality.lean))
- **Proposition 5.1.5(3)** — `seq_two_quorums_eventually` ([ModalDistribution/Logic/Properties/Sequentiality.lean](ModalDistribution/Logic/Properties/Sequentiality.lean))
- **Definition 5.2.1(1)** — `Axiom` ([ModalDistribution/Logic/AxiomSystem.lean](ModalDistribution/Logic/AxiomSystem.lean))
- **Definition 5.2.1(2)** — `Axiom.Valid` ([ModalDistribution/Logic/AxiomSystem.lean](ModalDistribution/Logic/AxiomSystem.lean))
- **Definition 5.2.1(3)** — `Theory` ([ModalDistribution/Logic/AxiomSystem.lean](ModalDistribution/Logic/AxiomSystem.lean))
- **Definition 5.2.1(4)** — `Theory.Valid` ([ModalDistribution/Logic/AxiomSystem.lean](ModalDistribution/Logic/AxiomSystem.lean))
- **Figure 6, axiom (LiveAlways)** — `liveAlwaysAxiom` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Figure 6, axiom (LiveSeq)** — `liveSeqAxiom` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Figure 6, axiom-scheme (Knowledge♢↓)** — `knowledgeDiamondAxiom` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Figure 6, axiom-scheme (Knowledge□↓)** — `knowledgeBoxAxiom` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Definition 5.2.4 (the theory of liveness)** — `ThyLive` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Lemma 5.2.7** — `sometime_past_end` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Proposition 5.2.8, restricted to `KnowledgeBody`** — `live_eventually_knows` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Corollary 5.2.9(1)** — `live_eventually_knows_event` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Corollary 5.2.9(2)** — `live_eventually_knows_performed` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Corollary 5.2.9(3)** — `live_eventually_knows_quorum` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Lemma 5.2.10(1)** — `alwaysLiveEquivForward` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Lemma 5.2.10(2)** — `alwaysLiveEquivBackward` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Lemma 5.2.10(3)** — `live_allPast` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Proposition 5.2.11** — `intertwined_two_quorums` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))
- **Lemma 5.2.12, restricted to `KnowledgeBody`** — `live_boxPast_nests` ([ModalDistribution/Examples/ThyLive.lean](ModalDistribution/Examples/ThyLive.lean))

## Section 6: Theory ThyHBB1

- **Figures 7/9/11, rule (Echo?)** — `echoBackwardAxiom` ([ModalDistribution/Examples/HBB.lean](ModalDistribution/Examples/HBB.lean))
- **Figures 7/9/11, axiom (EchoNE)** — `echoNonEquivAxiom` ([ModalDistribution/Examples/HBB.lean](ModalDistribution/Examples/HBB.lean))
- **Figures 7/9/11, rule (Echo!)** — `echoForwardAxiom` ([ModalDistribution/Examples/HBB.lean](ModalDistribution/Examples/HBB.lean))
- **Figures 7/9, rule (Deliver?)** — `deliverBackwardAxiom` ([ModalDistribution/Examples/HBB.lean](ModalDistribution/Examples/HBB.lean))
- **Figures 7/9, rule (Deliver!)** — `deliverForwardAxiom` ([ModalDistribution/Examples/HBB.lean](ModalDistribution/Examples/HBB.lean))
- **Figure 7, right-hand side of axiom (Safe)** — `safeFormula` ([ModalDistribution/Examples/ThyHBB1/Axioms.lean](ModalDistribution/Examples/ThyHBB1/Axioms.lean))
- **Figure 7, axiom (Safe)** — `safeAxiom` ([ModalDistribution/Examples/ThyHBB1/Axioms.lean](ModalDistribution/Examples/ThyHBB1/Axioms.lean))
- **Figure 7, rule (Vote?)** — `voteBackwardAxiom` ([ModalDistribution/Examples/ThyHBB1/Axioms.lean](ModalDistribution/Examples/ThyHBB1/Axioms.lean))
- **Figure 7, rule (Vote!)** — `voteForwardAxiom` ([ModalDistribution/Examples/ThyHBB1/Axioms.lean](ModalDistribution/Examples/ThyHBB1/Axioms.lean))
- **Definition 6.1.2 (theory ThyHBB1)** — `theory` ([ModalDistribution/Examples/ThyHBB1/Axioms.lean](ModalDistribution/Examples/ThyHBB1/Axioms.lean))
- **Theorem 6.1.6 / Figure 8** — `correctness` ([ModalDistribution/Examples/ThyHBB1/Correctness.lean](ModalDistribution/Examples/ThyHBB1/Correctness.lean))
- **Proposition 6.3.1 (Agreement)** — `agreement` ([ModalDistribution/Examples/ThyHBB1/Agreement.lean](ModalDistribution/Examples/ThyHBB1/Agreement.lean))
- **Proposition 6.3.1, paper form** — `agreement_modal` ([ModalDistribution/Examples/ThyHBB1/Agreement.lean](ModalDistribution/Examples/ThyHBB1/Agreement.lean))
- **Lemma 6.4.1(1)** — `safe_monotone` ([ModalDistribution/Examples/ThyHBB1/Safety.lean](ModalDistribution/Examples/ThyHBB1/Safety.lean))
- **Lemma 6.4.1(2)** — `safe_allPast` ([ModalDistribution/Examples/ThyHBB1/Safety.lean](ModalDistribution/Examples/ThyHBB1/Safety.lean))
- **Lemma 6.4.2(1)** — `boxPast_of_eventual_quorum` ([ModalDistribution/Examples/ThyHBB1/Safety.lean](ModalDistribution/Examples/ThyHBB1/Safety.lean))
- **Lemma 6.4.2(2)** — `boxPast_live_of_eventual_quorum` ([ModalDistribution/Examples/ThyHBB1/Safety.lean](ModalDistribution/Examples/ThyHBB1/Safety.lean))
- **Lemma 6.4.3** — `live_eventually_consequent` ([ModalDistribution/Examples/ThyHBB1/Safety.lean](ModalDistribution/Examples/ThyHBB1/Safety.lean))
- **Lemma 6.4.4** — `box_sometime_iff_boxPast` ([ModalDistribution/Logic/Properties/Modalities.lean](ModalDistribution/Logic/Properties/Modalities.lean))
- **Proposition 6.4.5 (Liveness 2)** — `livenessTwo` ([ModalDistribution/Examples/ThyHBB1/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB1/Liveness_Two.lean))
- **Proposition 6.4.5, first corollary** — `livenessTwo_boxPast` ([ModalDistribution/Examples/ThyHBB1/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB1/Liveness_Two.lean))
- **Proposition 6.4.5, second corollary** — `livenessTwo_diamondPast` ([ModalDistribution/Examples/ThyHBB1/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB1/Liveness_Two.lean))
- **Lemma 6.5.1** — `uniquePropose_eventually_echo` ([ModalDistribution/Examples/ThyHBB1/Uniqueness.lean](ModalDistribution/Examples/ThyHBB1/Uniqueness.lean))
- **Lemma 6.5.2** — `atMostOnePropose_safe` ([ModalDistribution/Examples/ThyHBB1/Uniqueness.lean](ModalDistribution/Examples/ThyHBB1/Uniqueness.lean))
- **Proposition 6.5.3 (Liveness 1)** — `livenessOne` ([ModalDistribution/Examples/ThyHBB1/Liveness_One.lean](ModalDistribution/Examples/ThyHBB1/Liveness_One.lean))
- **Proposition 6.5.3, first corollary** — `livenessOne_boxPast` ([ModalDistribution/Examples/ThyHBB1/Liveness_One.lean](ModalDistribution/Examples/ThyHBB1/Liveness_One.lean))
- **Proposition 6.5.3, second corollary** — `livenessOne_diamondPast` ([ModalDistribution/Examples/ThyHBB1/Liveness_One.lean](ModalDistribution/Examples/ThyHBB1/Liveness_One.lean))

## Section 7: Theory ThyHBB2

- **Figure 9, rule (Vote?)** — `voteBackwardAxiom` ([ModalDistribution/Examples/ThyHBB2/Axioms.lean](ModalDistribution/Examples/ThyHBB2/Axioms.lean))
- **Figure 9, rule (Vote!)** — `voteForwardAxiom` ([ModalDistribution/Examples/ThyHBB2/Axioms.lean](ModalDistribution/Examples/ThyHBB2/Axioms.lean))
- **Definition 7.1.1 (theory ThyHBB2)** — `theory` ([ModalDistribution/Examples/ThyHBB2/Axioms.lean](ModalDistribution/Examples/ThyHBB2/Axioms.lean))
- **Theorem 7.1.3 / Figure 10** — `correctness` ([ModalDistribution/Examples/ThyHBB2/Correctness.lean](ModalDistribution/Examples/ThyHBB2/Correctness.lean))
- **Proposition 7.2.1 (Agreement)** — `agreement` ([ModalDistribution/Examples/ThyHBB2/Agreement.lean](ModalDistribution/Examples/ThyHBB2/Agreement.lean))
- **Proposition 7.2.1, paper form** — `agreement_modal` ([ModalDistribution/Examples/ThyHBB2/Agreement.lean](ModalDistribution/Examples/ThyHBB2/Agreement.lean))
- **Proposition 7.2.2 (Liveness 2)** — `livenessTwo` ([ModalDistribution/Examples/ThyHBB2/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB2/Liveness_Two.lean))
- **Proposition 7.2.2, first corollary** — `livenessTwo_boxPast` ([ModalDistribution/Examples/ThyHBB2/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB2/Liveness_Two.lean))
- **Proposition 7.2.2, second corollary** — `livenessTwo_diamondPast` ([ModalDistribution/Examples/ThyHBB2/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB2/Liveness_Two.lean))
- **Proposition 7.2.3 (Liveness 1)** — `livenessOne` ([ModalDistribution/Examples/ThyHBB2/Liveness_One.lean](ModalDistribution/Examples/ThyHBB2/Liveness_One.lean))
- **Proposition 7.2.3, first corollary** — `livenessOne_boxPast` ([ModalDistribution/Examples/ThyHBB2/Liveness_One.lean](ModalDistribution/Examples/ThyHBB2/Liveness_One.lean))
- **Proposition 7.2.3, second corollary** — `livenessOne_diamondPast` ([ModalDistribution/Examples/ThyHBB2/Liveness_One.lean](ModalDistribution/Examples/ThyHBB2/Liveness_One.lean))

## Section 8: Theory ThyHBB3

- **Figure 11, rule (Vote?)** — `voteBackwardAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, rule (Deliver?)** — `deliverBackwardAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, axiom (VoteNE)** — `voteNonEquivAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, axiom (3twined)** — `threeTwinedAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, axiom (≐seq)** — `correlationSeqAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, axiom (≐⇓)** — `correlationMonotoneAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, axiom (≐symm)** — `correlationSymmAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, axiom (≐tran)** — `correlationTransAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, rule (Vote!)** — `voteForwardAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, rule (Vote'!)** — `voteForwardCorrelatedAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Figure 11, rule (Deliver!)** — `deliverForwardAxiom` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Definition 8.2.1 (theory ThyHBB3)** — `theory` ([ModalDistribution/Examples/ThyHBB3/Axioms.lean](ModalDistribution/Examples/ThyHBB3/Axioms.lean))
- **Theorem 8.2.3 / Figure 12** — `correctness` ([ModalDistribution/Examples/ThyHBB3/Correctness.lean](ModalDistribution/Examples/ThyHBB3/Correctness.lean))
- **Proposition 8.3.1, correlation propagation** — `correlation_global_allPast` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Proposition 8.3.1 (Agreement)** — `agreement` ([ModalDistribution/Examples/ThyHBB3/Agreement.lean](ModalDistribution/Examples/ThyHBB3/Agreement.lean))
- **Proposition 8.3.1, paper form** — `agreement_modal` ([ModalDistribution/Examples/ThyHBB3/Agreement.lean](ModalDistribution/Examples/ThyHBB3/Agreement.lean))
- **Lemma 8.4.1** — `threeTwined_boxes_intersect` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.2(1)** — `vote_implies_echo_quorum_local` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.2(2)** — `vote_implies_echo_quorum_end` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.3(1)** — `echo_quorums_agree` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.3(2)** — `observed_votes_agree` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.3(3)** — `correlated_vote_sometime` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.3(4)** — `live_echo_vote_sometime` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.4(1)** — `correlationImpliesPairwiseQuorumIntersection` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Lemma 8.4.4(2)** — `correlationImpliesQuorumIntersection` ([ModalDistribution/Examples/ThyHBB3/Lemmas.lean](ModalDistribution/Examples/ThyHBB3/Lemmas.lean))
- **Proposition 8.4.5 (Liveness 2)** — `livenessTwo` ([ModalDistribution/Examples/ThyHBB3/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB3/Liveness_Two.lean))
- **Proposition 8.4.5, first corollary** — `livenessTwo_boxPast` ([ModalDistribution/Examples/ThyHBB3/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB3/Liveness_Two.lean))
- **Proposition 8.4.5, second corollary** — `livenessTwo_diamondPast` ([ModalDistribution/Examples/ThyHBB3/Liveness_Two.lean](ModalDistribution/Examples/ThyHBB3/Liveness_Two.lean))
- **Proposition 8.5.1 (Liveness 1)** — `livenessOne` ([ModalDistribution/Examples/ThyHBB3/Liveness_One.lean](ModalDistribution/Examples/ThyHBB3/Liveness_One.lean))
- **Proposition 8.5.1, first corollary** — `livenessOne_boxPast` ([ModalDistribution/Examples/ThyHBB3/Liveness_One.lean](ModalDistribution/Examples/ThyHBB3/Liveness_One.lean))
- **Proposition 8.5.1, second corollary** — `livenessOne_diamondPast` ([ModalDistribution/Examples/ThyHBB3/Liveness_One.lean](ModalDistribution/Examples/ThyHBB3/Liveness_One.lean))


## HBB4: corrected capped CM version

These results implement the CM repair in `hbb4_proofs_revised.pdf`, Sections 3–5,
with the finite foundation and the restricted shared Knowledge scheme.
Natural ranks index the vote-symbol family, and legality quantifies over those
ranks semantically. `ProtocolCM` contains the explicit axiom schemata, not assumed
correctness properties. Correctness permits arbitrary symbol families; the
finite witness uses distinct vote symbols for distinct ranks.

| Source claim | Declaration | File |
| --- | --- | --- |
| Manuscript MaxDepth, exact maximum | `maxDepth`, `maxDepth_attained`, `le_maxDepth` | [Depth.lean](ModalDistribution/Examples/ThyHBB4/Depth.lean) |
| Finite-history bound | `maxDepth_bounded` | [Depth.lean](ModalDistribution/Examples/ThyHBB4/Depth.lean) |
| Revised note §3.3, equations (1)–(16), CM, cap | `Legal`, `ProtocolCM` | [Axioms.lean](ModalDistribution/Examples/ThyHBB4/Axioms.lean) |
| Lemma 4.1, conflict-depth lower bound | `CM.conflict_yields_depth_chain` | [CM.lean](ModalDistribution/Examples/ThyHBB4/CM.lean) |
| Corollary 4.2, dominance and legality | `CM.conflicting_rank_lt`, `CM.high_vote_legal` | [CM.lean](ModalDistribution/Examples/ThyHBB4/CM.lean) |
| Lemma 5.1, provenance | `vote_provenance`, `deliver_provenance` | [Safety.lean](ModalDistribution/Examples/ThyHBB4/Safety.lean) |
| Theorem 5.2, agreement | `CM.agreement` | [CM.lean](ModalDistribution/Examples/ThyHBB4/CM.lean) |
| Lemma 5.4, capped round progression | `capped_round_progress` | [Liveness.lean](ModalDistribution/Examples/ThyHBB4/Liveness.lean) |
| Theorem 5.5, Liveness 1 | `CM.livenessOne` | [CM.lean](ModalDistribution/Examples/ThyHBB4/CM.lean) |
| Theorem 5.6, Liveness 2 | `CM.livenessTwo` | [CM.lean](ModalDistribution/Examples/ThyHBB4/CM.lean) |
| Finite nonvacuity of the corrected protocol | `FiniteModel.finite_protocol_nonvacuous` | [FiniteModel.lean](ModalDistribution/Examples/ThyHBB4/FiniteModel.lean) |

The conflict-depth theorem constructs a chain with pairwise-distinct rows, enough
for the exact MaxDepth bound. Its proof uses CM's strict row expansion at each
inductive step. On this branch votes carry no source learner, so every
certificate body is an event atom and Knowledge applies to it directly.


## HBB4: causal monotonicity and vote monotonicity

`BaseProtocol` contains the shared capped rules and participant-local correlation
persistence. `ProtocolCM` extends it with causal monotonicity and `ProtocolVM`
with vote monotonicity. The SW and CW theories of `hbb4_weaker_coherence.pdf`
(Definitions 2.1–2.2) were formalized on this branch for a while and then
removed: with the lowered decision threshold CW cannot prove agreement and SW
cannot prove Liveness 2, while VM — switch coherence together with the
round-zero instance of causal monotonicity — proves everything, so it replaces
both.

| Source claim | Declaration | File |
| --- | --- | --- |
| Vote monotonicity | `VoteMonotonicity`, `ProtocolVM` | [Axioms.lean](ModalDistribution/Examples/ThyHBB4/Axioms.lean) |
| CM ⇒ VM | `ProtocolCM.toVM` | [VM.lean](ModalDistribution/Examples/ThyHBB4/VM.lean) |
| Strict nonempty row-chain invariant | `StrictEndingDepthChain` | [StrictDepth.lean](ModalDistribution/Examples/ThyHBB4/StrictDepth.lean) |
| VM conflict-depth | `VM.conflict_yields_strict_depth_chain`, `VM.conflicting_rank_lt` | [VM.lean](ModalDistribution/Examples/ThyHBB4/VM.lean) |
| VM agreement and liveness | `VM.agreement`, `VM.livenessOne`, `VM.livenessTwo` | [VM.lean](ModalDistribution/Examples/ThyHBB4/VM.lean) |
| Common finite nonvacuity | `FiniteModel.finite_protocol_nonvacuous` | [FiniteModel.lean](ModalDistribution/Examples/ThyHBB4/FiniteModel.lean) |

**Lowered-threshold experiment (branch `test-lower-depth`).** Two changes to
the rules and one to the depth measure:

1. `maxDepth` (`Depth.lean`) is the maximum number of row *changes* along a
   causal chain (`DepthChain M R a n` has `n + 1` worlds), i.e. one less than
   before; it can be `0`. `EndingDepthChain`/`StrictEndingDepthChain` of index
   `n` now bound `n ≤ maxDepth`.
2. `Deliver?` and `Deliver!` use `maxDepth(l)` (in the new count). The backward
   round cap `voteCap` (revised note §3.2) is removed: no proof uses it, and
   `voteSuccForward`'s `n < maxDepth l` premise is the only bound needed.
3. `Vote0?` justifies a round-zero transfer by a *single observed vote*
   `♢↓ Vote(l', v, m)`, at any rank `m`, for some `l'` correlated with the target
   at the voting world, rather than a quorum one rank below the decision rank.
   The forward rule `Vote0V!` keeps the decision rank `m = maxDepth(l')` as its
   premise. This is what makes Liveness 2 work when `maxDepth(l') = 0`, since the
   delivery certificate itself contains such votes, and it is a
   `KnowledgeBody.known` body. The proofs never use the rank of the backward
   justification: CM's base case only needs the observed vote to exist (to
   contradict minimality when `l'` is in the observer's row) and provenance only
   needs it to trace back to a proposal.
4. Votes have no source learner: `vote l v n` (target, value, round). The former
   Vote-source rule (8) is absorbed into `Vote0?`'s correlation requirement, and
   `fixedSourceCertificate` collapses into `voteCertificate`. `voteSuccForward`
   drops its source side condition.
5. Backward legality (7) is replaced by `voteNonEquivocation`, a *switch rule at the vote's own round*:
   `Vote(l,v,n) → ↓Vote(b,u,n) → l ⋈ b → u ≠ v → ∃ c ⋈ l, m > n. ♢↓Vote(c,v,m)`.
   A participant is constrained only by its own earlier same-round vote for a
   different value and a correlated learner. This is exactly what the
   depth-chain step consumes (the two predecessor votes come from
   `quorum_pair_before`, hence share a signer); `Legal` in its original form
   survives only as the premise of the forward rules, which the liveness proofs
   establish at final worlds.
6. The forward-rule side condition `Legal` is replaced by
   `UncontestedOrDelivered M σ w l v`: either no vote for a value other than `v`
   has been observed for any learner correlated with `l`, or a delivery of `v`
   has been observed for some learner `c` correlated with `l` whose decision
   rank `maxDepth c` exceeds the rank of every such conflicting vote. Since it
   occurs only as a premise of forward rules, this *strengthening* of the
   condition weakens the theory. It is exactly what the liveness proofs
   establish at final worlds: vacuously under a unique proposal (Liveness 1),
   and from the source delivery together with `conflicting_rank_lt` (Liveness
   2). The rank bound is kept (rather than the weaker "some delivery observed")
   so that the obligation is always dischargeable by a participant that votes
   whenever the backward rules allow: the delivery certificate contains a
   rank-`maxDepth c` vote for `v`, which outranks any conflicting same-round
   vote the participant may itself have cast, clearing `voteNonEquivocation`.

7. `Deliver?` gains a fast path: a delivery for `l` may instead be backed by
   (i) an echo for `v` from every participant that is sequential in the
   delivering world's past (`□[] (seq ⇒ ↓echo v)`), i.e. from everyone the
   deliverer has not yet seen equivocate — checkable by the deliverer, since
   sequentiality at a world only concerns events in that world's past — together
   with (ii) the end-of-time guarantee `⤒(l ⋈ l ⇒ □[[l]] seq)`: if `l` is
   correlated with itself at the end of time, some `l`-quorum is sequential at
   the end of time. Clause (ii) is the only thing a deliverer must know about `l`
   to use the fast path, and participants never reason about it otherwise; it
   replaces the earlier separate axiom `sequentialQuorum` (and the learner set
   `sequentialQuorumRequired`). Safety does not use depth. Under vote
   monotonicity any observed vote for a learner in `l`'s row traces back to an
   echo quorum `X` of a learner correlated with `l` at the root event; `X` meets
   the quorum `Q_l` from (ii) (sequential at the end of time, hence at every
   possible world, `isSequential_of_possible`); the common member is sequential
   at the observer, hence at the earlier delivery event, hence (by (i)) echoed
   `v`, and it echoed the other value too, so the values agree
   (`value_of_echo_unanimity_at`, `FastPath.lean`); two fast deliveries agree
   because any member of `Q_l` echoed both values. Because (ii) is guarded by
   correlation at the *end of time*, `agreement_at` and
   `uncontestedOrDelivered_of_delivery` take the learners' correlation at every
   final world (as `agreement` and Liveness 2 already do). Liveness 2 from a fast
   delivery goes through the echo rule: the destination's live quorum is
   sequential everywhere (`LiveSeq`), hence echoed, giving a live echo quorum
   (`live_echo_quorum_of_sequentialEchoes`) and a live round-zero quorum by
   `Vote0!` (`zero_quorum_of_delivery`). `deliver_provenance` assumes the learner
   is correlated at the deliverer's final world.

   Alternatives examined and rejected (each admits a participant that echoes the
   other value on a branch the deliverer has not seen, or lets two fast
   deliveries pick different witnesses): an ordinary echo certificate; a quorum
   of participants sequential at the delivery event who echoed `v`; a quorum of
   such echoers for every learner, even with all quorums intersecting; a
   `v`-echoer in every quorum intersection (sound for agreement, but Liveness 2
   fails since the destination gets no certificate of its own). Without clause
   (ii) the present clause is unsound even if all quorums intersect; the
   alternative assumption that would replace it is intersection *with*
   sequentiality — every pair of quorums, of any two learners, shares a
   participant sequential at the world — i.e. `correlationSeq` without its
   correlation premise.

8. **Realized depth vs. static budget.** HBB4's rules use the realized `maxDepth`
   of the completed model as the decision rank — an omniscient quantity, so
   HBB4 is a specification rather than an implementation. The implementable
   variant lives in `ThyAgreement`: its `ProtocolSignature` carries
   `depthBound : Value → Nat`, `BaseProtocol` has the environment axiom
   `depthBound_dominates : maxDepth M l ≤ depthBound l`, and `Deliver?`,
   `Deliver!`, `Vote0V!`, `VoteN!` and `UncontestedOrDelivered` use the budget.
   The correctness proofs only ever need the decision rank to be at least the
   realized depth (`conflicting_rank_lt` takes `maxDepth ≤ n`), so they go
   through in both. `ThyAgreement/FromHBB4.lean` proves HBB4 ⇒ ThyAgreement by
   instantiating the budget with the realized depth (`σ.toAgreement M`), under
   which dominance is reflexivity.

9. **Depth lower bound (`ModalDistribution/LowerBound/`).** For every `D` there
   are a topology and an exposure-based correlation relation on which (i) in
   every `BaseProtocol` model, `Q`-only `L`-deliveries are at least
   `maxDepth(L) + 4` deep (`delivery_depth_of_usesOnly`: `propose, echo,
   vote 0 … vote maxDepth, deliver`), hence at least `D + 4` deep in models
   realizing `maxDepth(L) ≥ D`, and (ii) a causally monotone HBB4 model realizes
   `maxDepth(L) = D` and delivers at exactly `D + 4` (`Witness.hbb4_witness`)
   (`hbb4_depth_lower_bound`). The `ThyAgreement` version
   (`LowerBoundAgreement/`, `agreement_depth_lower_bound`) is the same statement
   with `depthBound L = D`. The general version for arbitrary correct
   protocols, `fuse_depth_lower_bound` (`LowerBound/FuseLowerBound/FuseLowerBound/Theorem.lean`; existential
   form `depth_lower_bound`), is proved from agreement and liveness alone for
   protocols closed under locality, free proposals and fair completion, for
   honest `Q`-only deliveries, on a topology with finitely many participants and
   learners; see `docs/depth-gap.md`. `LowerBound/HBB4Analysis/HBB4Protocol.lean`
   instantiates it with the budgeted theory `Examples/ThyHBB4C` (HBB4 with
   `depthBound` in place of `maxDepth`, plus the `Depth` rule), assuming only
   HBB4's fair-completion property on that topology (`Completion`).

10. **ThyAgreement (`Examples/ThyAgreement`, `LowerBoundAgreement/`).** A
    generalization of HBB4 with the static depth budget of item 8 that assumes
    agreement, Liveness 1 and Liveness 2 as axioms of `BaseProtocol` and none
    of HBB4's event rules (those are commented out in `ThyAgreement/Axioms.lean`;
    `ThyLive`, `depthBound_dominates` and the correlation axioms remain).
    `ThyAgreement/FromHBB4.lean` shows HBB4 ⇒ ThyAgreement for CM and for VM
    (`ProtocolCM.toAgreement`, `ProtocolVM.toAgreement`, for the reading
    `σ.toAgreement M`); the base-rule-only implication is gone since agreement
    needs a coherence condition. The HBB4 lower bound's witness half holds for
    ThyAgreement (`agreement_witness`) but its lower-bound half fails
    (`agreement_depth_lower_bound_fails`): `Counterexample.model D` realizes
    `maxDepth(L) = D` and delivers with empty past.

Consequences per coherence condition:

* **CM** (`CM.lean`): unchanged proof. Its chain lemma turns conflicting votes of
  ranks `≥ r` into `r + 1` row changes, using causal monotonicity at round zero
  for the extra change, so a conflict at rank `maxDepth(a)` is impossible.
  Agreement, Liveness 1 and Liveness 2 all hold.
* **VM** (`VM.lean`): `ProtocolVM` assumes the single axiom `VoteMonotonicity`:
  the target of an observed vote keeps, at the vote event, every correlation it
  has at the observer, whenever the vote is at round zero or is the later vote
  of a same-signer, same-round switch between learners the observer correlates.
  These are exactly the instances of causal monotonicity the CM proofs consume:
  the switch instance at the inductive step, the round-zero instance at the
  minimal transfer vote of the base case; the third use in CM (extending a
  chain) disappears once chains are strict. The CM proof ports verbatim
  otherwise, so agreement, Liveness 1 and Liveness 2 all hold. `ProtocolCM.toVM`
  records CM ⇒ VM. VM is strictly weaker than CM: it constrains only vote
  events, and only the target's row.

Provenance, proposal initialization, bounded round progression, and certificate
transfer are shared over `BaseProtocol`.

The strictness witnesses from Section 5 and the optional finite-learner counting
bound from Section 6 are not formalized. They are not premises of correctness:
exact MaxDepth is already finite by the history-height bound.

## Semantic and paper-facing statements

For each `ThyHBB1`, `ThyHBB2`, and `ThyHBB3` namespace, `agreement`,
`livenessOne`, `livenessTwo`, and `correctness` are semantic proof interfaces;
the corresponding `_modal` results give the paper formulas in the same files.
HBB4 uses the same convention in each of `ThyHBB4.CM` and `ThyHBB4.VM` for its
three correctness theorems.

The common checked correspondences are `Logic.occurrence_agreement_iff`,
`Logic.occurrence_liveness_iff`, `Logic.uniqueOccurrence_iff_end`,
`Logic.correlated_final_iff_end`, and `Logic.quorum_final_iff_end` in
[Properties/Satisfaction.lean](ModalDistribution/Logic/Properties/Satisfaction.lean).
They preserve participant quantification, causal observation, and the full-history
meaning of `sometime`. Theory axioms quantify over possible worlds, whereas
occurrence predicates quantify over actual events. Final-world predicates evaluate
at the full history for the named participant.

HBB4's axiom fields cite the repaired note's equation numbers directly.
`maxDepth` is model-global; correlation and legality depend on their explicit world.
The natural-number quantifiers in legality are semantic schemata, not extra values
in the formula language.
