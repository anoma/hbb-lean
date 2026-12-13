import ModalDistribution.Examples.ThyHBB4C.Depth
import ModalDistribution.Examples.ThyHBB4C.Axioms
import ModalDistribution.Examples.ThyHBB4C.Semantics
import ModalDistribution.Examples.ThyHBB4C.Safety
import ModalDistribution.Examples.ThyHBB4C.Liveness
import ModalDistribution.Examples.ThyHBB4C.LivenessTwo
import ModalDistribution.Examples.ThyHBB4C.StrictDepth
import ModalDistribution.Examples.ThyHBB4C.FastPath
import ModalDistribution.Examples.ThyHBB4C.VM
import ModalDistribution.Examples.ThyHBB4C.FiniteModel

/-!
# `ThyHBB4C`

HBB4 with a static depth budget, its rules grouped as `BackwardRules`,
`EnvRules` and `ForwardRules` (`Axioms.lean`), and two delivery events:
`deliverSlow` (certificate at the budget rank) and `deliverFast` (an echo from
everyone not seen to equivocate). `VM.lean` proves agreement, Liveness 1 and
Liveness 2 for the slow path outright, and agreement and Liveness 2 for the fast
path for learners satisfying `seqQuorum` at the end of time. `FiniteModel.lean`
gives a finite live execution with both kinds of delivery. The paper-style
presentation is `docs/hbb4c.tex`; the protocol instance built from the three
groups is `LowerBound/HBB4Analysis/HBB4Protocol.lean`.
-/
