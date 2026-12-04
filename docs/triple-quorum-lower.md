# A checked lower bound for the constant-total case

`TripleQuorumLower.cap_three_boundary` proves the following necessary condition under the original conventions.

Let participants have a finite covering list, let all learners use one quorum system `L`, and let correlation be constant and total. Suppose there are two distinct payloads and at least one protected learner. If one correct protocol with hiding completion serves every protected target within depth three, then either:

1. a participant belongs to every quorum and is the sole intersection of two quorums; or
2. every three quorums have at least two distinct common participants.

The theorem uses `SeedProtectedOptimum.RealizableOn`, so the protocol has `Local.CorrectOn` for the supplied protected learner list, hiding completion, the original environment, the original `ThyLive`, and the original existential target objective. The proof requires neither a finite payload type nor any restriction on auxiliary events before the proposal. The environment in the statement is the original zero-budget constant-total environment. Other budgets have the same environment under constant total correlation (`ConstantTotalOptimum.environment_eq_zero`).

This is the lower-bound half of the exact constant-total classification. The matching depth-three construction and the full 2/3/4 formula are in [constant-total-classification.md](constant-total-classification.md).

## Formal endpoints

The file is `ModalDistribution/LowerBound/ConstantTotal/TripleQuorumLower.lean`.

- `minimal_pair` selects an inclusion-minimal quorum-pair intersection below a given quorum-pair intersection. For each selected point `q`, requiring all participants outside that intersection, together with `q`, to be sequential suffices for the original environment.
- `other_author_down` proves that, in a depth-at-most-three target cone, a world authored by someone other than the designated deliverer cannot observe a world of that deliverer. The original `AfterProposal` condition supplies the depth-two lower bound for the deliverer's worlds.
- `exchange` proves a two-profile hiding contradiction, allowing the two target cones to have different designated deliverers.
- `triple_of_cap_three` proves that every triple quorum intersection is nonempty.
- `cap_three_boundary` proves the stronger compulsory-hub-or-two-points condition above.

## Proof

Write `J = U ∩ Z` for an inclusion-minimal nonempty quorum-pair intersection. Its minimality implies that, for every `q ∈ J`, the sequential profile

\[
S_q=(P\setminus J)\cup\{q\}
\]

meets every quorum-pair intersection. Therefore a history in which each participant in `S_q` is sequential satisfies the original constant-total environment.

Suppose a quorum `R` meets `J` in at most one point, and choose `q₀,q₁ ∈ J` so that `q₀ ∉ R` and `J ∩ R ⊆ {q₁}`. In the empty-intersection case the choices may be equal. In the singleton-intersection case choose `q₁` to be its member and `q₀` to be another member of `J`.

Take opposite-payload target cones `C₀,C₁` using quorums `U,Z`, with designated deliverers `q₀,q₁`. If both depths are at most three, `AfterProposal` implies that the subhistory obtained from `Cᵢ` by deleting every world authored by `qᵢ` remains hereditary. Denote these histories by `X₀,X₁`.

The union `C₀ ∪ X₁` is an allowed execution by locality. Every participant outside `J` has worlds from at most one original cone; `q₁` also has worlds from only `C₀`. Thus every participant in `S_{q₁}` is sequential. In addition, every participant in `R` is sequential because `R ∩ J ⊆ {q₁}`. The original environment holds.

Apply hiding completion with exactly `R` live and visible old history `X₀ ∪ X₁`. Every live-authored old world is visible because `q₀ ∉ R`. Cascade termination propagates the first cone's delivery value to a participant of `R`.

Now delete the hidden worlds authored by `q₀` and graft back the complete second cone `C₁`. Hiding guarantees that the retained continuation is hereditary and its new worlds observe no deleted old world. Locality permits the graft. Every participant in `S_{q₀}` remains sequential: `q₀` has worlds only from `C₁`; outside `J`, live authors' worlds occur in the same fair completion and nonlive authors' worlds occur in one original honest cone. Therefore the original environment again holds. This final execution has both the propagated first value and the second cone's opposing value, contradicting Agreement.

To obtain the stated boundary, suppose some triple quorum intersection has at most one member. Choose an inclusion-minimal quorum-pair intersection below its first pair. If that intersection has at least two members, the exchange applies directly. If it is a singleton `{h}`, depth-three feasibility first forces `h` to belong to every quorum; otherwise an empty triple intersection gives the equal-deliverer version of the exchange. Thus `{h}` is the compulsory forced-hub alternative.

## Verification

From the repository root:

```sh
lake build
lake exe axiom-audit
```

`lake exe axiom-audit` checks that every declaration in the library depends only on `propext`, `Classical.choice` and `Quot.sound`, which catches `sorry` and custom axioms.
