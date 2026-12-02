import ModalDistribution.Examples.ThyHBB4C.Depth
import ModalDistribution.Examples.HBB
import ModalDistribution.Examples.ThyLive

/-!
# Theory `ThyHBB4C`

The rules are grouped as in the paper's figures (`docs/hbb4c.tex`):

* `BackwardRules` — what an event presupposes about its own causal past
  (`Echo?`, `Vote0?`, `VoteN?`, `DeliverSlow?`, `DeliverFast?`) together with the
  non-equivocation rules (`EchoNE`, `VoteNE`). Each is local to the event.
* `EnvRules` — assumptions on the environment: the depth budget dominates the
  realized depth, and the correlation relation is sequentially witnessed,
  symmetric, transitive and persistent.
* `ForwardRules` — what live participants are obliged to do
  (`Echo!`, `Vote0E!`, `Vote0V!`, `VoteN!`, `DeliverSlow!`, `DeliverFast!`).

`BaseProtocol` is their conjunction with `ThyLive`; `ProtocolCM` and `ProtocolVM`
add a coherence assumption on the correlation relation.

There are two delivery events. `deliverSlow l v` is backed by a certificate at
the decision rank `depthBound l`. `deliverFast l v` is backed by an echo of `v`
from every participant not yet seen to equivocate. Slow deliveries agree
outright; fast deliveries agree — with each other and with slow ones — for
learners `l` satisfying `seqQuorum l` at the end of time (`FastPath.lean`).

Natural ranks index event symbols; they are Lean quantifiers, outside the
formula value sort, so the rules are semantic schemata over possible worlds
(`w.time ⪯ M.history.val`) rather than members of a `Set (Formula S)`.
-/

namespace ModalDistribution.Examples.ThyHBB4C

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open scoped Formula PreHistory

set_option autoImplicit false

variable {S : Signature}

/-- The vocabulary. Round numbers index the vote symbols. -/
structure ProtocolSignature (S : Signature) where
  liveSymb : S.PredSymb
  correlationSymb : S.PredSymb
  proposeSymb : S.EventSymb
  echoSymb : S.EventSymb
  voteSymb : Nat → S.EventSymb
  deliverSlowSymb : S.EventSymb
  deliverFastSymb : S.EventSymb
  /-- The static depth budget per learner: the decision rank of slow delivery. -/
  depthBound : S.Value → Nat

namespace ProtocolSignature

variable (σ : ProtocolSignature S)

def propose (v : S.Value) : Formula S := ofEvent ⟨σ.proposeSymb, [v]⟩

def echo (v : S.Value) : Formula S := ofEvent ⟨σ.echoSymb, [v]⟩

/-- `Vote_n(l, v)`: target learner, value, round. -/
def vote (l v : S.Value) (n : Nat) : Formula S := ofEvent ⟨σ.voteSymb n, [l, v]⟩

def deliverSlow (l v : S.Value) : Formula S := ofEvent ⟨σ.deliverSlowSymb, [l, v]⟩

def deliverFast (l v : S.Value) : Formula S := ofEvent ⟨σ.deliverFastSymb, [l, v]⟩

/-- A delivery of either kind. -/
def deliver (l v : S.Value) : Formula S := σ.deliverSlow l v ∨ᶠ σ.deliverFast l v

/-- `l ⋈ l'`. -/
def correlation (a b : S.Value) : Formula S := ofPredicate ⟨σ.correlationSymb, [a, b]⟩

def live : Formula S := predicate0 σ.liveSymb

/-- `□↓[l] Vote_n(l, v)`: an `l`-quorum of rank-`n` votes. -/
def voteCertificate (l v : S.Value) (n : Nat) : Formula S := □ᶠ↓[[l]] (σ.vote l v n)

/-- `□↓[l] Echo(v)`: an `l`-quorum of echoes. -/
def echoCertificate (l v : S.Value) : Formula S := □ᶠ↓[[l]] (σ.echo v)

/-- `□[] (seq ⇒ ↓Echo(v))`: everyone not seen to equivocate has echoed `v`. The
justification of a fast delivery. -/
def seqEchoes (v : S.Value) : Formula S := □ᶠ[] (Formula.seq ⇒ᶠ ↓ᶠ (σ.echo v))

/-- `l ⋈ l ⇒ □[l] seq`: if `l` is correlated with itself, some `l`-quorum is
sequential. Valid at the end of time, this is what makes fast deliveries for
`l` safe. -/
def seqQuorum (l : S.Value) : Formula S := σ.correlation l l ⇒ᶠ □ᶠ[[l]] Formula.seq

end ProtocolSignature

variable {P : Type} [Nonempty P]

/-- `UoO(l, v)`, *uncontested or outranked*: the side condition of the forward
voting rules on a value `v` for learner `l`, judged at the world `w` where the
rule fires. Every observed vote for another value, for a learner correlated with
`l`, is outranked by an observed vote for `v`, for a learner correlated with `l`.
It is local to `w`, and is exactly the licence `VoteNE` gives for changing a
vote, so a participant can always discharge the obligation. The liveness proofs
establish it vacuously under a unique proposal or after a fast delivery, and
from the source's decision-rank vote for Liveness 2. -/
def UncontestedOrOutranked (M : Model S P) (σ : ProtocolSignature S)
    (w : World P S.EventType) (l v : S.Value) : Prop :=
  ∀ b u n, Correlated M σ.correlationSymb w b l → u ≠ v →
    (ObservedAt M w (σ.vote b u n)) →
    ∃ c m, n < m ∧
      Correlated M σ.correlationSymb w c l ∧ (ObservedAt M w (σ.vote c v m))

/-! ## Backward rules -/

/-- What an event presupposes about its own causal past. Every rule is local to
the displayed world: it mentions only that world, its past, the quorums, and the
correlation relation there. -/
structure BackwardRules (M : Model S P) (σ : ProtocolSignature S) : Prop where
  /-- `Echo?`: `Echo(v) ⇒ ♢↓ Propose(v)`. -/
  echo? : ∀ {w}, w.time ⪯ M.history.val → ∀ {v},
    (⟪w⟫ ⊨[M] σ.echo v) → (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (σ.propose v))
  /-- `Vote0?`: `Vote_0(l, v) ⇒ □↓[l] Echo(v) ∨ ∃ l' ⋈ l, ∃ m, ♢↓ Vote_m(l', v)`. -/
  vote0? : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] σ.vote l v 0) →
    (⟪w⟫ ⊨[M] σ.echoCertificate l v) ∨
      ∃ s m, Correlated M σ.correlationSymb w l s ∧
        (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote s v m))
  /-- `VoteN?`: `Vote_{n+1}(l, v) ⇒ □↓[l] Vote_n(l, v)`. -/
  voteN? : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v n},
    (⟪w⟫ ⊨[M] σ.vote l v (n + 1)) → (⟪w⟫ ⊨[M] σ.voteCertificate l v n)
  /-- `DeliverSlow?`: `DeliverSlow(l, v) ⇒ □↓[l] Vote_{D(l)}(l, v)`. -/
  deliverSlow? : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] σ.deliverSlow l v) → (⟪w⟫ ⊨[M] σ.voteCertificate l v (σ.depthBound l))
  /-- `DeliverFast?`: `DeliverFast(l, v) ⇒ □[] (seq ⇒ ↓Echo(v))`. -/
  deliverFast? : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] σ.deliverFast l v) → (⟪w⟫ ⊨[M] σ.seqEchoes v)
  /-- `EchoNE`: `Echo(v) ⇒ ↓Echo(v') ⇒ v = v'`. -/
  echoNE : ∀ {w}, w.time ⪯ M.history.val → ∀ {v u},
    (⟪w⟫ ⊨[M] σ.echo v) → (⟪w⟫ ⊨[M] ↓ᶠ (σ.echo u)) → v = u
  /-- `VoteNE`: you cannot vote for a different value (for a correlated learner,
  at the same round) unless you have seen a deeper vote for the value you are now
  voting for (for a correlated learner):
  `Vote_n(l, v) ⇒ ↓Vote_n(l', v') ⇒ l ⋈ l' ⇒ v ≠ v' ⇒ ∃ l'' ⋈ l, ∃ m > n, ♢↓ Vote_m(l'', v)`. -/
  voteNE : ∀ {w}, w.time ⪯ M.history.val → ∀ {l b v u n},
    (⟪w⟫ ⊨[M] σ.vote l v n) → (⟪w⟫ ⊨[M] ↓ᶠ (σ.vote b u n)) →
    Correlated M σ.correlationSymb w l b → u ≠ v →
    ∃ c m, n < m ∧ Correlated M σ.correlationSymb w l c ∧
      (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote c v m))

/-! ## Environment rules -/

/-- Assumptions on the environment: nothing here constrains what participants
do. -/
structure EnvRules (M : Model S P) (σ : ProtocolSignature S) : Prop where
  /-- `Depth`: along no causal chain does a learner's correlation row change more
  than `D(l)` times. -/
  depthBound_dominates : ∀ l, maxDepth M (Correlated M σ.correlationSymb) l ≤ σ.depthBound l
  /-- `⋈seq`: `l ⋈ l' ⇒ ♢[l l'] seq`. -/
  correlationSeq : ∀ {w}, w.time ⪯ M.history.val → ∀ {a b},
    Correlated M σ.correlationSymb w a b → (⟪w⟫ ⊨[M] ♢ᶠ[[a, b]] Formula.seq)
  /-- `⋈symm`: `l ⋈ l' ⇒ l' ⋈ l`. -/
  correlationSymm : ∀ {w}, w.time ⪯ M.history.val → ∀ {a b},
    Correlated M σ.correlationSymb w a b → Correlated M σ.correlationSymb w b a
  /-- `⋈tran`: `l ⋈ l' ⇒ l' ⋈ l'' ⇒ l ⋈ l''`. -/
  correlationTrans : ∀ {w}, w.time ⪯ M.history.val → ∀ {a b c},
    Correlated M σ.correlationSymb w a b → Correlated M σ.correlationSymb w b c →
    Correlated M σ.correlationSymb w a c
  /-- `⋈⇓`: `l ⋈ l' ⇒ ⇓(l ⋈ l')`: correlation persists along a participant's own past. -/
  correlationPast : ∀ {w}, w.time ⪯ M.history.val → ∀ {a b},
    Correlated M σ.correlationSymb w a b → ∀ {u}, u ≪ w → u.place = w.place →
    Correlated M σ.correlationSymb u a b

/-! ## Forward rules -/

/-- What live participants are obliged to do. As in the paper, each rule has the
shape `↕(live ∧ φ) ⇒ ↕ψ`: if at some event of the participant it is live and `φ`
holds, then at some event of the participant `ψ` holds. In the voting rules `φ`
includes the side condition `UoO`, which is not a formula (it quantifies over
rounds), so those rules are stated at the event `t` where `live ∧ φ` holds; this
is the same thing, since `↕ψ` depends only on the participant. No forward rule
refers to the end of time. -/
structure ForwardRules (M : Model S P) (σ : ProtocolSignature S) : Prop where
  /-- `Echo!`: `↕(live ∧ ♢↓ Propose(v)) ⇒ ∃ v', ↕Echo(v')`. -/
  echo! : ∀ {w}, w.time ⪯ M.history.val → ∀ {v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) →
    ∃ u, (⟪w⟫ ⊨[M] ↕ᶠ (σ.echo u))
  /-- `Vote0E!`: `↕(live ∧ UoO(l, v) ∧ □↓[l] Echo(v)) ⇒ ↕Vote_0(l, v)`. -/
  vote0E! : ∀ {t}, t ∈ M.history.val → ∀ {l v},
    (⟪t⟫ ⊨[M] σ.live) → UncontestedOrOutranked M σ t l v →
    (⟪t⟫ ⊨[M] σ.echoCertificate l v) → (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  /-- `Vote0V!`:
  `↕(live ∧ UoO(l, v) ∧ ⇕(l ⋈ l') ∧ ♢↓ Vote_{D(l')}(l', v)) ⇒ ↕Vote_0(l, v)`. -/
  vote0V! : ∀ {t}, t ∈ M.history.val → ∀ {l s v},
    (⟪t⟫ ⊨[M] σ.live) → UncontestedOrOutranked M σ t l v →
    (⟪t⟫ ⊨[M] ⇕ᶠ (σ.correlation l s)) →
    (⟪t⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote s v (σ.depthBound s))) →
    (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  /-- `VoteN!`: for `n < D(l)`,
  `↕(live ∧ UoO(l, v) ∧ □↓[l] Vote_n(l, v)) ⇒ ↕Vote_{n+1}(l, v)`. -/
  voteN! : ∀ {t}, t ∈ M.history.val → ∀ {l v n},
    n < σ.depthBound l →
    (⟪t⟫ ⊨[M] σ.live) → UncontestedOrOutranked M σ t l v →
    (⟪t⟫ ⊨[M] σ.voteCertificate l v n) →
    (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v (n + 1)))
  /-- `DeliverSlow!`: `↕(live ∧ □↓[l] Vote_{D(l)}(l, v)) ⇒ ↕DeliverSlow(l, v)`. -/
  deliverSlow! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.voteCertificate l v (σ.depthBound l))) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverSlow l v))
  /-- `DeliverFast!`: `↕(live ∧ □[] (seq ⇒ ↓Echo(v))) ⇒ ↕DeliverFast(l, v)`: a live
  participant that has an echo of `v` from everyone it has not seen equivocate
  delivers `v` fast, for every learner. -/
  deliverFast! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.seqEchoes v)) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverFast l v))

/-! ## The theory -/

/-- `ThyHBB4C` without a coherence assumption: `ThyLive` and the three groups of
rules. -/
structure BaseProtocol (M : Model S P) (σ : ProtocolSignature S) : Prop
    extends BackwardRules M σ, EnvRules M σ, ForwardRules M σ where
  /-- Include the axioms of `ThyLive`. -/
  thyLive : M ⊨ᵀ ThyLive σ.liveSymb

/-- `⋈mono`: correlation at a world holds at every causal predecessor. -/
def CausalMonotonicity (M : Model S P) (σ : ProtocolSignature S) : Prop :=
  ∀ {w}, w.time ⪯ M.history.val → ∀ {a b},
    Correlated M σ.correlationSymb w a b → ∀ {u}, u ≪ w → Correlated M σ.correlationSymb u a b

/-- Vote monotonicity: the target of an observed vote keeps, at the vote event,
every correlation it has at the observer — for every round-zero vote, and for
the later vote of a same-signer, same-round switch between correlated learners.
These are the two instances of causal monotonicity the correctness proofs use
(the second is a switch-coherence condition); each constrains only vote events
and only the
target's row. -/
def VoteMonotonicity (M : Model S P) (σ : ProtocolSignature S) : Prop :=
  ∀ {w}, w.time ⪯ M.history.val → ∀ {g : World P S.EventType} {c v : S.Value} {n : Nat},
    g ≪ w → (⟪g⟫ ⊨[M] σ.vote c v n) →
    (n = 0 ∨ ∃ b u, u ≠ v ∧ Correlated M σ.correlationSymb w b c ∧
      (⟪g⟫ ⊨[M] ↓ᶠ (σ.vote b u n))) →
    ∀ a, Correlated M σ.correlationSymb w c a → Correlated M σ.correlationSymb g c a

/-- `ThyHBB4C` with causal monotonicity. -/
structure ProtocolCM (M : Model S P) (σ : ProtocolSignature S)
    : Prop extends BaseProtocol M σ where
  causalMonotone : CausalMonotonicity M σ

/-- `ThyHBB4C` with vote monotonicity. -/
structure ProtocolVM (M : Model S P) (σ : ProtocolSignature S)
    : Prop extends BaseProtocol M σ where
  voteMonotone : VoteMonotonicity M σ

instance {M : Model S P} {σ : ProtocolSignature S} :
    Coe (ProtocolCM M σ) (BaseProtocol M σ) := ⟨ProtocolCM.toBaseProtocol⟩

instance {M : Model S P} {σ : ProtocolSignature S} :
    Coe (ProtocolVM M σ) (BaseProtocol M σ) := ⟨ProtocolVM.toBaseProtocol⟩

end ModalDistribution.Examples.ThyHBB4C
