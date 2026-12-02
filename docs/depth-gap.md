# How deep must a delivery be? The depth gap for heterogeneous broadcast

## 0. About this document

This is a handoff. It is written for someone who has not seen this problem
before and is going to work on it, possibly alongside others working on
different lines of attack. It tries to be self-contained: it introduces the
broadcast problem, the framework in which protocols are represented here, the
protocol under study (HBB4), the open question, what has been proved, and what
has been tried without success.

Sections 2 to 4 are background. Sections 5 to 9 state the problem and the
results. Section 10 collects approaches that have not (yet) led anywhere.
Section 11 lists lines of attack that can be pursued independently. Section 12
is about working in the repository.

A claim in Sections 2 to 9 is proved in Lean (kernel-checked, no `sorry`, only
the three standard axioms) unless it is marked as a *hand argument* or as *read
off the rules*. Lean names are given so that each claim can be found. Paths are
relative to `ModalDistribution/` unless they start with `docs/`.

The state of play, in one table:

| Claim | Status |
|---|---|
| HBB4 is correct (Agreement and both termination properties) | Proved |
| In HBB4, a delivery by an honest quorum on its own has depth at least `B + 4` | Proved for the specification variant; read off the rules for the budgeted variant |
| That depth is attained | Proved, by a witness model, for the specification variant |
| Every correct protocol needs depth at least `B + 3` in that situation, for `B ≥ 1` | Proved, for finitely many participants and values, for a notion of protocol that still needs one more repair (Section 8.6) |
| HBB4 is an instance of "every correct protocol" | No: the fair-completion property it would need is false as stated (Section 8.6) |
| Some protocol delivers at `B + 3` on the topology used for the lower bound | Hand argument and bounded model checking; not mechanised (Section 9.1) |
| Whether `B + 4` is forced on some other topology | Open |

Read Section 8.6 before relying on the lower bound. An earlier statement of
the theorem assumed infinitely many participants and values and was vacuous for
that reason; that has been repaired. A second problem has not: the theorem asks
that a protocol can be completed with any sequential participants live, and
that is too much to ask of HBB4 or of any protocol like it. The argument is not
in doubt, but the hypotheses have to be restated once more (Section 11.1).

## 1. The problem in brief

HBB4 is a reliable-broadcast protocol for a setting in which different
observers trust different sets of participants. It delivers a value at the end
of a causal chain: a proposal, an echo, a vote at each rank from `0` up to a
decision rank `B`, and then the delivery. The decision rank is a budget for how
often the "who has to agree with whom" relation can change during a run.

The measure of interest is the **causal depth** of the delivery event: the
length of the longest causal chain ending at it, where an event with empty
causal past has depth `1`. We look at the good case, in which a quorum behaves
well and hears from nobody else. There the picture is:

| | Depth of a delivery made by an honest quorum on its own |
|---|---|
| Lower bound, any correct protocol (`B ≥ 1`) | `B + 3` |
| HBB4 | `B + 4` |

So HBB4 is at most one causal step from optimal. Either some protocol saves a
round, or some argument forces the extra one. Closing this gap is the task.
The current understanding is that on the particular topology used for the
lower bound a round can be saved (Section 9.1, a hand argument), which moves
the question to other topologies. (The lower bound carries the caveat of
Section 8.6.)

## 2. Background: reliable broadcast with heterogeneous trust

### 2.1 Reliable broadcast and Bracha's protocol

In reliable broadcast a designated proposer wants to get a value to everyone,
over an asynchronous network, while some participants are faulty. Participants
*deliver* values. Informally one wants three things: participants that follow
the protocol never deliver different values; if the proposer behaves, everyone
delivers its value; and if anyone delivers, everyone does, even when the
proposer misbehaved.

Bracha's protocol is the classic solution. It has four kinds of message:
*propose*, *echo*, *vote* and *deliver*. A participant echoes the first proposal
it sees. It votes for a value when it has seen a quorum of echoes for that
value, or enough votes for it from others. It delivers when it has seen a quorum
of votes. In Bracha's setting there are `n = 3f + 1` participants of which at
most `f` are faulty, and a quorum is any set of `2f + 1`.

The two rounds do different jobs. The echo round gives uniqueness: two quorums
of echoes for different values would share a participant that echoed twice. The
vote round gives the third property: once somebody has delivered, enough
participants have voted that everybody else is pulled along, even if the
proposer sent different values to different people and the echoes are split.

### 2.2 The fault model: the only fault is equivocation

The fault model here differs from Bracha's and it matters for everything that
follows. Messages are assumed to be signed and to carry the sender's entire
state, that is, everything the sender had seen when it sent the message,
together with a proof that this state is well-formed. A participant therefore
cannot forge another's message and cannot invent a past.

What a faulty participant *can* do is **equivocate**: act twice from two pasts
neither of which includes the other action, and show each to a different
audience. A double spend is the standard example. In the framework this is
called being *nonsequential*, and it is the only Byzantine behaviour there is.
Every single action of every participant, faulty or not, is well-formed with
respect to the past that it carries.

Apart from that, a participant may simply stop. This gives three kinds of
participant. A *live* participant never equivocates, keeps taking part, and
does what the protocol obliges it to do. A participant that is *sequential but
not live* never equivocates, but may fall silent at any point, and nobody is
guaranteed to hear what it did. A *nonsequential* participant has equivocated.

### 2.3 Heterogeneous trust: learners

In Bracha's protocol everyone agrees on what a quorum is. In a heterogeneous
setting they do not: think of two banks, or two blockchains, each with its own
servers and its own idea of which sets of servers can be trusted, that need to
agree that a payment happened.

This is modelled with **learners**. A learner is a quorum system: a nonempty,
upward-closed family of sets of participants, any two of which intersect. (The
paper calls this a *semifilter*.) A learner is not a participant. It is better
thought of as an observer, or a community, with its own trust assumptions.
Deliveries are made *for* a learner: the event `Deliver(l, v)`, performed by
some participant `p`, says that `p` has seen enough to conclude `v` by the
standards of `l`. Any participant can deliver for any learner.

Quorums of two different learners need not intersect, and when they do, the
intersection may consist entirely of equivocators. So one cannot ask that all
learners agree.

### 2.4 Correlation: which learners have to agree

The relation `l ⋈ l'`, read "`l` correlates with `l'`" or "`l` and `l'` might
need to agree", records which pairs of learners the protocol is answerable for.
Four things about it are needed later.

It is a *view*. It is evaluated at a participant and a time, so each
participant has its own opinion and that opinion changes as the participant
learns more.

It is constrained by what the participant can see. The key requirement, called
`⋈seq`, is: if `p` holds `l ⋈ l'`, then every quorum of `l` and every quorum of
`l'` share a participant that is sequential as far as `p` can see. So when `p`
sees that some intersection consists entirely of equivocators, it must give up
`l ⋈ l'`.

It is a partial equivalence relation (symmetric and transitive, not necessarily
reflexive). Because of transitivity, giving up one pair can force giving up
others, and there may be a choice about which.

It only shrinks. Correlation at an event also holds at every event in its
causal past. Each time a participant sees a new equivocation, some learners may
become disconnected, and they never reconnect.

In the formal development `⋈` is not computed by the protocol. It is part of
the environment, constrained by axioms, and the protocol reads it. In all the
constructions in this document it is a fixed function of which participants the
observer has seen equivocate.

### 2.5 The three correctness properties

These are the heterogeneous analogues of Bracha's three properties, in the form
used for HBB4. "At the end of time" means in the completed run.

**Agreement.** If every participant holds `a ⋈ b` at the end of time, and `v`
is delivered for `a` and `u` is delivered for `b`, then `v = u`.

**Happy Termination** (also called Liveness 1). If some quorum of `l` consists
of live participants, exactly one value `v` is ever proposed, and some live
participant sees the proposal, then every live participant delivers `v` for
`l`.

**Cascade Termination** (also called Liveness 2). If every participant holds
`a ⋈ b` at the end of time, some quorum of `b` consists of live participants,
and `v` is delivered for `a`, then every live participant delivers `v` for `b`.

Two details are easy to miss and both matter for lower bounds. The deliveries
mentioned in Agreement and in the premise of Cascade Termination may be made by
*any* participant, including one that fell silent immediately afterwards, or one
that has equivocated elsewhere. And the conclusion of each termination property
is about live participants only.

### 2.6 The HBB family

The paper ("Heterogeneous trust in reliable broadcast via modal logic and
history structures") presents three heterogeneous versions of Bracha's
protocol, HBB1 to HBB3. HBB3 is the one that uses `⋈`. It is safe only under an
extra assumption on quorums (`3twined`: any three quorums, of any three
learners, have a common member).

HBB4 is developed in this repository and is the protocol studied here. It drops
`3twined`. In its place, votes carry a *rank* `0, 1, 2, …`, and a learner
delivers from a quorum of votes at a *decision rank*. The decision rank has to
be at least the number of times the set of learners correlated with it can
change along a causal chain. Section 4 gives the rules.

## 3. The framework: how executions and protocols are represented

The framework comes from the paper and is formalised in `Core/` and `Logic/`.
It has no messages, no channels, no global clock and no transition system. An
execution is a single finite object, and a protocol is a set of axioms about
such objects. This section explains both, because the shape of the lower-bound
argument is dictated by them.

### 3.1 Histories: the time of an event is its causal past

Fix a set `P` of participants and a set of events. A **prehistory** is a finite
set of triples `(p, e, H')`, where `p` is a participant, `e` is an event or the
non-event `†`, and `H'` is again a prehistory. The definition is inductive, so
the empty set is a prehistory, a set of triples whose third components are
empty is a prehistory, and so on.

A triple `w = (p, e, H')` is an *event tuple*. Its components are its *place*
`p`, its *event* `e`, and its *time* `H'`. The time of an event is the set of
event tuples that the acting participant had seen when it acted. There are no
timestamps. Time is the causal past, what has been received, and what is known,
all at once.

A prehistory `H` is *transitive* when `(p, e, H') ∈ H` implies `H' ⊆ H`. A
**history** is a prehistory that is transitive and all of whose times are
histories. Transitivity is the full-information assumption of Section 2.2: if
you have seen an event, you have seen everything that event had seen.

Write `u ≪ w` when `u ∈ time(w)`. This relation is transitive and irreflexive.
It is the only notion of "before".

For example, a proposal made from nothing is `a = (p, Propose(v), ∅)`. An echo
by `q` that has seen it is `b = (q, Echo(v), {a})`. A vote by `r` that has seen
the echo is `c = (r, Vote(…), {a, b})`; its time must contain `a` as well as
`b`, by transitivity. Here `a ≪ b ≪ c`.

An execution, then, is one history `H`: the set of all event tuples that ever
occur. A "message from `q` to `r`" is nothing more than an event of `q` being a
member of the time of an event of `r`. Asynchrony is built in, because nothing
forces any event to be in the time of any other.

In Lean, `PreHistory P E` is an inductive type over lists and `History P E` is
the subtype of hereditarily transitive prehistories (`Core/Prehistory.lean`,
`Core/History.lean`). An event tuple is a `World P E`, with projections
`.place`, `.event`, `.time`. Statements are made through membership, never
through equality of prehistories.

### 3.2 Depth and sequentiality

The **height** of a prehistory is `1` plus the largest height of the times of
its members, and `1` if it is empty. The **depth** of an event tuple is the
height of its time (`worldDepth`, `LowerBound/Basic.lean`). So an event with
empty past has depth `1`, and in general an event is one deeper than the
deepest event it has seen. In the example above the depths are `1`, `2`, `3`.
Depth counts events along a causal chain. A "round" in which each member of a
quorum acts after seeing the whole previous round adds exactly `1`.

A participant `p` is **sequential** in a prehistory `H` when any two event
tuples of `p` in `H` are equal or related by `≪` (`isSequential`,
`Core/History.lean`). Two events of `p` neither of which has seen the other are
an equivocation.

Sequentiality is relative to `H`. A participant can be nonsequential in the
whole execution and still be sequential in the time of some event, namely when
that event has seen only one of its branches. We say an observer has seen `p`
*exposed* when `p` is nonsequential in the observer's time. Being exposed is
monotone: if `p` is nonsequential in `H` it is nonsequential in every larger
prehistory.

### 3.3 Models

A *signature* provides event symbols, predicate symbols and a set of values.
Events are symbols applied to values, such as `Echo(v)`, and so are atomic
predicates, such as `live` or `l ⋈ l'`. Learners are named by values, so the
same set serves for both; this is a convenience and nothing depends on it.

A **model** (`Core/Model.lean`) consists of a history `H`, called the end of
time; a *predicate interpretation* `ϱ`, which says for each participant `p` and
each time `H'` which atomic predicates hold for `p` at `H'`; and a *learner
interpretation* `ς`, which assigns a quorum system on `P` to each value.

A model is therefore one complete execution, together with the topology (who
the learners are) and the facts that are not events (who is live, who holds
which correlations when).

The *possible worlds* of a model are the triples `(p, e, H')` in which `H'` is
either the time of some event in `H` or `H` itself. This includes worlds at
which nothing happens: `(p, †, H')` is "participant `p`, looking at what is
known at time `H'`". The *final world* of `p` is `(p, †, H)`.

### 3.4 The logic

Formulas are built from events, atomic predicates, equality of values, the
usual connectives and quantification over values, the constant `seq`, and three
primitive modalities (`↓`, `⤒` and `♢[…]`); the others are abbreviations. The
table gives the notation used in the Lean sources and in this document, the
paper's macro for it, and what it means at a world `(p, e, H')` of a model with
end of time `H`. "Event of `p`" means an event tuple whose place is `p`.

| Formula | Paper | Holds at `(p, e, H')` when |
|---|---|---|
| `E(v…)` | event | `e` is this event and `(p, e, H') ∈ H` |
| `R(v…)` | atomic predicate | `ϱ(p, H')` contains it |
| `seq` | `seq` | `p` is sequential in `H'` |
| `↓φ` | `\itp` | `φ` holds at some event of `p` in `H'` |
| `⇓φ` | `\allitp` | `φ` holds at every event of `p` in `H'` |
| `⤒φ` | `\EOT` | `φ` holds at the final world `(p, †, H)` |
| `↕φ` | `\sometime` | `φ` holds at some event of `p` in `H` |
| `⇕φ` | `\everytime` | `φ` holds at every event of `p` in `H` |
| `♢[l₁…lₙ]φ` | `\ate` | for every choice of a quorum of each `lᵢ`, some `p'` in their intersection has `φ` at `(p', †, H')` |
| `□[l₁…lₙ]φ` | `\atd` | for some choice of a quorum of each `lᵢ`, every `p'` in their intersection has `φ` at `(p', †, H')` |
| `♢↓[…]φ` | `\atedot` | `♢[…]↓φ` |
| `□↓[…]φ` | `\atddot` | `□[…]↓φ` |

With an empty list of learners the intersection is all of `P`, so `♢[]φ` means
"someone" and `□[]φ` means "everyone". Four combinations do most of the work.
`♢↓[] E` says that an `E` has been observed: some participant has an `E` event
in my past. `□↓[l] E` says that I have seen an `l`-quorum of `E`s; this is what
"a certificate" means below. `♢[l l'] seq` says that every `l`-quorum and every
`l'`-quorum share a participant I have not seen equivocate. `□[] (seq ⇒ ↓E)`
says that everyone I have not seen equivocate has done `E`.

In the Lean sources the connectives carry a superscript, as in `♢ᶠ↓[[l]] φ`,
`φ ⇒ᶠ ψ`, `⤒ᶠ φ`, and satisfaction at a world is written `⟪w⟫ ⊨[M] φ`
(`Logic/Syntax.lean`, `Logic/Semantics.lean`). Several semantic shorthands are
used throughout: `ObservedAt M w φ` (some `e ≪ w` satisfies `φ`), `Occurs M φ`
(some event of the history satisfies `φ`), `OccursAt M p φ` (some event of `p`
does), `Correlated M sym w a b` (`a ⋈ b` holds at `w`), and `finalWorld M p`.

### 3.5 A protocol is a theory, and a run is a model

An *axiom* is a closed formula, and a *theory* is a set of axioms. A model
satisfies a theory when every axiom holds at **every possible world** of the
model. The slogan of the paper is:

> an algorithm is an axiomatic theory, and a run of the algorithm is a model of
> that theory.

There is no step relation. A protocol does not "produce" a history; the theory
says which completed histories are consistent with the protocol having been
followed. A correctness property is a statement true in every model of the
theory.

The axioms of a protocol come in recognisable kinds, and the distinction
between them turns out to be exactly what the lower bound needs.

A **backward rule** has the shape `E ⇒ (something about the past)`. It says
that if an event occurs then its justification is in its own time. For example
`Echo(v) ⇒ ♢↓[] Propose(v)`: whoever echoes `v` has seen a proposal of `v`.
Backward rules hold of *every* event, including those of equivocators. This is
the "every action is well-formed" half of the fault model.

A **non-equivocation rule** has the shape `E ⇒ ↓E' ⇒ …`. It restricts what a
participant may do given its own earlier events, for example
`Echo(v) ⇒ ↓Echo(v') ⇒ v = v'`. It is also about a single event and its own
past, so it too holds of every event. An equivocator gets round it by
branching: two echoes of different values, neither in the other's past, break
no rule. What they break is sequentiality.

A **forward rule** has the shape `↕(live ∧ φ) ⇒ ↕ψ`: if at some event the
participant is live and `φ` holds, then at some event `ψ` holds. These are
obligations, and they bind live participants only. For example
`↕(live ∧ □↓[l] Vote(l, v)) ⇒ ↕ Deliver(l, v)`: a live participant that sees an
`l`-quorum of votes for `v` delivers `v` for `l`.

The remaining axioms do not concern actions at all. They constrain the
predicates and the quorums, for example `l ⋈ l' ⇒ ♢[l l'] seq`. These are
assumptions about the **environment**.

### 3.6 Liveness

What it means to be live is itself given by a small theory, `ThyLive`
(`Examples/ThyLive.lean`), which every protocol theory includes. It has four
axioms.

`LiveAlways`, `live ⇔ ⤒live`, says that being live is a property of a
participant and not of a moment. `LiveSeq`, `live ⇒ seq`, says that live
participants never equivocate.

The two *Knowledge* axioms are the framework's replacement for "messages
between correct participants are eventually delivered".
`Knowledge♢↓` is `(⤒♢↓[](live ∧ E)) ⇒ live ⇒ ↕♢↓[] E`: if some live participant
does `E`, then every live participant has an event at which it has observed an
`E`. `Knowledge□↓` is `(⤒□↓[l](live ∧ E)) ⇒ live ⇒ ↕□↓[l] E`: if every member
of some `l`-quorum is live and does `E`, then every live participant has an
event at which it has seen an `l`-quorum of `E`s.

Notice what is not promised. No one is guaranteed to observe an event of a
participant that is not live. And a live participant is guaranteed to see *an*
`E`, not any particular one.

(On this branch the Lean `ThyLive` restricts the body `E` of a Knowledge axiom
to an event atom, or `♢↓[] E`, or `□↓[l] E`; see `KnowledgeBody` and the
repository README. It allows any list of learners in the outer modality.)

### 3.7 Points that tend to surprise

A model is a completed execution, so "eventually" means "at some event of this
finite history". Liveness properties are statements about a finished run, and
fairness is whatever the Knowledge axioms and forward rules say about it.

The adversary is implicit. Whatever is not excluded by an axiom may happen. In
effect the adversary chooses which participants equivocate, what each event has
seen, who is live, and, within the environment axioms, what each participant
believes about `⋈`.

Every event satisfies the backward and non-equivocation rules, even an event of
a participant that equivocates. A delivery event carries its entire
justification in its own time, whoever made it.

Predicates such as `⋈` belong to a participant at a time. Correctness
properties are conditional on what every participant holds at the end of time.

Learners are not participants, and delivering for a learner is an event that
any participant may perform.

## 4. HBB4

The reference version is the theory `ThyHBB4C` (`Examples/ThyHBB4C/Axioms.lean`;
presented in the style of the paper in `docs/hbb4c.tex`). Section 4.5 says how
the other versions in the repository relate to it.

### 4.1 Vocabulary and the idea

The events are `Propose(v)`, `Echo(v)`, `Vote_n(l, v)` for each rank `n`,
`DeliverSlow(l, v)` and `DeliverFast(l, v)`. The predicates are `live` and
`l ⋈ l'`. There is one parameter, the **budget** `B(l)` of each learner, a
natural number fixed in advance (`depthBound` in Lean). When all learners have
the same budget we write `B`.

Read operationally, with events as broadcast messages, the protocol is this.
A proposer broadcasts `Propose(v)`. A participant echoes exactly one proposed
value. On seeing an `l`-quorum of `Echo(v)` it casts `Vote_0(l, v)`. On seeing
a decision-rank vote `Vote_{B(l')}(l', v)` for a learner `l'` that it has always
held correlated with `l`, it also casts `Vote_0(l, v)`; this is a *transfer*,
and it is what makes deliveries cascade from one learner to another. On seeing
an `l`-quorum of `Vote_n(l, v)` with `n < B(l)` it casts `Vote_{n+1}(l, v)`. On
seeing an `l`-quorum of `Vote_{B(l)}(l, v)` it performs `DeliverSlow(l, v)`.
Separately, if it has an `Echo(v)` from every participant it has not seen
equivocate, it performs `DeliverFast(l, v)` for every `l`.

A participant may change its vote at a given rank, between correlated learners,
only when it has seen a higher-ranked vote for the new value.

### 4.2 The rules

The axioms are in three groups, which are three Lean structures. In the tables,
`l' ⋈ l` is judged at the world where the rule is applied.

**Backward rules** (`BackwardRules`): what an event presupposes about its own
past.

| Rule | Statement |
|---|---|
| `Echo?` | `Echo(v) ⇒ ♢↓[] Propose(v)` |
| `Vote0?` | `Vote_0(l, v) ⇒ □↓[l] Echo(v) ∨ ∃ l' ⋈ l, ∃ m, ♢↓[] Vote_m(l', v)` |
| `VoteN?` | `Vote_{n+1}(l, v) ⇒ □↓[l] Vote_n(l, v)` |
| `DeliverSlow?` | `DeliverSlow(l, v) ⇒ □↓[l] Vote_{B(l)}(l, v)` |
| `DeliverFast?` | `DeliverFast(l, v) ⇒ □[] (seq ⇒ ↓Echo(v))` |
| `EchoNE` | `Echo(v) ⇒ ↓Echo(v') ⇒ v = v'` |
| `VoteNE` | `Vote_n(l, v) ⇒ ↓Vote_n(l', v') ⇒ l ⋈ l' ⇒ v ≠ v' ⇒ ∃ l'' ⋈ l, ∃ m > n, ♢↓[] Vote_m(l'', v)` |

**Environment rules** (`EnvRules`): assumptions that constrain no action.

| Rule | Statement |
|---|---|
| `Depth` | `maxDepth(l) ≤ B(l)` (Section 4.3) |
| `⋈seq` | `l ⋈ l' ⇒ ♢[l l'] seq` |
| `⋈symm` | `l ⋈ l' ⇒ l' ⋈ l` |
| `⋈tran` | `l ⋈ l' ⇒ l' ⋈ l'' ⇒ l ⋈ l''` |
| `⋈⇓` | `l ⋈ l' ⇒ ⇓(l ⋈ l')` |

To these one adds a monotonicity assumption on `⋈`. The strong form is causal
monotonicity (`CausalMonotonicity`): correlation at a world holds at every
world in its causal past. The correctness proofs use only a weaker form about
vote events (`VoteMonotonicity`). The lower-bound work uses the strong form
throughout.

**Forward rules** (`ForwardRules`): what a live participant must do. The theory
also includes `ThyLive`.

| Rule | Statement |
|---|---|
| `Echo!` | `↕(live ∧ ♢↓[] Propose(v)) ⇒ ∃ v', ↕Echo(v')` |
| `Vote0E!` | `↕(live ∧ UoO(l, v) ∧ □↓[l] Echo(v)) ⇒ ↕Vote_0(l, v)` |
| `Vote0V!` | `↕(live ∧ UoO(l, v) ∧ ⇕(l ⋈ l') ∧ ♢↓[] Vote_{B(l')}(l', v)) ⇒ ↕Vote_0(l, v)` |
| `VoteN!` | for `n < B(l)`: `↕(live ∧ UoO(l, v) ∧ □↓[l] Vote_n(l, v)) ⇒ ↕Vote_{n+1}(l, v)` |
| `DeliverSlow!` | `↕(live ∧ □↓[l] Vote_{B(l)}(l, v)) ⇒ ↕DeliverSlow(l, v)` |
| `DeliverFast!` | `↕(live ∧ □[] (seq ⇒ ↓Echo(v))) ⇒ ↕DeliverFast(l, v)` |

`UoO(l, v)`, "uncontested or outranked" (`UncontestedOrOutranked`), is the side
condition under which a participant is obliged to vote for `v`. It holds at a
world when every vote observed there for a value other than `v`, for a learner
correlated with `l`, is outranked by an observed vote for `v`, for a learner
correlated with `l`. It is exactly the licence that `VoteNE` gives for changing
a vote, so an obligation can always be discharged without breaking a backward
rule.

Two asymmetries are deliberate. `Vote0?` *permits* a transfer from a vote at
any rank, while `Vote0V!` *obliges* one only from a decision-rank vote.
And the ranks `n`, `m` are natural numbers outside the logic's value sort, so
in Lean the rules are stated as semantic schemata over worlds, not as members of
a set of formulas.

### 4.3 Rows, `maxDepth`, and why there are ranks

The **row** of a learner `l` at a world is the set of learners correlated with
it there. A *depth chain* for `l` of length `n` is a causal chain of worlds
`w₀ ≪ w₁ ≪ ⋯ ≪ wₙ` at which the rows of `l` are pairwise different.
`maxDepth(l)` is the largest `n` for which the model has such a chain
(`Examples/ThyHBB4C/Depth.lean`). It counts how many times the row of `l`
changes along a causal chain, and it can be `0`. Under monotonicity each change
is a loss of learners from the row.

The rule `Depth` says the budget covers this: `maxDepth(l) ≤ B(l)`. This is the
only place where the budget meets the environment, and it is why `B` is called a
budget: a protocol with budget `B` promises correctness only in runs where no
row changes more than `B` times along a chain.

The ranks exist because of one lemma
(`conflict_yields_strict_depth_chain`, `Examples/ThyHBB4C/VM.lean`):

> If an observer has seen votes for two different values, both at rank at least
> `r`, for learners both correlated with `a` in the observer's view, then there
> is a causal chain ending at the observer along which the row of `a` changes
> `r + 1` times.

Roughly, at rank `0` this is the observation that two quorums of echoes, for
correlated learners, share a sequential participant, who echoed only once; so,
tracing the two votes back, one of them rests on a transfer from a learner that
was in the row when that vote was cast and has left it since. Each further rank
costs one more such loss. Consequently votes at rank `B(a)` or higher, for
learners correlated with `a`, cannot conflict, since that would need `B(a) + 1`
changes. A slow delivery contains a decision-rank vote, and Agreement for slow
deliveries follows.

The chain below a slow delivery is forced by the backward rules. An echo has a
proposal below it, so it has depth at least `2`. A rank-`0` vote has an echo or
another vote below it, so it has depth at least `3`. A rank-`n` vote has depth
at least `n + 3`. A slow delivery for `l` has depth at least `B(l) + 4`. Section
6 says which of these statements are formalised.

### 4.4 What is proved about HBB4

All of the following are in `Examples/ThyHBB4C/VM.lean` and hold in every model
of the theory with vote monotonicity (`ProtocolVM`).

Slow deliveries satisfy Agreement (`agreementSlow`), Happy Termination
(`livenessOne`) and Cascade Termination (`livenessTwoSlow`) outright.

Fast deliveries agree with each other and with slow ones for learners `l`
satisfying `l ⋈ l ⇒ □[l] seq` at the end of time, that is, learners that, if
correlated with themselves at the end, have a quorum that never equivocates
(`agreementFast`, `agreement`). A fast delivery cascades into slow ones
(`livenessTwoFast`), and if everybody is live and one value is proposed then
everybody delivers fast, under a stated knowledge assumption (`livenessFast`,
`Examples/ThyHBB4C/Liveness.lean`).

The theory has a finite model containing a live participant, a slow delivery
and a fast delivery (`Examples/ThyHBB4C/FiniteModel.lean`), so it is not
vacuous.

### 4.5 The versions in the repository

| Theory | What it is |
|---|---|
| `ThyHBB1`, `ThyHBB2`, `ThyHBB3` | The paper's three protocols. Not used here. |
| `ThyHBB4` | The *specification* variant. The decision rank is `maxDepth(l)` itself, a property of the completed run that no participant can know. There is one delivery event, and the fast path is a disjunct of its backward rule. The exact-depth results of Section 6 are about this theory. |
| `ThyHBB4B` | A budgeted copy of `ThyHBB4`, superseded by `ThyHBB4C`. Unused. |
| `ThyHBB4C` | The reference version described above: static budget, grouped rules, two delivery events. |
| `ThyAgreement` | No event rules at all; the three correctness properties are taken as axioms. Used only in Section 7. |

In `ThyHBB4C` the three groups of rules were made separate structures on
purpose. Section 8 defines an abstract notion of protocol with three
components, and the three groups are those components.

## 5. The depth question, precisely

### 5.1 The deliveries being measured

Fix a learner `L` and one of its quorums `Q`. Let `d` be an event that delivers
some value for `L`. Its **cone** is `d` together with its causal past (`cone`,
`LowerBound/Basic.lean`). Three conditions on `d` describe the good case.

`d` is **`Q`-only** (`UsesOnly Q d`) when every event in its cone is by a member
of `Q`. The quorum has heard from nobody else.

`d` has an **honest cone** (`HonestCone d`) when every participant is sequential
in the cone. Nothing is assumed about what happens outside the cone; members of
`Q` may equivocate elsewhere in the execution.

`d` comes **after a proposal** (`AfterProposal σ d`) when every event of the
delivering participant in the cone, including `d`, has a proposal strictly in
its past. The deliverer does not act before it has heard a proposal.

The quantity of interest is the least possible depth of such a `d`.

### 5.2 Why these conditions

Without them there are shortcuts that say nothing about the cost of safety.

The fast path delivers at depth `3` (proposal, echo, delivery). But it needs an
echo from *every* participant not seen to equivocate. If some participant is
outside `Q`, then in a `Q`-only cone that participant has no events, is
trivially sequential there, and has echoed nothing, so the fast path is closed
(`no_fast_path_of_usesOnly`, for `ThyHBB4`). The `Q`-only condition is how the
question isolates what a single quorum can do alone.

The honesty condition cannot be dropped either; Section 8.4 ends with the
reason.

### 5.3 What a budget means for an arbitrary protocol

For HBB4 the budget is a parameter of the rules. For an arbitrary protocol we
say it has budget `B` when it promises its correctness properties in every
environment in which `⋈seq` holds, `⋈` is coherent (symmetric, transitive,
persistent along a participant's own past, causally monotone), and
`maxDepth(l) ≤ B` for all `l`. In Lean these three conditions on a model are
`EnvOK`, `Coherent` and `DepthLE` (`LowerBound/Basic.lean`). The lower bound
needs the promise on one topology only.

### 5.4 The current answer

For every `B ≥ 1` there is a topology on which, for every correct protocol with
budget `B`, honest `Q`-only deliveries after a proposal have depth at least
`B + 3`. In HBB4 with budget `B` such deliveries have depth at least `B + 4`,
and `B + 4` is attained. Sections 6 to 8 give the precise statements, and
Section 8.6 a caveat about the first of them.

## 6. The upper bound: HBB4 needs `maxDepth + 4`, and attains it

These results are about the specification variant `ThyHBB4`, whose decision
rank is `maxDepth(l)`.

The chain of Section 4.3 is formalised in `LowerBound/Depth.lean`:
`echo_depth` (an echo has depth at least `2`), `vote_depth` (a rank-`n` vote has
depth at least `n + 3`), and

> `delivery_depth_of_usesOnly`: in every model of the HBB4 rules, if some
> participant lies outside `Q`, then a `Q`-only delivery for `l` has depth at
> least `maxDepth(l) + 4`.

The side condition closes the fast path, as explained in Section 5.2.

The bound is attained. `hbb4_depth_lower_bound` in `LowerBound/HBB4.lean`
exhibits, for every `D`, a causally monotone model of HBB4 in which
`maxDepth(L) = D` and `Q` delivers at depth exactly `D + 4`.

**The witness topology** (`LowerBound/Witness.lean`). Participants are the
natural numbers. Participant `0` is the only live one and `Q = {0}`. Learner `l`
has as quorums the sets containing both `0` and `l`, so participant `0` is in
every quorum. Learners `a, b ≤ D` are correlated when participants `a` and `b`
are both sequential in the view, and every learner is correlated with itself.
Participants `1, …, D` each make two incomparable proposals. Participant `0`
proposes, echoes, votes at ranks `0, …, D`, and delivers, seeing only its own
past; this is the delivery at depth `D + 4`. It then observes the `D`
equivocations one at a time. Each observation removes one learner from the row
of `L`, which is what makes `maxDepth(L) = D`.

For the budgeted `ThyHBB4C` the chain is the same with `B(l)` in place of
`maxDepth(l)`, so a slow delivery has depth at least `B(l) + 4`, and a run in
which the members of a quorum act in rounds attains it. *This is read off the
rules.* There is no Lean statement of the chain bound for `ThyHBB4C`, and no
Lean witness model for it on the topology used in Section 8.

## 7. Why a theory of single executions cannot give a lower bound

Given Section 3.5, the natural way to say "every correct protocol" is "every
theory whose models satisfy the three correctness properties", or more simply:
take the correctness properties themselves as the axioms and prove the bound
from them. `ThyAgreement` (`Examples/ThyAgreement/`) does this. It keeps
`ThyLive` and the environment rules, takes Agreement, Happy Termination and
Cascade Termination as axioms, and has no event rules. Every model of HBB4 with
causal or vote monotonicity is a model of it (`FromHBB4.lean`).

The bound fails for it. On the witness topology of Section 6 there is a model
of `ThyAgreement` with `maxDepth(L) = D` in which participant `0` delivers as
its very first event, at depth `1`, and then observes the `D` equivocations
(`LowerBoundAgreement/Counterexample.lean`,
`agreement_depth_lower_bound_fails`). Agreement holds because there is only one
delivery. Happy Termination holds vacuously because, whenever anything is
proposed, two different values are. Cascade Termination holds because the only
learner with a live quorum is `L`.

Nothing is wrong with that execution taken alone. What makes a depth-`1`
delivery unsafe is what would happen in *other* executions that look the same
to the deliverer. A model is one execution, and a list of axioms about single
executions cannot say "and the participant would have done the same in that
other run". So the lower bound has to be about a *set* of executions with
closure properties. The next section sets that up.

## 8. The general lower bound

### 8.1 What a protocol is

`LowerBound/Statement.lean` defines a `Protocol` over a fixed vocabulary. The
vocabulary names the symbols for `Propose`, `Deliver`, `live` and `⋈`; the
protocol may use any other events it likes. A protocol consists of three
things:

```lean
structure Protocol … where
  executions : Set (Model S P)      -- what participants may do
  env        : Model S P → Prop     -- environments where correctness is promised
  fair       : Model S P → Prop     -- runs in which live participants got their due
  …                                 -- five properties, below
```

These are the three groups of rules of Section 3.5, with the logic stripped
away. For HBB4 the executions are the models of the backward rules, `env` is
the environment rules, and `fair` is `ThyLive` with the forward rules. An
arbitrary protocol need not be given by rules at all. What it must have is five
properties, each of which abstracts something that holds for rule-based
protocols.

**Locality** (`local_closure`). Suppose that every event of a history occurs,
with the same participant and the same causal past, in some execution on the
same topology and with the same correlation function. Then the history is an
execution. This is what "the backward rules look only at an event and its past"
becomes. It is the indistinguishability principle: a participant cannot tell
which execution it is in, so branches of different executions can be grafted
into one. It is the property that `ThyAgreement` lacks.

**Free proposals** (`propose_free`). Adding a proposal event, of any value, by
any participant, with any past, to an execution gives an execution. Proposing
is an input from the environment and has no precondition.

**Live participants are sequential** (`fair_sequential`). This is `LiveSeq`.

**Live participants hear from live participants** (`fair_observes`). In a fair
execution, each live participant eventually observes every event made by a
participant that is live. This is `Knowledge♢↓`. Nothing is promised about
events of participants that are not live.

**Fair completion** (`fair_completion`). Take an execution satisfying `env` and
any set `Live` of participants that are sequential in it. Then it extends to an
execution that is fair, satisfies `env`, has the same topology and correlation
function, marks exactly `Live` as live, and in which every new event is by a
member of `Live` and is not a proposal. This says the protocol can always be
run to completion by whichever sequential participants the adversary keeps
alive, without help from anyone else and without new inputs.

Two technical points. The correlation relation is carried as a function `κ` of
a participant and its local prehistory (`Correlation`; `corrOf σ M` reads it
off a model), and locality requires `κ` to be the same in the executions being
grafted. The `live` predicate is deliberately left free, so that the auxiliary
executions in the proof can have different live sets.

A protocol is `Correct` when Agreement holds in every execution satisfying
`env`, and Happy Termination and Cascade Termination hold in every execution
satisfying `env` that is fair. The statements are those of Section 2.5
(`Protocol.Agreement`, `Protocol.LivenessOne`, `Protocol.LivenessTwo`).

Together the five properties give the adversary three moves: graft pieces of
executions together, inject a proposal, and choose who stays alive and let the
run finish. The lower bound uses nothing else.

### 8.2 The theorems

Both are in `LowerBound/Theorem.lean`, and both are stated on one particular
topology, the *fuse topology* of Section 8.3. It is determined by parameters
`π : Params S P`: a number `D`, a hub and `D` fuses, and `D + 2` learners, all
distinct. Let `D ≥ 2`. Assume that the protocol's `env` holds in every model
**on that topology** satisfying `EnvOK`, `Coherent` and `DepthLE (D − 1)` (the
protocol has budget `D − 1` there, in the sense of Section 5.3), and that `env`
implies `EnvOK`.

> `fuse_depth_lower_bound`: in every execution on the fuse topology that
> satisfies `env`, every delivery for `L` that is `Q`-only and has an honest
> cone has depth at least `D + 1`.

> `fuse_depth_lower_bound_proposal`: the same, and if the delivery also comes
> after a proposal its depth is at least `D + 2`.

With `B = D − 1` these are `B + 2` and `B + 3`, for `B ≥ 1`.

`depth_lower_bound` and `depth_lower_bound_proposal` repackage them in the form
"there is a topology such that …": given `D + 1` distinct participants and
`D + 2` distinct values, there are a topology, a causally monotone correlation
function, a learner `L` and a quorum `Q` of `L` such that, if the protocol's
`env` covers that topology with budget `D − 1`, the bound holds.

Three things about the form of these statements are deliberate, and a fourth
should be kept in mind.

The cardinality requirement is finite: `D + 1` participants and `D + 2` values,
and nothing more (`InjUpTo`). It must not be strengthened to "infinitely many";
Section 8.6 explains why.

The hypothesis on `env` is local to the fuse topology. Nothing is asked about
the protocol on other topologies or correlation functions. This makes the
hypothesis weaker and the theorem stronger, and it is what allows HBB4 to be an
instance (Section 8.5).

The protocol's notion of fairness is left abstract, apart from the two
consequences listed in Section 8.1.

The theorems bound whatever deliveries of the given kind exist. They have
content because protocols do deliver on the fuse topology: HBB4 does so at
depth `D + 3`. That fact is read off the rules and is not formalised
(Section 11.5).

### 8.3 The fuse topology

The topology and correlation function are built in `LowerBound/Topology.lean`
(`Params`, with fields for the participants, the learners and `D`).

There is one *hub* `c` and there are `D` *fuses* `q₁, …, q_D`. The learner `L`
has the single minimal quorum `Q = {q₁, …, q_D}`. For each fuse there is a
learner `Lᵢ` with minimal quorum `{qᵢ, c}`. Every other learner has minimal
quorum `{c}`, and there is at least one such learner; it is what forces the hub
to stay sequential. (A learner's quorums are the supersets of its minimal
quorum.)

Correlation is governed by the fuses, and is the same for every observer with
the same view. `L ⋈ Lᵢ` holds exactly when `qᵢ` is sequential in the view, and
`Lᵢ ⋈ Lⱼ` holds exactly when both `qᵢ` and `qⱼ` are. Every learner is correlated
with itself, and the remaining learners are correlated with nothing else.
Seeing `qᵢ` exposed therefore disconnects `Lᵢ` from everyone, and does nothing
else: the fuses are independent.

Four properties of this topology carry the proof.

First, quorums of correlated learners meet in a single participant:
`Q ∩ {qᵢ, c}` is `{qᵢ}`, and `{qᵢ, c} ∩ {qⱼ, c}` is `{c}`. Consequently `⋈seq`
holds exactly when, at every time, the hub is sequential and at least one fuse
is sequential (`envOK_of`, `envOKAt_of_envOK`).

Second, the correlation function is causally monotone and coherent in every
model that carries it (`causallyMonotone`, `coherent`).

Third, each change of a row exposes a new fuse, and `⋈seq` keeps one fuse
sequential, so the realised `maxDepth` is at most `D − 1`
(`depthLE_of_envOK`). This is why a budget of `D − 1` is enough for the theorem
to apply, and it is the source of the offset between `D` and `B` that runs
through this document: **`D` fuses correspond to budget `B = D − 1`**.

Fourth, the topology does not depend on how the fuses are numbered (`relabel`),
so the adversary may choose their order after seeing the execution.

### 8.4 The argument

Suppose an execution on the fuse topology contains a `Q`-only delivery `d` of a
value `v` for `L` with an honest cone, and let `X` be its cone. Choose a value
`v₁ ≠ v`. The adversary builds executions `E₁, E₂, …` in stages
(`LowerBound/Proof.lean`).

In stage 1 the hub proposes `v₁` and nothing else happens. This is an execution
by free proposals. Complete it fairly with `{q₁, c}` live. That is a live
quorum of `L₁` and `v₁` is the only proposal, so by Happy Termination the hub
delivers `v₁` for `L₁`.

In stage `j + 1` take `E_j` and add to it a part `Y_{j+1}` of the cone `X`. The
result is an execution by locality. It satisfies the environment assumptions
because the hub and `q_{j+1}` are sequential in it. Complete it fairly with
`{q_{j+1}, c}` live. Both `q_j` and `q_{j+1}` are sequential at the end, so
`L_j ⋈ L_{j+1}`, and by Cascade Termination the hub delivers `v₁` for
`L_{j+1}`.

At the end, add all of `X`. If the last fuse used, `q_m`, is still sequential,
then `L ⋈ L_m` at the end, `d` delivers `v` for `L`, and the hub has delivered
`v₁` for `L_m`. This contradicts Agreement.

The whole difficulty is in choosing which part of the cone to add at each
stage, so that the fuse about to go live is never exposed. A fuse that went
live at stage `t` has acted on what it had seen by then; any event of that fuse
in the cone that is added later is incomparable with those actions and exposes
it. So the schedule (`LowerBound/Schedule.lean`) is: `Y₁` is empty, and
`Y_{t+1}` is the largest downward-closed part of `X` that contains no event of
`q_t` outside `Y_t`.

Depth enters through one lemma (`Y_depth`): an event of the cone outside
`Y_{t+1}` lies above a chain `x₁ ≪ x₂ ≪ ⋯ ≪ x_t` in which `x_s` is an event of
`q_s`. So a cone of depth less than `t` is contained in `Y_{t+1}`
(`Y_covers`). With `D` fuses the adversary can run `D` stages, which refutes
any delivery of depth less than `D`.

Two refinements raise this to the stated bounds. First, the adversary numbers
the fuses so that the deliverer is `q₁`. The last event of any chain it has to
wait for is then by a different fuse, hence strictly below `d`, which gains one
level (`Y_covers_top`, `no_shallow_top`). Second, if the delivery comes after a
proposal, the deliverer's events have depth at least `2`, so the chain starts
one level higher (`Y_depth_two`, `no_shallow_proposal`).

The honesty hypothesis on the cone cannot be dropped. In a `Q`-only branch
where all but one member of `Q` equivocate, `⋈seq` disconnects every other
learner, and no proposal is unique; a protocol may deliver quickly there
without ever violating Agreement or either termination property.

### 8.5 HBB4 as an instance

`LowerBound/HBB4Protocol.lean` makes `ThyHBB4C`, on a given topology `T` and
correlation function `κ`, a `Protocol` (`hbb4Protocol`), with the vocabulary's
`Deliver` read as `DeliverSlow`. The executions are the models of
`BackwardRules`. `env` is `EnvRules` with causal monotonicity, together with
the requirement that the model is on `(T, κ)`. `fair` is `ThyLive` with
`ForwardRules`. Locality of the backward rules is `backwardRules_of_cover`;
free proposals and the two fairness properties are proved in the definition
`hbb4Protocol`; correctness is `hbb4Protocol_correct`.

One property is **assumed and not proved**: fair completion for HBB4 on
`(T, κ)` (`Completion σ T κ`). Under it, for the fuse topology with `B + 1`
fuses, `hbb4_protocol_depth_bound` and `hbb4_protocol_depth_bound_proposal` say
that with budget at least `B ≥ 1` a `Q`-only slow delivery with an honest cone
has depth at least `B + 2`, and at least `B + 3` after a proposal.

The restriction to one topology is not a convenience. `EnvRules` contains the
rule `Depth`, and a completion has to satisfy it. On the fuse topology
`maxDepth ≤ D − 1` in every model satisfying `⋈seq`, so a completion cannot
leave the budget. For an arbitrary correlation function the events added by a
completion could change rows further (*hand argument*), and then no completion
would satisfy `Depth`; fair completion for HBB4 on all topologies at once is
probably false.

### 8.6 An earlier defect, its repair, and what is still missing

The first version of these theorems assumed that there are infinitely many
participants and infinitely many values, and asked that `env` cover all
topologies. The first assumption made the theorems vacuous. Values double as
learners, so there were infinitely many learners, and histories are finite. On
the fuse topology every learner other than `L` and the `Lᵢ` has the quorum
`{c}`. Take the execution consisting of one proposal by the hub and complete it
fairly with the hub live. Happy Termination obliges the hub to deliver for each
of infinitely many learners, which a finite history cannot contain. So under
those hypotheses no correct protocol existed.

This is kernel-checked, in a form adapted to the present statements:

> `correct_impossible` (`LowerBound/Vacuity.lean`): if the learners `π.g 0`,
> `π.g 1`, … of a fuse topology are all distinct, there is no correct protocol
> satisfying the hypothesis of `fuse_depth_lower_bound`.

> `HBB4.completion_impossible` (same file): in that case the fair-completion
> property assumed for HBB4 is false.

The repair has three parts. `Params` now asks for finitely many distinct
participants and learners. The hypothesis on `env` is local to the fuse
topology. And the HBB4 instance is a protocol on a given topology, with fair
completion assumed there only. The staged argument of Section 8.4 did not
change; it never used more than `D + 1` participants, `D + 1` learners, one
further learner with quorum `{c}`, and two values. The file `Theorem.lean`
ends with an example of parameters over three participants and four values, as
a check that nothing requires infinite sets.

Two consequences should be kept in mind. First, the theorems are about finite
sets of participants and values. When the set of values is infinite they are
still true and still vacuous, and the same goes for infinitely many
participants if all of them may be live (*hand argument*). This is inherent in
asking for termination, for every learner and every live participant, in
finite histories. Second, the results of Sections 4, 6 and 7 were never
affected: they are about all models of a theory, or exhibit explicit models.

**What is still missing.** The repaired theorem has content exactly if some
correct protocol, in the sense of Section 8.1, exists on the fuse topology with
finitely many participants and values. No such protocol has been exhibited.
The candidate was HBB4, with `Completion` on the fuse topology still to be
proved.

**A second problem, not repaired.** `Completion`, as stated, is false for HBB4
(*hand argument*; `tools/fuse_check/dead.py` exhibits the execution and checks
the claim up to 20 events). `fair_completion` asks for a completion in which
*any* chosen sequential participants are live. But a sequential participant
need not have followed the protocol. On two fuses with budget `1`: a fuse sees
an echo quorum for `(L, v)` and nothing else, which obliges it to cast
`Vote_0(L, v)`; before doing so it sees a vote for `w` by the other fuse, which
has equivocated, and casts `Vote_0(L, w)`, as the backward rules allow. It can
now cast `Vote_0(L, v)` only on seeing a rank-`1` vote for `v` for a learner it
still holds correlated with `L`, and every such vote presupposes a rank-`0`
vote for `v` by this very fuse, which is blocked in the same way. So no fair
execution extends this one with that fuse live.

The fault is in the notion of protocol and not in HBB4. A participant that has
skipped an obligation and then acted otherwise has not followed the protocol,
and no protocol with obligations of this kind can be completed on its behalf.
The consequence is that `hbb4_protocol_depth_bound` is still vacuous, and that
the general theorem, as stated, probably does not apply to any protocol of this
family.

Two repairs suggest themselves. One is to ask `fair_completion` only of
participants that have behaved correctly so far, through a predicate supplied
by the protocol that depends only on the participant's own tuples and is
preserved by passing to an earlier part of its history, and to strengthen the
hypothesis `HonestCone` accordingly: the participants in the cone followed the
protocol in it, and not merely did not equivocate. That is arguably what "an
honest quorum" should have meant from the start. The other is to make
promptness a backward rule of the protocol (no event while an obligation is
pending, except one that discharges it), so that every sequential participant
in an execution has behaved correctly. Neither has been carried out.

## 9. The gap

On the topology with `D = B + 1` fuses, HBB4 with budget `B` is correct and its
chain has depth `B + 4`. The lower bound there is `B + 3`. There are two
questions.

> **Question A (a faster protocol).** Is there a correct protocol with budget
> `B` that, on the fuse topology with `B + 1` fuses, has a `Q`-only delivery for
> `L`, with an honest cone and after a proposal, at depth `B + 3`?

> **Question B (a stronger bound).** Is there a topology on which protocols do
> deliver in the good case, and on which every correct protocol with budget `B`
> needs depth `B + 4` for such deliveries?

"Protocol" and "correct" are meant in the sense of Section 8.1, though for
Question A a variant of the HBB4 rules is the natural candidate. A no to
Question A, with proof, is a yes to Question B on the fuse topology. A yes to
Question A shows only that the fuse topology cannot give a better bound; the
same question then has to be asked of other topologies. If Question B has the
answer yes, HBB4 is optimal in the worst case.

One point of interpretation. Section 8.1 leaves `fair` abstract, which makes
the lower bound stronger: it holds whatever the protocol assumes about
fairness. For Question A the opposite matters. The protocols of interest are
those that assume no more of fairness than `ThyLive` does (Section 3.6): live
participants hear from live participants, and are promised nothing about
anybody else. A protocol that assumed more could have an easier time with
Cascade Termination. Section 10.1 returns to this.

There is a reason the staged argument of Section 8.4 cannot do better on this
topology (*hand argument*). Worked out, it refutes a delivery `d` unless, for
every ordering of the fuses, the cone of `d` contains a causal chain that
visits the fuses in that order, starting above a proposal and ending strictly
below `d`. A history made of a proposal, `D` rounds in which every fuse acts
having seen the whole previous round, and then the delivery satisfies that
condition at depth exactly `D + 2`. HBB4 uses `D + 1` rounds there: an echo
round and `D` vote ranks, `0` to `B`.

So a proof of `B + 4` needs either a different topology or an argument that
uses more than "the fuse that is about to go live must not be exposed".

The theorem requires `B ≥ 1`. The case `B = 0`, where no row ever changes and
HBB4 is essentially Bracha's protocol at depth `4`, is not covered by it; what
is known there is in Section 10.1.

### 9.1 A candidate answer to Question A

*Everything in this subsection is a hand argument. None of it is mechanised.*

On the fuse topology with `D ≥ 2` fuses there appears to be a correct protocol
with `D − 1` vote ranks, one fewer than HBB4 needs there. Its good-case
delivery has depth `D + 2 = B + 3`, which is the lower bound.

**The protocol.** Take the backward rules of `ThyHBB4C` (Section 4.2) with slow
delivery only, and make three changes.

The decision rank of every learner is `D − 2`, and there are no votes above it.

Only the members of a learner's minimal quorum vote for it: the fuses for `L`,
and `qᵢ` and the hub for `Lᵢ`.

*The hub follows.* The hub casts `Vote_n(Lᵢ, v)` only if a `Vote_n(Lᵢ, v)` by
`qᵢ` is in its past, at every rank `n`.

The forward rules keep `Echo!` and `DeliverSlow!`. The voting obligations of a
live member `p` of the minimal quorum of `l` use one new notion. Say that `p`
has a *driver* for `(l, v)` at a tuple when it has observed a decision-rank
vote for `v`, cast by a participant it has not seen exposed, for a learner
that it holds correlated with `l` at all its tuples. Write `Lic_n(l, v)` for
the condition that `VoteNE` puts on casting `Vote_n(l, v)`, and `Fol_n` for the
hub's condition above (true for the fuses). Then `p` must cast `Vote_0(l, v)`
if at some tuple `Fol_0` holds and either it sees an `l`-quorum of echoes of
`v` and `UoO(l, v)`, or it has a driver for `(l, v)` and `Lic_0(l, v)`. And for
`n < D − 2` it must cast `Vote_{n+1}(l, v)` if at some tuple it sees an
`l`-quorum of `Vote_n(l, v)`, `Fol_{n+1}` and `Lic_{n+1}(l, v)` hold, and
either `UoO(l, v)` holds or it has a driver for `(l, v)`.

**Why HBB4 needs the extra rank and this does not.** With one rank too few,
HBB4's rules fail as follows. A fuse `q` equivocates. The hub, which has not
seen this, casts a decision-rank vote for `w` for a learner `Lᵢ` on its own
authority, by transfer. Meanwhile `L` delivers `v` with the help of `qᵢ`. At
the end `L ⋈ Lᵢ`, so `Lᵢ` has to deliver `v`, and the hub's vote for `w` is in
the way: it could change it only on seeing a higher-ranked vote, and there is
none. The hub got ahead of `qᵢ`, which is the participant that ties `Lᵢ` to
`L`. Making the hub follow `qᵢ` removes exactly this.

**The argument.** It rests on one lemma, which is HBB4's own.

*Conflict lemma.* If a view contains votes for two different values, at ranks
at least `r`, for learners that are correlated in that view, then at least
`r + 1` fuses are exposed in that view. This is
`conflict_yields_strict_depth_chain` (`Examples/ThyHBB4C/VM.lean`) read on the
fuse topology, where each change of a row exposes a new fuse. That theorem is
stated for the whole theory, but its proof uses only the backward rules, the
correlation rules and vote monotonicity, and the changes above only add
backward rules. Extracting it in that form has not been done.

*Agreement* needs no ranks at all on this topology. Two deliveries for `L`
both contain a decision-rank vote by whichever fuse is sequential. Deliveries
for `L` and `Lᵢ`, with `qᵢ` sequential, both contain one by `qᵢ`. Deliveries for
`Lᵢ` and `Lⱼ` both contain one by the hub. A sequential participant cannot cast
decision-rank votes for two values for learners correlated in its view, because
there is no higher rank to license the change.

*Happy Termination* is as for HBB4: with one value proposed nothing is ever
contested.

*Cascade Termination.* Suppose `a` and `b` are correlated at the end, a quorum
of `b` is live, and `x` has been delivered for `a`. The case that matters is
`b = Lᵢ` with `qᵢ` and the hub live, so `qᵢ` is sequential, and `a` is `L` or
some `L_m` with `q_m` sequential.

First, both `qᵢ` and the hub come to have a driver for `(Lᵢ, x)`: if `a = L`
it is `qᵢ`'s own decision-rank vote for `L`, and if `a = L_m` it is the hub's
decision-rank vote for `L_m`.

Second, `qᵢ` has no decision-rank vote for another value `y`. If `a = L` it
would have cast decision-rank votes for both. If `a = L_m`, its view would
contain conflicting decision-rank votes for learners correlated there, so by
the conflict lemma `D − 1` fuses would be exposed in it; but `qᵢ` and `q_m`
are not.

Third, the hub has no decision-rank vote for another value `y` for a learner
`Lⱼ` whose fuse it has not seen exposed. For `j = i` the hub follows `qᵢ`,
which has no such vote. For `j ≠ i` the hub's view would again contain
conflicting decision-rank votes for correlated learners, hence `D − 1` exposed
fuses, while `qᵢ` and `qⱼ` are both unexposed in it.

Then `qᵢ` and the hub climb the ranks for `(Lᵢ, x)`, `qᵢ` first at each rank.
Below the decision rank any conflicting vote of their own is outranked by the
driver, and at the decision rank the second and third points say there is no
conflicting vote. Each step is one of the obligations above.

The remaining case, `b = L`, has all fuses live, so no fuse is ever exposed,
and by the conflict lemma with `r = 0` only one value is ever voted for.

**The good case.** A fuse proposes; every fuse echoes; the fuses vote at ranks
`0` to `D − 2`, each rank having seen the previous one; a fuse other than the
proposer delivers. That is a `Q`-only delivery with an honest cone, after a
proposal, at depth `D + 2`.

**What is and is not established.**

It is a hand proof, and the conflict lemma has to be extracted from the Lean
proof in a form that does not carry the budget.

Fairness is taken to mean that every live participant eventually sees every
event of every live participant. This implies the Knowledge axioms of
`ThyLive` and promises nothing about participants that are not live, but it is
stronger than those axioms, which only promise that *some* event with the same
label is seen. The correctness proofs of `ThyHBB4C` use only `ThyLive`. Whether
this argument can be made to do so has not been examined.

Only the three correctness properties are argued. That obligations never clash,
which is needed for fair executions to exist, has been checked by bounded model
checking only (Section 10.3).

The protocol is specific to the fuse topology: it names the hub and the fuses,
and its decision rank is the largest number of row changes minus one.

Bounded model checking found no violation for two fuses up to 24 events and
for three fuses up to 22 events, and it does find violations for each of the
variants that the argument says must fail (Section 10.3).

### 9.2 What this would mean

If the argument of Section 9.1 holds, the lower bound `B + 3` is attained on
the fuse topology and HBB4 is one step from optimal there. Then no argument on
the fuse topology can give `B + 4`, and Question B has to be asked of another
topology.

It would not follow that `B + 3` can be achieved in general. The protocol of
Section 9.1 exploits a feature of the fuse topology: when the maximal number of
fuses has been exposed, a single sequential participant, the last fuse, is in
every quorum of every learner still correlated with `L`, and its own votes
settle everything. Where that is not so, the extra rank may be needed. Section
10.1 gives a topology with `B = 0` on which depth `4 = B + 4` is forced, under
an additional assumption. A topology with `B ≥ 1` that degrades into something
like that one is the natural place to look for a matching lower bound.

## 10. Strategies that have not worked yet

### 10.1 A stronger closure property, and the three-acceptor topology

The fuse argument only ever charges for exposures that change a row. HBB4 also
spends rounds guarding against equivocation that changes no row, and at `B = 0`
that is all it does. To capture this we tried giving the adversary control over
what live participants observe.

*The extra assumption.* `Protocol.HidingCompletion`
(`LowerBound/OneRound.lean`) strengthens fair completion: the adversary also
names a downward-closed set of *visible* events, containing every event of the
participants that are to be live, and the new events observe nothing else from
the given execution. This models messages from non-live participants being
delayed forever. It is compatible with the fairness properties of Section 8.1,
which only concern events of live participants. It is an assumption about the
protocol that the main theorems do not need, and it has not been established
for HBB4.

*The topology* (`Tri`). Three acceptors `x`, `y`, `z`; every learner's quorums
are the sets containing two of them; all learners are always correlated, so no
row ever changes and `maxDepth = 0`. Two quorums meet in exactly one acceptor,
so `⋈seq` forces all three acceptors to be sequential. Any one of them may
still fall silent.

*What is proved under the assumption.* `one_round_impossible`: a correct
protocol cannot have both a delivery of `v₀` backed by `x` and `z` in which `x`
acted without having heard from `z`, and a delivery of `v₁ ≠ v₀` backed by `y`
and `z` in which `y` acted without having heard from `z`. In depth form
(`one_round_depth`): take a delivery of `v₀` whose cone avoids `y` and one of
`v₁ ≠ v₀` whose cone avoids `x`, neither made by its side acceptor, and with `z`
never acting first; then one of the two has depth at least `4`. That equals
HBB4's `B + 4` at `B = 0`.

The argument completes the first delivery's history with `x` and `y` live while
hiding `z` and the delivery itself. Cascade Termination forces `x` to deliver
`v₀` without having seen anything of `z`. Dropping the hidden events and adding
the second delivery's history gives an execution in which all three acceptors
are sequential and both values are delivered.

*Why this is not in the main results.* It needs the extra assumption. Its
hypothesis has a different shape: it needs fast deliveries for two different
values, where the fuse theorem refutes a single delivery. And it does not help
for `B ≥ 1`: since a protocol with budget `B` must also be correct on this
topology, the two results only combine as `max(B + 3, 4)`.

*The assumption cannot simply be dropped* (hand argument, not checked in Lean).
Consider the one-round protocol on this topology: echo one proposal; deliver
`v` for `l` on seeing an `l`-quorum of echoes of `v`, or on seeing any delivery
of `v`. Let its notion of fairness say, beyond what Section 8.1 requires, that
every live participant eventually sees every event of every participant, live
or not. With finitely many learners this appears to satisfy all five
properties of Section 8.1 and to be correct: Agreement because two quorums of
echoes share a sequential acceptor, Happy Termination as usual, and Cascade
Termination because every live participant eventually sees the delivery and
copies it. It delivers at depth `3`. What it does not have is the extra
assumption, since its fairness forbids hiding anything. So the notion of
protocol in Section 8.1 admits protocols that assume more of the network than
`ThyLive` does, and for those the bound at `B = 0` is false. In the generality
of Section 8.1 a proof of `B + 4` is thus impossible at `B = 0`, and it would be
surprising if it were possible for larger `B`. A proof will need something that
pins fairness down to "live participants are promised nothing about anybody
else", and the extra assumption is one way of saying that. It is better
thought of as part of the model than as a technical convenience.

### 10.2 Combining the two arguments

The hope was a topology with both fuses and a two-out-of-three core on which
the costs add, giving `B + 4`. It did not work, and the obstruction was the
same each time.

The two arguments treat a participant shared between two quorums in opposite
ways. The three-acceptor argument *drops* the shared acceptor's events from one
side, which is possible only for events the re-delivering quorum has not seen.
After a second round every quorum member has seen every other member's
first-round event, so nothing can be dropped. The fuse argument *exposes* the
shared participant instead, and pays one row change per round for it.

Four designs were tried on paper.

*Fuses plus an anchor.* Add a participant `z` to `Q`, and give `L` a second,
small quorum `{z, c}`. `⋈seq` then forces `z` to stay sequential. The staged
argument can start from a delivery through the small quorum instead of from a
lone proposal, and it does reach `D + 3`, but only if in that delivery the hub
acted without having heard from `z`. For protocols that use the same number of
rounds on every quorum this excludes only one-round protocols, which Section
10.1 already does.

*Two large quorums for `L`.* If both deliveries are backed by quorums that
contain the fuses, every fuse acts in both cones and merging them exposes all
of them.

*A chain of quorums* `{q₁, q₂}, {q₂, q₃}, …`. The idea was that a re-delivery
moving along the chain would see less at each step. No argument came out of
it.

*Paired fuses.* Replace each fuse by a pair and disconnect `Lᵢ` only when both
are exposed, so that exposing one of a pair costs no row change. In a run where
everyone sees the whole previous round the two members of a pair are
interchangeable, and nothing is gained.

In each case `⋈seq` forces the two quorums involved to share a participant that
stays sequential, and after two rounds that participant's events carry the
whole previous round with them.

On the fuse topology by itself the extra assumption gives nothing: a blind
re-delivery there saves one level of depth and uses up one fuse.

### 10.3 Looking for a faster protocol on the fuse topology

This search is what led to the candidate of Section 9.1. The variants that
failed are recorded here because they show which features of the candidate are
needed. On the `D`-fuse topology HBB4 needs budget `D − 1`, that is `D` vote
ranks, and delivers at `D + 3`; the target was `D − 1` ranks.

*Tools.* Two checkers were written. The first generated random executions of
HBB4-style rules on the fuse topology and tested the three properties; it is
not in the repository and has been superseded. The second,
`tools/fuse_check/enc.py`, is a bounded model checker. It encodes as a SAT
problem the existence of an execution with at most `N` events that satisfies
the backward rules, the environment assumption and fairness, and violates one
of the three properties. A satisfiable instance is a concrete counterexample
that can be read and checked by hand. An unsatisfiable one says only that there
is no counterexample with at most `N` events in the model, which has two
values, one external proposer, and fairness in the sense of Section 9.1. That
is evidence, not proof, and the model has not been cross-checked against the
Lean development. The README in that directory lists the commands behind every
figure quoted here.

*HBB4's rules with one rank too few.* This breaks Cascade Termination, with 10
events on two fuses and 20 on three. On two fuses: fuse `q₂` echoes both `v`
and `w`; `L` gets decision-rank votes for `v` from `q₁` and `q₂`; the hub
votes `w` for `L₂` on the strength of its own echo and `q₂`'s; then, not yet
seeing that `q₂` is exposed, it votes `w` for `L₁` by transfer, which it is
allowed but not obliged to do. Now `L ⋈ L₁` and `{q₁, c}` is live, so `L₁` must
deliver `v`, and the hub cannot change its vote. With the full budget the checker finds nothing, on two fuses up to 16
events.

*Vote withdrawal.* The rule was: a participant may ignore its own vote cast by
transfer once the learner it was transferred from is no longer correlated. This
breaks Agreement. With two fuses: `q₁` votes `w` for `L` by transfer from `L₂`;
`q₂` is then seen to have echoed both values, so `q₁` withdraws and votes `v`
for `L`; `q₂`, which is Byzantine, votes both `v` and `w` for `L`. Now `L` has
a full certificate for each value while `q₁` is sequential. The withdrawn vote
is still an event, and it still counts in a certificate. (Found with the first
checker.)

*The hub follows, at rank `0` only.* On two fuses there is only one rank and
nothing is found. On three fuses, with two ranks, it fails with 26 events. A
sequential fuse `q₃` changes its rank-`0` vote for `L₃` to `v`, legitimately;
the hub follows at rank `0`, and then by itself casts the decision-rank vote
for `(L₃, v)`, while `q₃` goes on to cast its decision-rank vote for `(L, w)`.
The hub has again got ahead of the fuse.
Hence "at every rank" in Section 9.1.

*Letting anyone vote.* Without the restriction to members, a vote for `L` cast
by the hub stands as an unresolved conflicting vote and blocks the fuses'
obligations. Violated with 16 events on two fuses.

*The side condition of the obligations.* HBB4's `UoO` alone is not enough with
one rank fewer: an exposed fuse can cast conflicting votes at the decision
rank, nothing can outrank them, and live participants are never obliged to act.
Two weaker conditions were tried, ignoring the votes of participants seen
exposed, and considering only one's own votes. Both let a sequential
participant be obliged to cast two incompatible votes on three fuses (found
with 20 and with 16 events), which means that no fair execution continues from
there. The driver formulation of Section 9.1 avoids both problems in the checks
made: no violation on two fuses up to 24 events or on three up to 22, and no
clashing obligations on three fuses up to 18.

*One rank fewer still.* The candidate with `D − 2` ranks fails on three fuses
with 16 events, as the lower bound says it must.

*A structural fact that may help a proof* (hand argument). On the fuse topology
with HBB4's echo rules, at most two values can ever receive votes: one echoed by
all the fuses, and one echoed by the hub and by fuses that echoed both.
Any view that contains votes for both values contains both echoes of such a
fuse, and so sees it exposed.

### 10.4 Topologies that may turn out to be useful

*The three-acceptor topology* of Section 10.1 is the only one so far on which a
cost is forced without any row change. Any argument for `B + 4` in general
probably has to contain it as the case `B = 0`.

*Fuses around a two-out-of-three core.* What a combined argument needs is a
topology on which a quorum can re-deliver after `B + 1` rounds while the events
of some shared, still-sequential participant are dropped. None of the designs
in Section 10.2 has that property, but they do not exhaust the possibilities. In
particular the chain of quorums, which has no single hub, was only sketched and
deserves a proper attempt.

*Threshold quorums with large intersections.* On the fuse and three-acceptor
topologies, quorums of correlated learners meet in a single participant, so
every equivocation in an intersection is fatal to the correlation. With larger
intersections a member can equivocate while another stays honest, and the
number of rounds needed may then depend on how large the intersections are.
The literature on *good-case latency* of Byzantine broadcast has results of
this kind for the homogeneous case: Abraham, Nayak, Ren and Xiang,
"Good-case Latency of Byzantine Broadcast: A Complete Categorization"
(arXiv:2102.07240), for signed messages, and Abraham, Ren and Xiang, "Good-case
and Bad-case Latency of Unauthenticated Byzantine Broadcast: A Complete
Categorization" (arXiv:2109.12454), whose abstract states that `n ≥ 4f`
separates two rounds from three.
We have only read the abstracts. The correspondence with the present setting
has not been worked out and is not obvious: messages here are signed and carry
full information, but Cascade Termination here is triggered by a delivery of
any participant, including one that then falls silent.

*The fuse topology itself* appears to admit a `D + 2` protocol (Section 9.1),
so it is unlikely to be of further use for lower bounds. What makes it easy is
described in Section 9.2, and a useful topology has to lack that feature.

## 11. Lines of attack

These can be pursued independently unless a dependency is stated. The first
two are groundwork; the third is the open research question.

### 11.1 Restate the notion of protocol

This is the second problem of Section 8.6, and everything in Section 8 depends
on it. `fair_completion` has to be asked only of participants that have
followed the protocol so far, and `HonestCone` strengthened to match, or else
promptness has to become a rule of the protocol. With the first repair, the
staged argument needs two more facts at each stage, both of which look
available: the hub, having been live in a fair execution, has no outstanding
obligation, and adding events of other participants does not change its
tuples; and the fuse that goes live next has, so far, only the events of an
earlier part of the cone, in which it behaved correctly.

After that, fair completion has to be proved for some protocol on the fuse
topology with finitely many participants and values, to show that the theorem
is about a nonempty class. The natural construction lets the live participants
act in turn, each new event seeing everything so far, until no obligation is
outstanding. Termination needs finitely many learners, values and ranks; each
obligation has to be dischargeable when it arises; and the extension must
still satisfy the environment rules, which on the fuse topology is
`depthLE_of_envOK`.

### 11.2 Verify the candidate of Section 9.1

In increasing order of effort: extract the conflict lemma from
`Examples/ThyHBB4C/VM.lean` in a form that assumes only the backward rules, the
correlation rules and vote monotonicity; state the candidate as a theory on the
fuse topology and prove Agreement, which is short; prove Happy and Cascade
Termination following Section 9.1; decide whether the argument can be run from
`ThyLive` alone, where a live participant is promised only *some* event with a
given label, or needs the stronger fairness assumed there; prove that
obligations never clash. `tools/fuse_check` can be used to test intermediate
claims on small instances before proving them, as was done for the conflict
lemma (`star.py`).

### 11.3 Question B: is `B + 4` forced anywhere?

If Section 9.1 holds, the fuse topology is settled and a lower bound of
`B + 4` needs a topology on which the trick of Section 9.2 is not available:
when the budget is exhausted, the learners still correlated must not all be
anchored by one sequential participant. The three-acceptor topology of Section
10.1 is the model case with `B = 0`. The target is a topology with `B` fuses,
or something playing their role, whose fully degraded state is like the
three-acceptor topology, together with an argument in which the cost of row
changes and the cost of unseen equivocation add up. Section 10.2 records the
obstruction met when this was tried before the candidate was known, and
Section 10.4 the topologies not yet examined properly.

Section 10.1 also shows that such a bound cannot be proved from the five
properties of Section 8.1 alone, so the notion of protocol has to be extended
with the restriction on fairness described there, which fits naturally with
the restatement of 11.1.

The opposite outcome is also possible: a protocol that reaches `B + 3` on every
topology with `B ≥ 1`. Nothing is known in that direction beyond the fuse
topology.

### 11.4 The case `B = 0`

Here HBB4 is Bracha's protocol in this framework, at depth `4`, and the only
lower bound is the conditional two-delivery result of Section 10.1. Open
points: a form of that result that refutes a single shallow delivery; whether
HBB4 has the extra closure property; and how the result relates to the known
round bounds for reliable broadcast cited in Section 10.4. This case is the
cleanest place to understand what forces the vote round when no row ever
changes, and so what the "`+ 4`" in `B + 4` is paying for.

### 11.5 A formal upper bound for the budgeted HBB4

Two statements about `ThyHBB4C` are read off the rules and should be proved:
that a slow delivery for `l` has depth at least `B(l) + 4` (the analogue of
`LowerBound/Depth.lean`, which is about `ThyHBB4`), and that on the fuse
topology with `B + 1` fuses there is a model with a `Q`-only slow delivery for
`L`, with an honest cone and after a proposal, at depth exactly `B + 4`. The
second also certifies that the deliveries bounded in Section 8.2 exist.
`LowerBound/Witness.lean` is a model for how such a witness is built, and
`Examples/ThyHBB4C/FiniteModel.lean` for a model of `ThyHBB4C`.

## 12. Working in the repository

The repository is `hbb-lean`. It is plain Lean 4 with no dependencies, in
particular no Mathlib; the toolchain is pinned in `lean-toolchain`
(`leanprover/lean4:v4.24.0-rc1`). `lake build` builds and checks everything
reachable from the root module, and `lake env lean <file>` checks a single
file. At the time of writing the material described here is in the working
tree of the branch `impossibility`, and part of it (`Examples/ThyHBB4C/`,
`LowerBound/OneRound.lean`, `LowerBound/Vacuity.lean`, this document) is not
yet committed.

Because there is no Mathlib, some familiar things are missing. There is no
`by_contra`, `push_neg`, `split_ifs` or `linarith`; use
`Classical.byContradiction`, `by_cases` and `omega`. `Set α` is the
repository's own `α → Prop` (`Core/Set.lean`). `ModalDistribution/AxiomAudit.lean`
prints the axioms of the headline theorems under `#guard_msgs`, so the build
fails if one of them comes to depend on anything beyond `propext`,
`Classical.choice` and `Quot.sound`.

Other documents: `README.md` gives an overview of the whole repository;
`LowerBound/PLAN.md` holds working notes on the lower bound, with more detail
on some points and some superseded material; `PAPER_MAPPING.md` relates Lean
names to the paper; `docs/hbb4c.tex` presents `ThyHBB4C` in the paper's style.
`LowerBound/Theorem.lean` has a module comment on the form of the statements.

### 12.1 Names for the same thing

| This document | Lean | Paper |
|---|---|---|
| Happy Termination | `livenessOne`, `Protocol.LivenessOne` | `\LivenessOne` |
| Cascade Termination | `livenessTwo…`, `Protocol.LivenessTwo` | `\LivenessTwo` |
| `l ⋈ l'` | `σ.correlation l l'`, `Correlated M sym w l l'` | `\mnta` |
| `⋈seq` | `correlationSeq`, `EnvOK` | `\mnta\tf{seq}` |
| budget `B(l)` | `σ.depthBound l` | `\Budget(l)` in `hbb4c.tex` |
| row changes along a chain | `maxDepth`, `DepthChain` | `\MaxDepth` in `hbb4c.tex` |
| depth of an event | `worldDepth` | (not in the paper) |
| `u ≪ w` | `u ≪ w` (`World.accessible`) | `\accessible` |
| end of time, final world | `M.history.val`, `finalWorld M p` | end of time |
| learner, quorum system | `M.learner l : Semifilter P` | learner, semifilter |
| the fuse topology | `Params`, `Params.T`, `Params.κ`, `Params.Q` | (not in the paper) |

### 12.2 Where things are

| File | Contents |
|---|---|
| `Core/Prehistory.lean`, `Core/History.lean`, `Core/Model.lean` | Prehistories, histories, sequentiality, models |
| `Logic/Syntax.lean`, `Logic/Semantics.lean` | Formulas and satisfaction |
| `Examples/ThyLive.lean` | The theory of liveness |
| `Examples/ThyHBB4C/Axioms.lean` | HBB4 with a budget: the three groups of rules |
| `Examples/ThyHBB4C/VM.lean`, `Liveness.lean`, `LivenessTwo.lean`, `Safety.lean` | Its correctness theorems |
| `Examples/ThyHBB4/` | The specification variant |
| `Examples/ThyAgreement/`, `LowerBoundAgreement/` | Section 7: the correctness properties as axioms; the bound fails |
| `LowerBound/Basic.lean` | Depth, `Q`-only deliveries, cones, the environment assumptions, `InjUpTo` |
| `LowerBound/Depth.lean` | Depth of HBB4 events; `delivery_depth_of_usesOnly` |
| `LowerBound/Witness.lean`, `LowerBound/HBB4.lean` | The witness topology and model; `hbb4_depth_lower_bound` |
| `LowerBound/Statement.lean` | The notion of protocol and of correctness |
| `LowerBound/Topology.lean` | The fuse topology and its properties |
| `LowerBound/Histories.lean` | Building histories: unions, cones, restrictions |
| `LowerBound/Schedule.lean` | The stage schedule and the depth lemmas |
| `LowerBound/Proof.lean` | The staged construction |
| `LowerBound/Theorem.lean` | `fuse_depth_lower_bound`, `fuse_depth_lower_bound_proposal`, and their existential forms `depth_lower_bound`, `depth_lower_bound_proposal` |
| `LowerBound/Vacuity.lean` | Section 8.6: with infinitely many learners no correct protocol exists. Not imported by the root module |
| `LowerBound/HBB4Protocol.lean` | `ThyHBB4C` as a protocol; the bounds `B + 2` and `B + 3` |
| `LowerBound/OneRound.lean` | Section 10.1: the extra closure property and the three-acceptor result |
| `docs/hbb4c.tex` | `ThyHBB4C` in the style of the paper |
| `tools/fuse_check/` | Sections 9.1 and 10.3: the bounded model checker (Python, needs `python-sat`) and its README |

All paths are relative to `ModalDistribution/` except `docs/` and `tools/`.
