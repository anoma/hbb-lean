import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledProtocol

/-! # Simplified frozen-row recovery, with learners, participants and values as separate types

`L` is the type of learners, `P` the type of participants and `X` the type of
values that can be proposed and delivered. The framework has a single sort of
values, which it also uses for learners; it is instantiated here as `L ⊕ X`
(`Val L X`). Every protocol message has a learner in a learner position and a
value in a value position.

The rules are those of `HeterogeneousPooledProtocol.lean`, simplified:

* there is no trigger message: a participant seals when it sees the conflict;
* recovery messages are tagged by a learner, not by a set of learners:
  `seal l`, `echoR l v`, `readyR l v`;
* after sealing `l` a participant casts no vote for a learner in the row of `l`;
* a participant's recovery echoes for learners in one row carry one value;
* a recovery ready needs a quorum of recovery echoes, and a recovery delivery
  needs a quorum of recovery readies; there are no relay clauses.

This file defines the permissions and proves `agreement`.

The permissions take the predicate "the participant has itself done `E`" as a
parameter (`PermittedBy`, `EnabledBy`). In the backward rules it is read in the
view of the event (`Permitted`). In the obligations it is read over the whole
history: `Fair` asks them at a null last event, and `Saturated` at any last
tuple. `SimpleRecoveryModal.lean` states the obligations with `↕` and `⇕`.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

open FrozenRecovery (Row Band SignedQuorum)
open FrozenRecovery.Concrete (Matches signs echoRoot safeSymbols safeModel)
open HeterogeneousRecovery.Concrete (Support GlobalCert safe_event support_iff support_actual raw_cert
  safe_causal)
export ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled (View view Seen Own Cert seen_iff own_iff
  cert_iff_has ctx)

/-- The framework's single sort of values: a learner or a value. -/
abbrev Val (L X : Type) := L ⊕ X

/-- The signature of the protocol over learners `L` and values `X`. -/
abbrev Sig (L X : Type) : Signature := signature (Val L X)

variable {P L X : Type} [Nonempty P]

/-- The actions of a participant. Learners and values are separate types. -/
inductive Action (L X : Type) (r : Nat) where
  | echo (v : X)
  | vote (l : L) (v : X) (n : Fin (r+2))
  | seal (l : L)
  | echoR (l : L) (v : X)
  | readyR (l : L) (v : X)
  | fast (l : L) (v : X)
  | deliver (l : L) (v : X)

/-- The event of an action. The three recovery messages use vote symbols of
ranks above every rank in use, with one or three arguments, so that no rule of
`ThyHBB4C` reads them as votes. -/
def Action.atom {r : Nat} : Action L X r → (Sig L X).EventType
  | .echo v => ⟨.echo,[.inr v]⟩
  | .vote l v n => ⟨.vote n.val,[.inl l,.inr v]⟩
  | .seal l => ⟨.vote (r+2),[.inl l]⟩
  | .echoR l v => ⟨.vote (r+3),[.inl l,.inr v,.inr v]⟩
  | .readyR l v => ⟨.vote (r+4),[.inl l,.inr v,.inr v]⟩
  | .fast l v => ⟨.deliverFast,[.inl l,.inr v]⟩
  | .deliver l v => ⟨.deliverSlow,[.inl l,.inr v]⟩

theorem Action.atom_nonproposal {r : Nat} (act : Action L X r) :
    act.atom.sym ≠ .propose := by cases act <;> simp [Action.atom]

theorem Action.atom_injective {r : Nat} {a b : Action L X r} (h : a.atom = b.atom) : a = b := by
  cases a <;> cases b <;> simp_all [Action.atom, Fin.ext_iff]
  all_goals first
    | exact Sum.inr.inj h
    | exact Sum.inl.inj h
    | exact ⟨Sum.inl.inj h.1,Sum.inr.inj h.2⟩
    | exact ⟨Sum.inl.inj h.2.1,Sum.inr.inj h.2.2,EventSymbol.vote.inj h.1⟩
    | (have := EventSymbol.vote.inj h.1; omega)

/-- The early rank of a learner with budget `B l`. -/
def rk (B : L → Nat) (l : L) : Nat := B l - 1

/-- The budget as a function on the framework's values. -/
def vB (B : L → Nat) : Val L X → Nat := Sum.elim B (fun _ => 0)

/-- The early rank as a function on the framework's values. -/
def vrk (B : L → Nat) : Val L X → Nat := fun a => vB B a - 1

def budgetSymbols (B : L → Nat) (r : Nat) : ThyHBB4C.ProtocolSignature (Sig L X) :=
  { symbols r with depthBound := vB B }

/-- `p` has an event `E` somewhere in the history. -/
def Did (H : History P (Sig L X).EventType) (p : P) (E : (Sig L X).EventType) : Prop :=
  ∃ e ∈ H.val, e.place = p ∧ Matches E e

def Present (H : History P (Sig L X).EventType) (p : P) {r : Nat} (a : Action L X r) : Prop :=
  Did H p a.atom

/-- The seals in `R` report a vote of band `s` for `v`, cast for a learner in the row of `l`. -/
def reports (T : Topology (Sig L X) P) (B : L → Nat) (x : View P (Val L X)) (l : L)
    (R : Set (World P (Sig L X).EventType)) (s : Band) (v : X) : Prop :=
  ∃ t ∈ R, ∃ e, e ≪ t ∧ e.place = t.place ∧
    ∃ a : L, x.row (.inl l) (.inl a) ∧ Support T (vrk B) s (.inl a) (.inr v) e

/-- A quorum of seals of `l` nominates `v`: high reports first. -/
def handoff (T : Topology (Sig L X) P) (B : L → Nat) (r : Nat) (x : View P (Val L X))
    (l : L) (v : X) : Prop :=
  ∃ R : Set (World P (Sig L X).EventType),
    (∀ t ∈ R, t ∈ x.evidence ∧ Matches ((Action.seal l : Action L X r).atom) t) ∧
    (∃ k : L, x.row (.inl l) (.inl k) ∧ signs T (.inl k) R) ∧
    (reports T B x l R .high v ∨
      ((∀ u, ¬ reports T B x l R .high u) ∧ reports T B x l R .direct v))

/-- The permission to vote. `own E` says that the participant has itself done `E`. -/
def votePermissionBy (T : Topology (Sig L X) P) (r : Nat) (own : (Sig L X).EventType → Prop)
    (x : View P (Val L X)) (l : L) (v : X) (n : Nat) : Prop :=
  (match n with
   | 0 => Cert T x (.inl l) ⟨.echo,[.inr v]⟩ ∨
       ∃ (b : L) (m : Nat), x.row (.inl l) (.inl b) ∧ Seen x ⟨.vote m,[.inl b,.inr v]⟩
   | m+1 => Cert T x (.inl l) ⟨.vote m,[.inl l,.inr v]⟩) ∧
  (∀ (b : L) (u : X), own ⟨.vote n,[.inl b,.inr u]⟩ → x.row (.inl l) (.inl b) → u ≠ v →
    ∃ (c : L) (m : Nat), n < m ∧ x.row (.inl l) (.inl c) ∧ Seen x ⟨.vote m,[.inl c,.inr v]⟩) ∧
  ∀ c : L, x.row (.inl l) (.inl c) → ¬ own ((Action.seal c : Action L X r).atom)

/-- What a participant with view `x` is permitted to do, where `own E` says that
it has itself done `E`. -/
def PermittedBy (T : Topology (Sig L X) P) (B : L → Nat) {r : Nat}
    (own : (Sig L X).EventType → Prop) (x : View P (Val L X)) : Action L X r → Prop
  | .echo v => Seen x ⟨.propose,[.inr v]⟩ ∧ ∀ u : X, own ⟨.echo,[.inr u]⟩ → v = u
  | .vote l v n => votePermissionBy T r own x l v n.val
  | .seal l =>
      ∃ (b c : L) (v u : X) (n m : Nat), x.row (.inl l) (.inl b) ∧ x.row (.inl l) (.inl c) ∧ v ≠ u ∧
        rk B l ≤ n ∧ rk B l ≤ m ∧
        Seen x ⟨.vote n,[.inl b,.inr v]⟩ ∧ Seen x ⟨.vote m,[.inl c,.inr u]⟩
  | .echoR l v =>
      handoff T B r x l v ∧
      ∀ (c : L) (u : X), x.row (.inl l) (.inl c) →
        own ((Action.echoR c u : Action L X r).atom) → v = u
  | .readyR l v =>
      ∃ k : L, x.row (.inl l) (.inl k) ∧ Cert T x (.inl k) ((Action.echoR l v : Action L X r).atom)
  | .fast _ v => ∀ q, x.sequential q → Own x q ⟨.echo,[.inr v]⟩
  | .deliver l v =>
      (∃ d, signs T (.inl l) (fun e => e ∈ x.evidence ∧ Support T (vrk B) d (.inl l) (.inr v) e)) ∨
      ∃ c k : L, x.row (.inl l) (.inl c) ∧ x.row (.inl l) (.inl k) ∧
        Cert T x (.inl k) ((Action.readyR c v : Action L X r).atom)

/-- What a participant owes: an echo once, a recovery echo once for a learner,
and everything else whenever it is permitted. -/
def EnabledBy (T : Topology (Sig L X) P) (B : L → Nat) {r : Nat}
    (own : (Sig L X).EventType → Prop) (x : View P (Val L X)) (act : Action L X r) : Prop :=
  PermittedBy T B own x act ∧
  match act with
  | .echo _ => ∀ v : X, ¬ own ⟨.echo,[.inr v]⟩
  | .echoR l _ => ∀ v : X, ¬ own ((Action.echoR l v : Action L X r).atom)
  | _ => True

/-- The permission to vote at a view: the participant's own actions are those in view. -/
def votePermission (T : Topology (Sig L X) P) (r : Nat) (p : P)
    (x : View P (Val L X)) (l : L) (v : X) (n : Nat) : Prop :=
  votePermissionBy T r (Own x p) x l v n

/-- What a participant `p` with view `x` is permitted to do (the backward rules). -/
def Permitted (T : Topology (Sig L X) P) (B : L → Nat) {r : Nat} (p : P)
    (x : View P (Val L X)) (act : Action L X r) : Prop :=
  PermittedBy T B (Own x p) x act

def Enabled (T : Topology (Sig L X) P) (B : L → Nat) {r : Nat} (p : P)
    (x : View P (Val L X)) (act : Action L X r) : Prop :=
  EnabledBy T B (Own x p) x act

/-- An event is null, a proposal, or a permitted action. The framework lets the
environment propose any of its values. -/
def Allowed (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P) (B : L → Nat)
    (r : Nat) (w : World P (Sig L X).EventType) : Prop :=
  w.event = † ∨ (∃ v : Val L X, w.event = .some ⟨.propose,[v]⟩) ∨
    ∃ act : Action L X r, Matches act.atom w ∧ Permitted T B w.place (view κ w.place w.time) act

def Executions (B : L → Nat) (r : Nat) (M : Model (Sig L X) P) : Prop :=
  ∀ w ∈ M.history.val, Allowed M.learner (corrOf (symbols r).toBase M) B r w

def Fair (B : L → Nat) (r : Nat) (M : Model (Sig L X) P) : Prop :=
  (M ⊨ᵀ ThyLive (symbols r).liveSymb) ∧
    ∀ p, IsLive (symbols r).toBase M p M.history.val →
      ∃ t, OwnVoteRecovery.Terminal M p t ∧ ∀ a : Action L X r,
        Enabled M.learner B p (view (corrOf (symbols r).toBase M) p t.time) a →
          Present M.history p a

/-- The obligations at a last tuple that need not be a null event: every action
that is enabled there has been done, where the participant's own actions are
all those it has ever done. -/
def Saturated (B : L → Nat) (r : Nat) (M : Model (Sig L X) P) : Prop :=
  (M ⊨ᵀ ThyLive (symbols r).liveSymb) ∧
    ∀ p, IsLive (symbols r).toBase M p M.history.val →
      ∃ t, t ∈ M.history.val ∧ t.place = p ∧
        (∀ u ∈ M.history.val, u.place = p → u ≪ t ∨ u = t) ∧
        ∀ a : Action L X r,
          EnabledBy M.learner B (Did M.history p)
            (view (corrOf (symbols r).toBase M) p t.time) a → Present M.history p a

variable {r : Nat} {B : L → Nat} {M : Model (Sig L X) P}
variable {T : Topology (Sig L X) P} {κ : Correlation (Sig L X) P}
variable {w : World P (Sig L X).EventType}

/-- At a null last event the two readings of "own action" agree, so a fair
model is saturated. -/
theorem Fair.saturated (hf : Fair B r M) : Saturated B r M := by
  refine ⟨hf.1,fun p hp => ?_⟩
  obtain ⟨t,ht,h⟩ := hf.2 p hp
  have own : Did M.history p = Own (view (corrOf (symbols r).toBase M) p t.time) p := by
    funext E
    apply propext
    constructor
    · rintro ⟨e,he,hp',hE⟩
      rcases ht.2.2.2 e he hp' with hlt | rfl
      · exact own_iff.mpr ⟨e,hlt,hp',hE⟩
      · exact nomatch ht.2.2.1.symm.trans hE
    · intro h
      obtain ⟨e,he,hp',hE⟩ := own_iff.mp h
      exact ⟨e,M.history.time_subset ht.1 e he,hp',hE⟩
  refine ⟨t,ht.1,ht.2.1,ht.2.2.2,fun a ha => h a ?_⟩
  rw [own] at ha
  exact ha

omit [Nonempty P] in
theorem permitted_of_matches (hb : Allowed T κ B r w) {a : Action L X r}
    (hE : Matches a.atom w) : Permitted T B w.place (view κ w.place w.time) a := by
  rcases hb with h | ⟨v,h⟩ | ⟨b,h,hp⟩
  · exact nomatch h.symm.trans hE
  · exact (a.atom_nonproposal (congrArg Signature.Event.sym
      (MaybeEvent.some.inj (hE.symm.trans h)))).elim
  · exact Action.atom_injective (MaybeEvent.some.inj (h.symm.trans hE)) ▸ hp

omit [Nonempty P] in
/-- A vote event has a learner and a value, and satisfies the vote permission. -/
theorem vote_inv (hb : Allowed T κ B r w) {n : Nat} {a v : Val L X}
    (hE : Matches ⟨.vote n,[a,v]⟩ w) :
    ∃ (l : L) (x : X), a = .inl l ∧ v = .inr x ∧
      votePermission T r w.place (view κ w.place w.time) l x n := by
  rcases hb with h | ⟨u,h⟩ | ⟨act,h,hp⟩
  · exact nomatch h.symm.trans hE
  · exact nomatch MaybeEvent.some.inj (h.symm.trans hE)
  · have eq := MaybeEvent.some.inj (h.symm.trans hE)
    cases act <;> simp [Action.atom] at eq
    rename_i l u m
    rcases eq with ⟨hm,rfl,rfl⟩
    exact ⟨l,u,rfl,rfl,EventSymbol.vote.inj hm ▸ hp⟩

omit [Nonempty P] in
theorem echo_inv (hb : Allowed T κ B r w) {v : Val L X}
    (hE : Matches ⟨.echo,[v]⟩ w) : ∃ x : X, v = .inr x := by
  rcases hb with h | ⟨u,h⟩ | ⟨act,h,hp⟩
  · exact nomatch h.symm.trans hE
  · exact nomatch MaybeEvent.some.inj (h.symm.trans hE)
  · have eq := MaybeEvent.some.inj (h.symm.trans hE)
    cases act <;> simp [Action.atom] at eq
    exact ⟨_,eq.symm⟩

/-- Actual normal votes satisfy the original local rules under an auxiliary
vocabulary whose two delivery symbols are absent from this particular history. -/
theorem auxiliary_backward (hb : Executions B r M) :
    BackwardRules M (CertificateSafety.safetySymbols r M) := by
  apply Stable.Construction.backward_of_local
  intro w hw
  have hb' := hb w hw
  constructor
  · intro v hv
    obtain ⟨x,rfl⟩ := echo_inv hb' hv
    have hp := permitted_of_matches hb' (a := .echo x) hv
    exact seen_iff.mp hp.1
  · intro l v hv
    obtain ⟨l,x,rfl,rfl,hp⟩ := vote_inv hb' (n := 0) hv
    rcases hp.1 with h | ⟨s,m,hs,h⟩
    · exact Or.inl (cert_iff_has.mp h)
    · exact Or.inr ⟨.inl s,m,hs,seen_iff.mp h⟩
  · intro l v n hv
    obtain ⟨l,x,rfl,rfl,hp⟩ := vote_inv hb' (n := n+1) hv
    exact cert_iff_has.mp hp.1
  · intro l v hv
    exact (CertificateSafety.unusedRank_absent M (Nat.le_refl _) hw [l,v] hv).elim
  · intro l v hv
    exact (CertificateSafety.unusedRank_absent M (Nat.le_succ _) hw [l,v] hv).elim
  · intro v u hv hu
    obtain ⟨x,rfl⟩ := echo_inv hb' hv
    obtain ⟨t,ht,htp,hE⟩ := hu
    obtain ⟨y,rfl⟩ := echo_inv (hb t (M.history.time_subset hw t ht)) hE
    have hp := permitted_of_matches hb' (a := .echo x) hv
    exact congrArg Sum.inr (hp.2 y (own_iff.mpr ⟨t,ht,htp,hE⟩))
  · intro l b v u n hv hu hc hne
    obtain ⟨l,x,rfl,rfl,hp⟩ := vote_inv hb' hv
    obtain ⟨t,ht,htp,hE⟩ := hu
    obtain ⟨b,y,rfl,rfl,_⟩ := vote_inv (hb t (M.history.time_subset hw t ht)) hE
    obtain ⟨c,m,hm,hl,hs⟩ := hp.2.1 b y (own_iff.mpr ⟨t,ht,htp,hE⟩) hc
      (fun h => hne (congrArg Sum.inr h))
    exact ⟨.inl c,m,hm,hl,seen_iff.mp hs⟩

theorem safetyVM (hb : Executions B r M) (he : Env (budgetSymbols B r) M) :
    ProtocolVM (safeModel r M) (safeSymbols r M) := by
  have hd : DistinctSymbols (safeSymbols r M) := by
    constructor <;> intros <;> simp [FrozenRecovery.Concrete.safeSymbols,CertificateSafety.safetySymbols,symbols]
  apply Stable.safety_model hd (auxiliary_backward hb)
  exact ⟨⟨fun _ => Nat.le_refl _,he.1.correlationSeq,he.1.correlationSymm,he.1.correlationTrans,
    he.1.correlationPast⟩,he.2⟩


omit [Nonempty P] in
theorem deliver_inv (hb : Allowed T κ B r w) {a v : Val L X}
    (hE : Matches ⟨.deliverSlow,[a,v]⟩ w) : ∃ (l : L) (x : X), a = .inl l ∧ v = .inr x := by
  rcases hb with h | ⟨u,h⟩ | ⟨act,h,hp⟩
  · exact nomatch h.symm.trans hE
  · exact nomatch MaybeEvent.some.inj (h.symm.trans hE)
  · have eq := MaybeEvent.some.inj (h.symm.trans hE)
    cases act <;> simp [Action.atom] at eq
    exact ⟨_,_,eq.1.symm,eq.2.symm⟩

omit [Nonempty P] in
theorem fast_inv (hb : Allowed T κ B r w) {a v : Val L X}
    (hE : Matches ⟨.deliverFast,[a,v]⟩ w) : ∃ (l : L) (x : X), a = .inl l ∧ v = .inr x := by
  rcases hb with h | ⟨u,h⟩ | ⟨act,h,hp⟩
  · exact nomatch h.symm.trans hE
  · exact nomatch MaybeEvent.some.inj (h.symm.trans hE)
  · have eq := MaybeEvent.some.inj (h.symm.trans hE)
    cases act <;> simp [Action.atom] at eq
    exact ⟨_,_,eq.1.symm,eq.2.symm⟩

omit [Nonempty P] in
theorem seen_of_cert {x : View P (Val L X)} {k : Val L X} {E : (Sig L X).EventType}
    (h : Cert T x k E) : Seen x E := by
  obtain ⟨Q,hQ,h⟩ := h
  obtain ⟨q,hq,_⟩ := (T k).pairwiseInter hQ hQ
  obtain ⟨t,_,ht,hE⟩ := h q hq
  exact ⟨t,ht,hE⟩

/-- The row of a value in the safety model is the row that a view shows. -/
theorem row_iff {a b : Val L X} :
    Row (safeModel r M) (safeSymbols r M) w a b ↔ (ctx r M w).row a b :=
  stripLive_correlated M (safeSymbols r M).correlationSymb w a b

theorem safe_depth (he : Env (budgetSymbols B r) M) (a : Val L X) :
    maxDepth (safeModel r M) (Correlated (safeModel r M) (safeSymbols r M).correlationSymb) a ≤ vrk B a+1 := by
  rw [stripLive_maxDepth]
  have hd := he.1.depthBound_dominates a
  change maxDepth M (Correlated M (safeSymbols r M).correlationSymb) a ≤ vB B a at hd
  unfold vrk
  omega

/-- **A seal is a trigger.** The world of a seal of `l` sees a conflict in the
row of `l`, at or above the early rank of `l`. -/
theorem seal_trigger (hb : Executions B r M) {l : L}
    {s : World P (Sig L X).EventType} (hs : s ∈ M.history.val)
    (hE : Matches ((Action.seal l : Action L X r).atom) s) :
    Trigger (safeModel r M) (safeSymbols r M) (vrk B) s (.inl l)
      (Row (safeModel r M) (safeSymbols r M) s (.inl l)) := by
  obtain ⟨b,c,v,u,n,m,hlb,hlc,hne,hn,hm,hv,hu⟩ := permitted_of_matches (hb s hs) hE
  obtain ⟨e,he,heE⟩ := seen_iff.mp hv
  obtain ⟨f,hf,hfE⟩ := seen_iff.mp hu
  exact ⟨rfl,.inl b,.inl c,.inr v,.inr u,n,m,row_iff.mpr hlb,row_iff.mpr hlc,
    fun h => hne (Sum.inr.inj h),hn,hm,
    ⟨e,he,(safe_event _ (M.history.time_subset hs e he)).mpr heE⟩,
    f,hf,(safe_event _ (M.history.time_subset hs f hf)).mpr hfE⟩

/-- A sealed learner is in its own row. -/
theorem seal_self (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L}
    {s : World P (Sig L X).EventType} (hs : s ∈ M.history.val)
    (hE : Matches ((Action.seal l : Action L X r).atom) s) :
    Row (safeModel r M) (safeSymbols r M) s (.inl l) (.inl l) := by
  obtain ⟨_,i,_,_,_,_,_,hi,_⟩ := seal_trigger hb hs hE
  have vm := safetyVM hb he
  have hs' := M.time_le_of_mem hs
  exact vm.correlationTrans hs' hi (vm.correlationSymm hs' hi)

/-- **A seal freezes the row.** After a seal of `l`, every value in the row of
`l` at the seal has exactly that row. -/
theorem frozen (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L}
    {s : World P (Sig L X).EventType} (hs : s ∈ M.history.val)
    (hE : Matches ((Action.seal l : Action L X r).atom) s)
    {t : World P (Sig L X).EventType} (ht : t.time ⪯ M.history.val) (hst : s ≪ t)
    {b : Val L X} (hb' : Row (safeModel r M) (safeSymbols r M) s (.inl l) b) :
    Row (safeModel r M) (safeSymbols r M) t b = Row (safeModel r M) (safeSymbols r M) s (.inl l) :=
  frozen_class (safetyVM hb he) (safe_causal he) (safe_depth he) (M.time_le_of_mem hs) ht hst
    (seal_trigger hb hs hE) hb'

/-- The row of a sealed learner is the same at the seal, at every later world
and at the end. -/
theorem row_final (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L}
    {s : World P (Sig L X).EventType} (hs : s ∈ M.history.val)
    (hE : Matches ((Action.seal l : Action L X r).atom) s) (q : P)
    {t : World P (Sig L X).EventType} (ht : t.time ⪯ M.history.val) (hst : s ≪ t ∨ s = t) :
    Row (safeModel r M) (safeSymbols r M) t (.inl l) =
      Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) := by
  have hf := frozen hb he hs hE (t := finalWorld M q) (PreHistory.happensBeforeEq_refl _) hs
    (seal_self hb he hs hE)
  rcases hst with hst | rfl
  · exact (frozen hb he hs hE ht hst (seal_self hb he hs hE)).trans hf.symm
  · exact hf.symm

/-- A recovery echo of `l` has a seal of `l` in its past. -/
theorem echoR_seal (hb : Executions B r M) {l : L} {x : X}
    {e : World P (Sig L X).EventType} (he : e ∈ M.history.val)
    (hE : Matches ((Action.echoR l x : Action L X r).atom) e) :
    ∃ s, s ≪ e ∧ Matches ((Action.seal l : Action L X r).atom) s := by
  obtain ⟨R,hs,⟨k,_,Q,hQ,h⟩,_⟩ := (permitted_of_matches (hb e he) hE).1
  obtain ⟨p,hp,_⟩ := (M.learner (.inl k)).pairwiseInter hQ hQ
  obtain ⟨s,_,hsR⟩ := h p hp
  exact ⟨s,(hs s hsR).1.1,(hs s hsR).2⟩

/-- A recovery ready of `l` has a seal of `l` in its past. -/
theorem readyR_seal (hb : Executions B r M) {l : L} {x : X}
    {e : World P (Sig L X).EventType} (he : e ∈ M.history.val)
    (hE : Matches ((Action.readyR l x : Action L X r).atom) e) :
    ∃ s, s ≪ e ∧ Matches ((Action.seal l : Action L X r).atom) s := by
  obtain ⟨k,_,Q,hQ,h⟩ := permitted_of_matches (hb e he) hE
  obtain ⟨p,hp,_⟩ := (M.learner (.inl k)).pairwiseInter hQ hQ
  obtain ⟨t,_,ht,htE⟩ := h p hp
  obtain ⟨s,hs,hsE⟩ := echoR_seal hb (M.history.time_subset he t ht.1) htE
  exact ⟨s,accessible_trans (M.time_le_of_mem he) hs ht.1,hsE⟩

theorem echoR_row (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L} {x : X}
    {e : World P (Sig L X).EventType} (heM : e ∈ M.history.val)
    (hE : Matches ((Action.echoR l x : Action L X r).atom) e) (q : P) :
    Row (safeModel r M) (safeSymbols r M) e (.inl l) =
      Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) := by
  obtain ⟨s,hs,hsE⟩ := echoR_seal hb heM hE
  exact row_final hb he (M.history.time_subset heM s hs) hsE q (M.time_le_of_mem heM) (Or.inl hs)

theorem readyR_row (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L} {x : X}
    {e : World P (Sig L X).EventType} (heM : e ∈ M.history.val)
    (hE : Matches ((Action.readyR l x : Action L X r).atom) e) (q : P) :
    Row (safeModel r M) (safeSymbols r M) e (.inl l) =
      Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) := by
  obtain ⟨s,hs,hsE⟩ := readyR_seal hb heM hE
  exact row_final hb he (M.history.time_subset heM s hs) hsE q (M.time_le_of_mem heM) (Or.inl hs)

theorem raw_signed (hw : w.time ⪯ M.history.val) {k : Val L X} (E : (Sig L X).EventType) :
    SignedQuorum (safeModel r M) w k (fun t => t ∈ M.history.val ∧ Matches E t) ↔
      Cert M.learner (ctx r M w) k E := by
  constructor <;> rintro ⟨Q,hQ,h⟩ <;> refine ⟨Q,hQ,fun p hp => ?_⟩
  · obtain ⟨t,ht,htp,_,hE⟩ := h p hp
    exact ⟨t,htp,⟨ht,fun hn => nomatch hn.symm.trans hE⟩,hE⟩
  · obtain ⟨t,htp,ht,hE⟩ := h p hp
    exact ⟨t,ht.1,htp,past_mem hw ht.1,hE⟩

/-- The seals in `R` are seals of `l` in the past of `w`. -/
def Seals (r : Nat) (w : World P (Sig L X).EventType) (l : L)
    (R : Set (World P (Sig L X).EventType)) : Prop :=
  ∀ t ∈ R, t ≪ w ∧ Matches ((Action.seal l : Action L X r).atom) t

theorem cast_handoff (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hw : w.time ⪯ M.history.val) {l : L} {R : Set (World P (Sig L X).EventType)}
    (hs : Seals r w l R)
    (hq : ∃ k : L, (ctx r M w).row (.inl l) (.inl k) ∧ signs M.learner (.inl k) R) :
    Handoff (safeModel r M) (safeSymbols r M) (vrk B) w
      (Row (safeModel r M) (safeSymbols r M) w (.inl l)) R := by
  refine ⟨?_, fun t ht => (hs t ht).1, ?_, ?_⟩
  · obtain ⟨k,hk,Q,hQ,h⟩ := hq
    refine ⟨.inl k,row_iff.mpr hk,Q,hQ,fun p hp => ?_⟩
    obtain ⟨t,htp,ht⟩ := h p hp
    exact ⟨t,ht,htp⟩
  · intro t ht a _ v d hv
    have h := (support_iff (support_actual hv)).mp hv
    have hseal := (hs t ht).2
    cases d with
    | high => exact nomatch (congrArg Signature.Event.args (MaybeEvent.some.inj (hseal.symm.trans h)))
    | direct => exact nomatch (congrArg Signature.Event.args (MaybeEvent.some.inj (hseal.symm.trans h.1)))
  · intro t ht e hte hp a ha v d hv
    have heM := support_actual hv
    have htM := past_mem hw (hs t ht).1
    have hsup := (support_iff heM).mp hv
    have hvote : ∃ n, Matches ⟨.vote n,[a,v]⟩ e := by
      cases d with
      | high => exact ⟨_,hsup⟩
      | direct => exact ⟨_,hsup.1⟩
    obtain ⟨n,hvote⟩ := hvote
    obtain ⟨a',x,rfl,rfl,perm⟩ := vote_inv (hb e heM) hvote
    have self := seal_self hb he htM (hs t ht).2
    have hw' := frozen hb he htM (hs t ht).2 hw (hs t ht).1 self
    have he' := frozen hb he htM (hs t ht).2 (M.time_le_of_mem heM) hte (hw' ▸ ha)
    exact perm.2.2 l (row_iff.mp (he' ▸ self)) (own_iff.mpr ⟨t,hte,hp,(hs t ht).2⟩)

theorem cast_report (hb : Executions B r M) (hw : w.time ⪯ M.history.val) {l : L}
    {R : Set (World P (Sig L X).EventType)} (hs : Seals r w l R) {d : Band} {v : Val L X} :
    Reported (safeModel r M) (safeSymbols r M) (vrk B)
        (Row (safeModel r M) (safeSymbols r M) w (.inl l)) R d v ↔
      ∃ x : X, v = .inr x ∧ reports M.learner B (ctx r M w) l R d x := by
  constructor
  · rintro ⟨t,ht,e,het,hp,a,ha,hv⟩
    have heM := support_actual hv
    have hsup := (support_iff heM).mp hv
    have hvote : ∃ n, Matches ⟨.vote n,[a,v]⟩ e := by
      cases d with
      | high => exact ⟨_,hsup⟩
      | direct => exact ⟨_,hsup.1⟩
    obtain ⟨n,hvote⟩ := hvote
    obtain ⟨a',x,rfl,rfl,_⟩ := vote_inv (hb e heM) hvote
    exact ⟨x,rfl,t,ht,e,het,hp,a',row_iff.mp ha,hsup⟩
  · rintro ⟨x,rfl,t,ht,e,het,hp,a,ha,hv⟩
    exact ⟨t,ht,e,het,hp,.inl a,row_iff.mpr ha,
      (support_iff (past_mem hw (accessible_trans hw het (hs t ht).1))).mpr hv⟩

theorem cast_report_val (hb : Executions B r M) (hw : w.time ⪯ M.history.val) {l : L}
    {R : Set (World P (Sig L X).EventType)} (hs : Seals r w l R) {d : Band} {x : X} :
    Reported (safeModel r M) (safeSymbols r M) (vrk B)
        (Row (safeModel r M) (safeSymbols r M) w (.inl l)) R d (.inr x) ↔
      reports M.learner B (ctx r M w) l R d x := by
  rw [cast_report hb hw hs]
  exact ⟨fun ⟨y,hy,h⟩ => Sum.inr.inj hy ▸ h,fun h => ⟨x,rfl,h⟩⟩

theorem cast_nomination (hb : Executions B r M) (hw : w.time ⪯ M.history.val) {l : L}
    {R : Set (World P (Sig L X).EventType)} (hs : Seals r w l R) {x : X} :
    Nominates (safeModel r M) (safeSymbols r M) (vrk B)
        (Row (safeModel r M) (safeSymbols r M) w (.inl l)) R (.inr x) ↔
      (reports M.learner B (ctx r M w) l R .high x ∨
        ((∀ u, ¬ reports M.learner B (ctx r M w) l R .high u) ∧
          reports M.learner B (ctx r M w) l R .direct x)) := by
  constructor
  · rintro (h | ⟨hn,h⟩)
    · exact Or.inl ((cast_report_val hb hw hs).mp h)
    · exact Or.inr ⟨fun u hu => hn (.inr u) ((cast_report_val hb hw hs).mpr hu),
        (cast_report_val hb hw hs).mp h⟩
  · rintro (h | ⟨hn,h⟩)
    · exact Or.inl ((cast_report_val hb hw hs).mpr h)
    · refine Or.inr ⟨fun u hu => ?_,(cast_report_val hb hw hs).mpr h⟩
      obtain ⟨y,rfl,hy⟩ := (cast_report hb hw hs).mp hu
      exact hn y hy

/-- Read the recovery messages of an execution as messages for a class of
values: the class of a message for `l` is the row of `l` where it is sent. -/
noncomputable def recoveryRules (hb : Executions B r M) (he : Env (budgetSymbols B r) M) :
    RecoveryRules (safeModel r M) (safeSymbols r M) (vrk B) where
  echo C v e := e ∈ M.history.val ∧ ∃ (l : L) (x : X), v = .inr x ∧
    Matches ((Action.echoR l x : Action L X r).atom) e ∧
    C = Row (safeModel r M) (safeSymbols r M) e (.inl l)
  ready C v e := e ∈ M.history.val ∧ ∃ (l : L) (x : X), v = .inr x ∧
    Matches ((Action.readyR l x : Action L X r).atom) e ∧
    C = Row (safeModel r M) (safeSymbols r M) e (.inl l)
  echoSame := by
    rintro C v u e ⟨_,l,x,rfl,hE,_⟩ ⟨_,l',x',rfl,hE',_⟩
    have hh := Action.atom_injective (MaybeEvent.some.inj (hE.symm.trans hE'))
    exact congrArg Sum.inr (Action.echoR.inj hh).2
  echoNE := by
    rintro C v u e f hef hp ⟨heM,l,x,rfl,hE,hC⟩ ⟨hfM,l',x',rfl,hE',hC'⟩
    have hh := permitted_of_matches (hb f hfM) hE'
    obtain ⟨_,_,⟨k,hk,_⟩,_⟩ := (permitted_of_matches (hb e heM) hE).1
    have vm := safetyVM hb he
    have he' := M.time_le_of_mem heM
    have hlk := row_iff.mpr hk
    have self : Row (safeModel r M) (safeSymbols r M) e (.inl l) (.inl l) :=
      vm.correlationTrans he' hlk (vm.correlationSymm he' hlk)
    have hrow : Row (safeModel r M) (safeSymbols r M) f (.inl l') (.inl l) := by
      rw [← hC',hC]; exact self
    exact congrArg Sum.inr (hh.2 l x (row_iff.mp hrow) (own_iff.mpr ⟨e,hef,hp,hE⟩)).symm
  echoReport := by
    rintro C v e heM ⟨_,l,x,rfl,hE,rfl⟩
    obtain ⟨R,hs,hq,hc⟩ := (permitted_of_matches (hb e heM) hE).1
    have hh : Seals r e l R := fun t ht => ⟨(hs t ht).1.1,(hs t ht).2⟩
    exact ⟨R,cast_handoff hb he (M.time_le_of_mem heM) hh hq,
      (cast_nomination hb (M.time_le_of_mem heM) hh).mpr hc⟩
  readyPast := by
    rintro C v e heM ⟨_,l,x,rfl,hE,rfl⟩
    obtain ⟨k,hk,Q,hQ,h⟩ := permitted_of_matches (hb e heM) hE
    refine Or.inl ⟨.inl k,row_iff.mpr hk,Q,hQ,fun p hp => ?_⟩
    obtain ⟨t,htp,ht,htE⟩ := h p hp
    have htM := M.history.time_subset heM t ht.1
    exact ⟨t,ht.1,htp,htM,l,x,rfl,htE,
      (readyR_row hb he heM hE p).trans (echoR_row hb he htM htE p).symm⟩

/-- After a seal of `l`, every value in the final row of `l` has that row, at
the seal and at every later world. -/
theorem frozen_final (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L}
    {s : World P (Sig L X).EventType} (hs : s ∈ M.history.val)
    (hE : Matches ((Action.seal l : Action L X r).atom) s) (q : P)
    {t : World P (Sig L X).EventType} (ht : t.time ⪯ M.history.val) (hst : s ≪ t ∨ s = t)
    {i : Val L X} (hi : Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) i) :
    Row (safeModel r M) (safeSymbols r M) t i =
      Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) := by
  have hs' := M.time_le_of_mem hs
  have rs := row_final hb he hs hE q hs' (Or.inr rfl)
  have hi' : Row (safeModel r M) (safeSymbols r M) s (.inl l) i := rs ▸ hi
  rcases hst with hst | rfl
  · exact (frozen hb he hs hE ht hst hi').trans rs
  · have vm := safetyVM hb he
    rw [← rs]
    exact funext fun j => propext
      ⟨vm.correlationTrans hs' hi',vm.correlationTrans hs' (vm.correlationSymm hs' hi')⟩

/-- A world that sees a seal of `l` shows the final row of `l`. -/
theorem sealed_row (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L}
    (hw : w.time ⪯ M.history.val)
    (hs : Seen (ctx r M w) ((Action.seal l : Action L X r).atom)) (q : P) :
    Row (safeModel r M) (safeSymbols r M) w (.inl l) =
      Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) := by
  obtain ⟨s,hsw,hE⟩ := seen_iff.mp hs
  exact row_final hb he (past_mem hw hsw) hE q hw (Or.inl hsw)

/-- **A visible seal can be repeated.** Whoever sees a seal of `l` sees the
conflict behind it, in its own row of `l`. So relaying seals needs no rule. -/
theorem seal_visible (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L}
    (hw : w.time ⪯ M.history.val)
    (hs : Seen (ctx r M w) ((Action.seal l : Action L X r).atom)) :
    Permitted M.learner B w.place (ctx r M w) (Action.seal l : Action L X r) := by
  obtain ⟨s,hsw,hE⟩ := seen_iff.mp hs
  have hsM := past_mem hw hsw
  have row := (frozen hb he hsM hE hw hsw (seal_self hb he hsM hE)).symm
  obtain ⟨b,c,v,u,n,m,hlb,hlc,hne,hn,hm,hv,hu⟩ := permitted_of_matches (hb s hsM) hE
  obtain ⟨e,he',heE⟩ := seen_iff.mp hv
  obtain ⟨f,hf,hfE⟩ := seen_iff.mp hu
  exact ⟨b,c,v,u,n,m,row_iff.mp (row ▸ row_iff.mpr hlb),row_iff.mp (row ▸ row_iff.mpr hlc),hne,hn,hm,
    seen_iff.mpr ⟨e,accessible_trans hw he' hsw,heE⟩,seen_iff.mpr ⟨f,accessible_trans hw hf hsw,hfE⟩⟩

/-- **A visible ready can be repeated.** Whoever sees a recovery ready sees the
quorum of recovery echoes behind it. So relaying readies needs no rule. -/
theorem ready_visible (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L} {x : X}
    (hw : w.time ⪯ M.history.val)
    (hr : Seen (ctx r M w) ((Action.readyR l x : Action L X r).atom)) :
    Permitted M.learner B w.place (ctx r M w) (Action.readyR l x : Action L X r) := by
  obtain ⟨t,htw,hE⟩ := seen_iff.mp hr
  have htM := past_mem hw htw
  obtain ⟨s,hst,hsE⟩ := readyR_seal hb htM hE
  have hsM := M.history.time_subset htM s hst
  have rw' := row_final hb he hsM hsE w.place hw (Or.inl (accessible_trans hw hst htw))
  have rt := readyR_row hb he htM hE w.place
  obtain ⟨k,hk,Q,hQ,h⟩ := permitted_of_matches (hb t htM) hE
  refine ⟨k,row_iff.mp (rw' ▸ rt ▸ row_iff.mpr hk),Q,hQ,fun p hp => ?_⟩
  obtain ⟨e,hep,he',heE⟩ := h p hp
  exact ⟨e,hep,⟨accessible_trans hw he'.1 htw,he'.2⟩,heE⟩

/-- Whoever sees a recovery ready of `l` sees a seal of `l`. -/
theorem ready_seal (hb : Executions B r M) {l : L} {x : X} (hw : w.time ⪯ M.history.val)
    (hr : Seen (ctx r M w) ((Action.readyR l x : Action L X r).atom)) :
    Seen (ctx r M w) ((Action.seal l : Action L X r).atom) := by
  obtain ⟨t,htw,hE⟩ := seen_iff.mp hr
  obtain ⟨s,hst,hsE⟩ := readyR_seal hb (past_mem hw htw) hE
  exact seen_iff.mpr ⟨s,accessible_trans hw hst htw,hsE⟩

omit [Nonempty P] in
theorem reports_congr {x y : View P (Val L X)} {l : L}
    (h : ∀ a : L, x.row (.inl l) (.inl a) ↔ y.row (.inl l) (.inl a))
    {R : Set (World P (Sig L X).EventType)} {d : Band} {v : X} :
    reports T B x l R d v ↔ reports T B y l R d v := by
  constructor <;> rintro ⟨t,ht,e,het,hp,a,ha,hv⟩
  · exact ⟨t,ht,e,het,hp,a,(h a).mp ha,hv⟩
  · exact ⟨t,ht,e,het,hp,a,(h a).mpr ha,hv⟩

/-- The final row of a sealed learner is a class: its members are pairwise correlated. -/
theorem final_pair (hb : Executions B r M) (he : Env (budgetSymbols B r) M) {l : L}
    {s : World P (Sig L X).EventType} (hs : s ∈ M.history.val)
    (hE : Matches ((Action.seal l : Action L X r).atom) s) (q : P) :
    ∀ i, Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) i →
      ∀ j, Row (safeModel r M) (safeSymbols r M) (finalWorld M q) (.inl l) j →
        Row (safeModel r M) (safeSymbols r M) (finalWorld M q) i j := by
  intro i hi j hj
  rw [frozen_final hb he hs hE q (t := finalWorld M q) (PreHistory.happensBeforeEq_refl _)
    (Or.inl hs) hi]
  exact hj

/-- A recovery echo for a learner whose final row contains a normally decided
learner carries the decided value. -/
theorem echoR_agrees_decided (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a c : L} {v u : X} {d : Band} (hc : GlobalCert M (vrk B) d (.inl a) (.inr v))
    (hw : w ∈ M.history.val) (hE : Matches ((Action.echoR c u : Action L X r).atom) w)
    (hac : Row (safeModel r M) (safeSymbols r M) (finalWorld M w.place) (.inl c) (.inl a)) :
    u = v := by
  let f := finalWorld M w.place
  have hf : f.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  obtain ⟨s,hs,hsE⟩ := echoR_seal hb hw hE
  have hsM := M.history.time_subset hw s hs
  obtain ⟨R,hh,hn⟩ := (recoveryRules hb he).echoReport hw ⟨hw,c,u,rfl,hE,rfl⟩
  rw [echoR_row hb he hw hE w.place] at hh hn
  have hh' : Handoff (safeModel r M) (safeSymbols r M) (vrk B) f
      (Row (safeModel r M) (safeSymbols r M) f (.inl c)) R :=
    { hh with observed := fun t ht => M.history.time_subset hw t (hh.observed t ht) }
  exact Sum.inr.inj ((handoff_iff_decided (safetyVM hb he) hf (fun i _ => safe_depth he i)
    (final_pair hb he hsM hsE w.place) hh' hac ((raw_cert hf).mpr hc)).mp hn)

/-- Whoever sees a quorum of seals of `c`, for a learner in the row of `c`, can
nominate the value of a normal decision in the final row of `c`, even when the
deciding participant is silent. -/
theorem handoff_decided (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a c k : L} {v : X} {d : Band} (hc : GlobalCert M (vrk B) d (.inl a) (.inr v))
    (hw : w ∈ M.history.val)
    (hac : Row (safeModel r M) (safeSymbols r M) (finalWorld M w.place) (.inl c) (.inl a))
    (hck : (ctx r M w).row (.inl c) (.inl k))
    (hs : Cert M.learner (ctx r M w) (.inl k) ((Action.seal c : Action L X r).atom)) :
    handoff M.learner B r (ctx r M w) c v := by
  let R := fun t : World P (Sig L X).EventType =>
    t ∈ (ctx r M w).evidence ∧ Matches ((Action.seal c : Action L X r).atom) t
  let f := finalWorld M w.place
  have hf : f.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hw' := M.time_le_of_mem hw
  have rows := sealed_row hb he hw' (seen_of_cert hs) w.place
  obtain ⟨s,hsw,hsE⟩ := seen_iff.mp (seen_of_cert hs)
  have hsM := M.history.time_subset hw s hsw
  have hq : ∃ k : L, (ctx r M f).row (.inl c) (.inl k) ∧ signs M.learner (.inl k) R :=
    ⟨k,row_iff.mp (rows ▸ row_iff.mpr hck),hs⟩
  have hR : Seals r f c R := fun t ht => ⟨M.history.time_subset hw t ht.1.1,ht.2⟩
  have hn := (handoff_iff_decided (safetyVM hb he) hf (fun i _ => safe_depth he i)
    (final_pair hb he hsM hsE w.place) (cast_handoff hb he hf hR hq) hac ((raw_cert hf).mpr hc)).mpr rfl
  have same : ∀ a : L, (ctx r M f).row (.inl c) (.inl a) ↔ (ctx r M w).row (.inl c) (.inl a) :=
    fun a => ⟨fun h => row_iff.mp (rows ▸ row_iff.mpr h),fun h => row_iff.mp (rows ▸ row_iff.mpr h)⟩
  refine ⟨R,fun _ ht => ht,⟨k,hck,hs⟩,?_⟩
  rcases (cast_nomination hb hf hR).mp hn with h | ⟨hno,h⟩
  · exact Or.inl ((reports_congr same).mp h)
  · exact Or.inr ⟨fun u hu => hno u ((reports_congr same).mpr hu),(reports_congr same).mp h⟩

private theorem cast_decision (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {l : L} {x : X} (p : P) (hw : w ∈ M.history.val)
    (hE : Matches ((Action.deliver l x : Action L X r).atom) w) :
    Outcome (safeModel r M) (safeSymbols r M) (vrk B) (recoveryRules hb he) (finalWorld M p)
      (.inl l) (.inr x) := by
  let f := finalWorld M p
  have hf : f.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hw' := M.time_le_of_mem hw
  rcases permitted_of_matches (hb w hw) hE with ⟨d,Q,hQ,h⟩ | ⟨c,k,hc,hk,Q,hQ,h⟩
  · apply Or.inl
    refine ⟨d,(raw_cert hf).mpr ⟨Q,hQ,fun q hq => ?_⟩⟩
    obtain ⟨e,hep,he,hs⟩ := h q hq
    exact ⟨e,hep,M.history.time_subset hw e he.1,hs⟩
  · obtain ⟨q,hq,_⟩ := (M.learner (.inl k)).pairwiseInter hQ hQ
    obtain ⟨e,_,he',heE⟩ := h q hq
    have heM := M.history.time_subset hw e he'.1
    obtain ⟨s,hs,hsE⟩ := readyR_seal hb heM heE
    have hsM := M.history.time_subset heM s hs
    have hsw : s ≪ w := accessible_trans hw' hs he'.1
    have vm := safetyVM hb he
    have self := seal_self hb he hsM hsE
    have rs := row_final hb he hsM hsE p (M.time_le_of_mem hsM) (Or.inr rfl)
    have rw' := row_final hb he hsM hsE p hw' (Or.inl hsw)
    -- `l` and `k` are in the row of `c`, which is frozen
    have hcl : Row (safeModel r M) (safeSymbols r M) w (.inl c) (.inl l) :=
      vm.correlationSymm hw' (row_iff.mpr hc)
    have hck : Row (safeModel r M) (safeSymbols r M) w (.inl c) (.inl k) :=
      vm.correlationTrans hw' hcl (row_iff.mpr hk)
    refine Or.inr ⟨Row (safeModel r M) (safeSymbols r M) f (.inl c),rw' ▸ hcl,
      ⟨s,hsM,.inl c,rs ▸ seal_trigger hb hsM hsE⟩,.inl k,rw' ▸ hck,Q,hQ,fun q hq => ?_⟩
    obtain ⟨e,hep,he',heE⟩ := h q hq
    have heM := M.history.time_subset hw e he'.1
    exact ⟨e,heM,hep,heM,c,x,rfl,heE,(readyR_row hb he heM heE p).symm⟩

/-- **Agreement.** Deliveries for learners that are correlated at the end carry one value. -/
theorem agreement (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a b v u : Val L X} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hv : Occurs M ((symbols r).deliverSlow a v)) (hu : Occurs M ((symbols r).deliverSlow b u)) : v = u := by
  obtain ⟨e,hem,hv⟩ := hv
  obtain ⟨f,hf,hu⟩ := hu
  obtain ⟨a,v,rfl,rfl⟩ := deliver_inv (hb e hem) (ofEvent_iff.mp hv).1
  obtain ⟨b,u,rfl,rfl⟩ := deliver_inv (hb f hf) (ofEvent_iff.mp hu).1
  exact outcomes_agree (safetyVM hb he) (safe_causal he) (recoveryRules hb he)
    (w := finalWorld M e.place) (PreHistory.happensBeforeEq_refl _) (safe_depth he)
    ((stripLive_correlated M _ _ _ _).mpr (hc e.place))
    (cast_decision hb he e.place hem (ofEvent_iff.mp hv).1)
    (cast_decision hb he e.place hf (ofEvent_iff.mp hu).1)

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple
