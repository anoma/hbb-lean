import ModalDistribution.LowerBound.HeterogeneousRecoveryProtocol
import ModalDistribution.LowerBound.PooledRecoveryProjection

/-!
# Concrete local actions of pooled frozen-row recovery in the canonical signature

The pooled vocabulary (tag codes over a learner pool, actions including fast delivery,
and views recording sequential participants) lives in `FrozenRecovery.Pooled`. The local
permissions and their safety are stated for learner-specific budgets.
`PooledRecoveryProtocol` specializes them to one uniform budget.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

open FrozenRecovery.Concrete (Matches signs echoRoot)

variable {P V : Type} [Nonempty P]

/-- A fixed topology-wide numbering of class tags. -/
structure Code (V : Type) where
  targets : Set V
  index : Set V → Nat
  injective : ∀ {C D}, C ⊆ targets → index C = index D → C = D

inductive Action (V : Type) (r : Nat) where
  | echo (v : V)
  | vote (a v : V) (n : Fin (r+2))
  | deliver (a v : V)
  | fast (a v : V)
  | trigger (C : Set V) (a : V)
  | seal (C : Set V)
  | echoR (C : Set V) (v : V)
  | readyR (C : Set V) (v : V)

/-- The physical code distinguishes every supported tag from all other tags.
Only learners in the finite target pool may generate votes, triggers and deliveries. -/
def Qualified {r : Nat} (code : Code V) : Action V r → Prop
  | .echo _ => True
  | .vote a _ _ | .deliver a _ | .fast a _ => a ∈ code.targets
  | .trigger C a => C ⊆ code.targets ∧ a ∈ code.targets
  | .seal C | .echoR C _ | .readyR C _ => C ⊆ code.targets

/-- All auxiliary actions use reserved ranks and argument lists of length at most one. -/
def Action.atom {r : Nat} (act : Action V r) (code : Code V) : (signature V).EventType :=
  match act with
  | .echo v => ⟨.echo,[v]⟩
  | .vote a v n => ⟨.vote n.val,[a,v]⟩
  | .deliver a v => ⟨.deliverSlow,[a,v]⟩
  | .fast a v => ⟨.deliverFast,[a,v]⟩
  | .trigger C a => ⟨.vote (r+2+4*code.index C),[a]⟩
  | .seal C => ⟨.vote (r+2+4*code.index C+1),[]⟩
  | .echoR C v => ⟨.vote (r+2+4*code.index C+2),[v]⟩
  | .readyR C v => ⟨.vote (r+2+4*code.index C+3),[v]⟩

theorem Action.atom_nonproposal {r : Nat} (act : Action V r) (code : Code V) :
    (act.atom code).sym ≠ .propose := by cases act <;> simp [Action.atom]

/-- The top level of every backward action guard reads exactly these facts. -/
structure View (P V : Type) where
  evidence : Set (World P (signature V).EventType)
  row : V → V → Prop
  sequential : P → Prop

def view (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType) :
    View P V := ⟨fun e => e ∈ h ∧ e.event ≠ †, κ p h,fun q => isSequential q h⟩

def Seen (x : View P V) (E : (signature V).EventType) : Prop :=
  ∃ e ∈ x.evidence, Matches E e

def Own (x : View P V) (p : P) (E : (signature V).EventType) : Prop :=
  ∃ e ∈ x.evidence, e.place = p ∧ Matches E e

def Cert (T : Topology (signature V) P) (x : View P V) (a : V) (E : (signature V).EventType) : Prop :=
  signs T a (fun e => e ∈ x.evidence ∧ Matches E e)

def Present (code : Code V) (H : History P (signature V).EventType) (p : P)
    {r : Nat} (a : Action V r) : Prop :=
  ∃ e ∈ H.val, e.place = p ∧ Matches (a.atom code) e


theorem Action.atom_injective {r : Nat} (code : Code V) {a b : Action V r}
    (good : Qualified code a) (h : a.atom code = b.atom code) : a = b := by
  cases a <;> cases b <;> simp only [Qualified] at good <;> simp_all [Action.atom, Fin.ext_iff]
  all_goals first | have he := EventSymbol.vote.inj h.1 | have he := EventSymbol.vote.inj h
  all_goals first | exact he | exact code.injective (by assumption) (by omega) | exact code.injective good.1 (by omega) | omega

variable {r : Nat} {code : Code V} {M : Model (signature V) P}
variable {T : Topology (signature V) P} {κ : Correlation (signature V) P}
variable {w : World P (signature V).EventType}

omit [Nonempty P] in
theorem seen_iff {p : P} {h : PreHistory P (signature V).EventType} {E : (signature V).EventType} :
    Seen (view κ p h) E ↔ ∃ t ∈ h, t.event = .some E := by
  constructor
  · rintro ⟨t,ht,he⟩; exact ⟨t,ht.1,he⟩
  · rintro ⟨t,ht,he⟩; exact ⟨t,⟨ht,by rw [he]; exact fun h => nomatch h⟩,he⟩

omit [Nonempty P] in
theorem own_iff {p q : P} {h : PreHistory P (signature V).EventType} {E : (signature V).EventType} :
    Own (view κ p h) q E ↔ ∃ t ∈ h, t.place = q ∧ t.event = .some E := by
  constructor
  · rintro ⟨t,ht,hp,he⟩; exact ⟨t,ht.1,hp,he⟩
  · rintro ⟨t,ht,hp,he⟩; exact ⟨t,⟨ht,by rw [he]; exact fun h => nomatch h⟩,hp,he⟩

omit [Nonempty P] in
theorem cert_iff_has {a : V} {E : (signature V).EventType} :
    Cert T (view κ w.place w.time) a E ↔ HasCert T a w E := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨t,htp,ht,he⟩ := h p hp
    exact ⟨t,ht.1,htp,he⟩
  · rintro ⟨Q,hQ,h⟩
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨t,ht,htp,he⟩ := h p hp
    exact ⟨t,htp,⟨ht,by rw [he]; exact fun h => nomatch h⟩,he⟩

abbrev ctx (r : Nat) (M : Model (signature V) P) (w : World P (signature V).EventType) :=
  view (corrOf (symbols r).toBase M) w.place w.time

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

open FrozenRecovery (Row Band SignedQuorum)
open FrozenRecovery.Concrete (Matches signs echoRoot safeSymbols safeModel)
export ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled (Action View view Seen Own Cert Present Qualified restrictCorr restrictModel restrictModel_envBudget restrictModel_corr restrictModel_thyLive)
open FrozenRecovery.Pooled (Action)

/-- Finite tag numbering together with the exact learner-specific budgets. -/
structure Code (V : Type) extends FrozenRecovery.Pooled.Code V where
  budget : V → Nat

instance : Coe (Code V) (FrozenRecovery.Pooled.Code V) := ⟨Code.toCode⟩

def Code.rank (code : Code V) (a : V) : Nat := code.budget a - 1

def budgetSymbols (code : Code V) (r : Nat) : ThyHBB4C.ProtocolSignature (signature V) :=
  { symbols r with depthBound := code.budget }

def Support (T : Topology (signature V) P) (rank : V → Nat) (s : Band) (a v : V)
    (e : World P (signature V).EventType) : Prop :=
  match s with
  | .direct => Matches ⟨.vote (rank a),[a,v]⟩ e ∧ echoRoot T a v e
  | .high => Matches ⟨.vote (rank a+1),[a,v]⟩ e

def reportValue (T : Topology (signature V) P) (rank : V → Nat) (C : Set V)
    (R : Set (World P (signature V).EventType)) (s : Band) (v : V) : Prop :=
  ∃ t ∈ R, ∃ e, e ≪ t ∧ e.place = t.place ∧ ∃ a ∈ C, Support T rank s a v e

def handoff (code : Code V) (T : Topology (signature V) P) (r : Nat) (x : View P V)
    (C : Set V) (v : V) : Prop :=
  ∃ R : Set (World P (signature V).EventType),
    (∀ t ∈ R, t ∈ x.evidence ∧ Matches ((Action.seal C : Action V r).atom code) t) ∧
    (∃ k ∈ C, signs T k R) ∧
    (reportValue T code.rank C R .high v ∨
      ((∀ u, ¬ reportValue T code.rank C R .high u) ∧ reportValue T code.rank C R .direct v))

def votePermission (code : Code V) (T : Topology (signature V) P) (r : Nat) (p : P)
    (x : View P V) (a v : V) (n : Nat) : Prop :=
  (match n with
   | 0 => Cert T x a ⟨.echo,[v]⟩ ∨ ∃ b m, x.row a b ∧ Seen x ⟨.vote m,[b,v]⟩
   | m+1 => Cert T x a ⟨.vote m,[a,v]⟩) ∧
  (∀ b u, Own x p ⟨.vote n,[b,u]⟩ → x.row a b → u ≠ v →
    ∃ c m, n < m ∧ x.row a c ∧ Seen x ⟨.vote m,[c,v]⟩) ∧
  ∀ C, a ∈ C → Own x p ((Action.seal C : Action V r).atom code) →
    n ≠ code.rank a+1 ∧ (n = code.rank a → ¬ Cert T x a ⟨.echo,[v]⟩)

def Permitted (code : Code V) (T : Topology (signature V) P) {r : Nat} (p : P)
    (x : View P V) (act : Action V r) : Prop :=
  match act with
  | .echo v =>
      Seen x ⟨.propose,[v]⟩ ∧ ∀ u, Own x p ⟨.echo,[u]⟩ → v = u
  | .vote a v n => votePermission code T r p x a v n.val
  | .trigger C a =>
      C = x.row a ∧ ∃ i j v u n k, i ∈ C ∧ j ∈ C ∧ v ≠ u ∧ code.rank a ≤ n ∧ code.rank a ≤ k ∧
        Seen x ⟨.vote n,[i,v]⟩ ∧ Seen x ⟨.vote k,[j,u]⟩
  | .seal C => ∃ a, Seen x ((Action.trigger C a : Action V r).atom code)
  | .echoR C v =>
      handoff code T r x C v ∧ ∀ u, Own x p ((Action.echoR C u : Action V r).atom code) → v = u
  | .readyR C v =>
      (∃ k ∈ C, Cert T x k ((Action.echoR C v : Action V r).atom code)) ∨
      Seen x ((Action.readyR C v : Action V r).atom code)
  | .fast _ v => ∀ q, x.sequential q → Own x q ⟨.echo,[v]⟩
  | .deliver a v =>
      (∃ d, signs T a (fun e => e ∈ x.evidence ∧ Support T code.rank d a v e)) ∨
      ∃ C, a ∈ C ∧ (∃ b, Seen x ((Action.trigger C b : Action V r).atom code)) ∧
        ∃ k ∈ C, Cert T x k ((Action.readyR C v : Action V r).atom code)

def Enabled (code : Code V) (T : Topology (signature V) P) {r : Nat} (p : P)
    (x : View P V) (act : Action V r) : Prop :=
  Permitted code T p x act ∧
  match act with
  | .echo _ => ∀ v, ¬ Own x p ⟨.echo,[v]⟩
  | .echoR C _ => ∀ v, ¬ Own x p ((Action.echoR C v : Action V r).atom code)
  | _ => True

def Allowed (code : Code V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (w : World P (signature V).EventType) : Prop :=
  w.event = † ∨ (∃ v, w.event = .some ⟨.propose,[v]⟩) ∨
    ∃ act : Action V r, Matches (act.atom code) w ∧ Qualified code act ∧ Permitted code T w.place (view κ w.place w.time) act

def Executions (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  ∀ w ∈ M.history.val, Allowed code M.learner (corrOf (symbols r).toBase M) r w

def Fair (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  (M ⊨ᵀ ThyLive (symbols r).liveSymb) ∧
    ∀ p, IsLive (symbols r).toBase M p M.history.val →
      ∃ t, OwnVoteRecovery.Terminal M p t ∧ ∀ a : Action V r,
        Qualified code a → Enabled code M.learner p (view (corrOf (symbols r).toBase M) p t.time) a →
          Present code M.history p a


variable {r : Nat} {code : Code V} {M : Model (signature V) P}
variable {T : Topology (signature V) P} {κ : Correlation (signature V) P}
variable {w : World P (signature V).EventType}

omit [Nonempty P] in
theorem permitted_of_matches (hb : Allowed code T κ r w) {a : Action V r}
    (hE : Matches (a.atom code) w) : Permitted code T w.place (view κ w.place w.time) a := by
  rcases hb with h | ⟨v,h⟩ | ⟨b,h,hq,hp⟩
  · exact nomatch h.symm.trans hE
  · exact (a.atom_nonproposal code (congrArg Signature.Event.sym
      (MaybeEvent.some.inj (hE.symm.trans h)))).elim
  · exact FrozenRecovery.Pooled.Action.atom_injective code.toCode hq (MaybeEvent.some.inj (h.symm.trans hE)) ▸ hp

omit [Nonempty P] in
theorem qualified_of_matches (hb : Allowed code T κ r w) {a : Action V r}
    (hE : Matches (a.atom code) w) : Qualified code a := by
  rcases hb with h | ⟨v,h⟩ | ⟨b,h,hq,hp⟩
  · exact nomatch h.symm.trans hE
  · exact (a.atom_nonproposal code (congrArg Signature.Event.sym
      (MaybeEvent.some.inj (hE.symm.trans h)))).elim
  · exact FrozenRecovery.Pooled.Action.atom_injective code.toCode hq (MaybeEvent.some.inj (h.symm.trans hE)) ▸ hq

omit [Nonempty P] in
theorem vote_permission_of_matches (hb : Allowed code T κ r w) {n : Nat} {a v : V}
    (hE : Matches ⟨.vote n,[a,v]⟩ w) : votePermission code T r w.place (view κ w.place w.time) a v n := by
  rcases hb with h | ⟨u,h⟩ | ⟨act,h,_,hp⟩
  · exact nomatch h.symm.trans hE
  · exact nomatch MaybeEvent.some.inj (h.symm.trans hE)
  · have eq := MaybeEvent.some.inj (h.symm.trans hE)
    cases act <;> simp [FrozenRecovery.Pooled.Action.atom] at eq
    rename_i l u m
    rcases eq with ⟨hm,rfl,rfl⟩
    exact EventSymbol.vote.inj hm ▸ hp

export ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled (seen_iff own_iff cert_iff_has)

/-- Actual normal votes satisfy the original local rules under an auxiliary
vocabulary whose two delivery symbols are absent from this particular history. -/
theorem auxiliary_backward (hb : Executions code r M) :
    BackwardRules M (CertificateSafety.safetySymbols r M) := by
  apply Stable.Construction.backward_of_local
  intro w hw
  have hb' := hb w hw
  constructor
  · intro v hv
    have hp := permitted_of_matches hb' (a := .echo v) hv
    exact seen_iff.mp hp.1
  · intro l v hv
    have hp := vote_permission_of_matches hb' (n := 0) hv
    rcases hp.1 with h | ⟨s,m,hs,h⟩
    · exact Or.inl (cert_iff_has.mp h)
    · exact Or.inr ⟨s,m,hs,seen_iff.mp h⟩
  · intro l v n hv
    have hp := vote_permission_of_matches hb' (n := n+1) hv
    exact cert_iff_has.mp hp.1
  · intro l v hv
    exact (CertificateSafety.unusedRank_absent M (Nat.le_refl _) hw [l,v] hv).elim
  · intro l v hv
    exact (CertificateSafety.unusedRank_absent M (Nat.le_succ _) hw [l,v] hv).elim
  · intro v u hv hu
    have hp := permitted_of_matches hb' (a := .echo v) hv
    exact hp.2 u (own_iff.mpr hu)
  · intro l b v u n hv hu hc hne
    have hp := vote_permission_of_matches hb' hv
    obtain ⟨c,m,hm,hl,hs⟩ := hp.2.1 b u (own_iff.mpr hu) hc hne
    exact ⟨c,m,hm,hl,seen_iff.mp hs⟩

export ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled (ctx)

theorem safetyVM (hb : Executions code r M) (he : Env (budgetSymbols code r) M) :
    ProtocolVM (safeModel r M) (safeSymbols r M) := by
  have hd : DistinctSymbols (safeSymbols r M) := by
    constructor <;> intros <;> simp [FrozenRecovery.Concrete.safeSymbols,CertificateSafety.safetySymbols,symbols]
  apply Stable.safety_model hd (auxiliary_backward hb)
  exact ⟨⟨fun _ => Nat.le_refl _,he.1.correlationSeq,he.1.correlationSymm,he.1.correlationTrans,
    he.1.correlationPast⟩,he.2⟩


private theorem safe_event (E : (signature V).EventType) (he : w ∈ M.history.val) :
    (⟪w⟫ ⊨[safeModel r M] Formula.ofEvent E) ↔ Matches E w :=
  ⟨fun h => (ofEvent_iff.mp h).1, fun h => ofEvent_iff.mpr ⟨h,he⟩⟩

theorem support_iff {d : Band} {a v : V} (he : w ∈ M.history.val) :
    Supports (safeModel r M) (safeSymbols r M) code.rank d w a v ↔ Support M.learner code.rank d a v w := by
  cases d with
  | high => exact safe_event _ he
  | direct =>
    have hc : (⟪w⟫ ⊨[safeModel r M] (safeSymbols r M).echoCertificate a v) ↔
        echoRoot M.learner a v w := by
      change (⟪w⟫ ⊨[safeModel r M] □ᶠ↓[[a]] (Formula.ofEvent ⟨.echo,[v]⟩)) ↔ _
      rw [cert_iff (M := safeModel r M) (M.time_le_of_mem he)]
      constructor <;> rintro ⟨Q,hQ,h⟩ <;> refine ⟨Q,hQ,fun p hp => ?_⟩
      · obtain ⟨t,ht,hp,he⟩ := h p hp; exact ⟨t,hp,ht,he⟩
      · obtain ⟨t,hp,ht,he⟩ := h p hp; exact ⟨t,ht,hp,he⟩
    exact and_congr (safe_event _ he) hc

theorem support_actual {d : Band} {a v : V}
    (h : Supports (safeModel r M) (safeSymbols r M) code.rank d w a v) : w ∈ M.history.val := by
  cases d with
  | high => exact (ofEvent_iff.mp h).2
  | direct => exact (ofEvent_iff.mp h.1).2

theorem cast_trigger (hb : Executions code r M) {C : Set V} {a : V}
    (hw : w ∈ M.history.val) (hE : Matches ((Action.trigger C a : Action V r).atom code) w) :
    Trigger (safeModel r M) (safeSymbols r M) code.rank w a C := by
  obtain ⟨hC,i,j,v,u,n,k,hi,hj,hn,hnr,hkr,hv,hu⟩ := permitted_of_matches (hb w hw) hE
  obtain ⟨e,he,heE⟩ := seen_iff.mp hv
  obtain ⟨f,hf,hfE⟩ := seen_iff.mp hu
  refine ⟨?_,i,j,v,u,n,k,hi,hj,hn,hnr,hkr,⟨e,he,(safe_event _ (M.history.time_subset hw e he)).mpr heE⟩,
    f,hf,(safe_event _ (M.history.time_subset hw f hf)).mpr hfE⟩
  exact hC.trans (funext fun x => propext (stripLive_correlated M (safeSymbols r M).correlationSymb w a x).symm)

theorem raw_cert (hw : w.time ⪯ M.history.val) {d : Band} {a v : V} :
    DecisionCert (safeModel r M) (safeSymbols r M) code.rank d w a v ↔
      signs M.learner a (fun e => e ≪ w ∧ Support M.learner code.rank d a v e) := by
  constructor <;> rintro ⟨Q,hQ,h⟩ <;> refine ⟨Q,hQ,fun p hp => ?_⟩
  · obtain ⟨e,he,hp,hs⟩ := h p hp
    exact ⟨e,hp,he,(support_iff (past_mem hw he)).mp hs⟩
  · obtain ⟨e,hp,he,hs⟩ := h p hp
    exact ⟨e,he,hp,(support_iff (past_mem hw he)).mpr hs⟩

theorem raw_signed (hw : w.time ⪯ M.history.val) {k : V} (E : (signature V).EventType) :
    SignedQuorum (safeModel r M) w k (fun t => t ∈ M.history.val ∧ Matches E t) ↔
      Cert M.learner (ctx r M w) k E := by
  constructor <;> rintro ⟨Q,hQ,h⟩ <;> refine ⟨Q,hQ,fun p hp => ?_⟩
  · obtain ⟨t,ht,htp,_,hE⟩ := h p hp
    exact ⟨t,htp,⟨ht,fun hn => nomatch hn.symm.trans hE⟩,hE⟩
  · obtain ⟨t,htp,ht,hE⟩ := h p hp
    exact ⟨t,ht.1,htp,past_mem hw ht.1,hE⟩

private theorem normal_after_seal {e t : World P (signature V).EventType} {C : Set V}
    (hb : Executions code r M) (he : e ∈ M.history.val) (ht : t ≪ e) (hp : t.place = e.place)
    (hseal : Matches ((Action.seal C : Action V r).atom code) t)
    {a v : V} (ha : a ∈ C) (s : Band) (hs : Support M.learner code.rank s a v e) : False := by
  have hown : Own (ctx r M e) e.place ((Action.seal C : Action V r).atom code) :=
    own_iff.mpr ⟨t,ht,hp,hseal⟩
  cases s with
  | high => exact ((vote_permission_of_matches (hb e he) hs).2.2 C ha hown).1 rfl
  | direct =>
    have hn := ((vote_permission_of_matches (hb e he) hs.1).2.2 C ha hown).2 rfl
    apply hn
    obtain ⟨Q,hQ,h⟩ := hs.2
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨f,hfp,hf,hE⟩ := h p hp
    exact ⟨f,hfp,⟨hf,fun hn => nomatch hn.symm.trans hE⟩,hE⟩

def Seals (code : Code V) (r : Nat) (w : World P (signature V).EventType) (C : Set V)
    (R : Set (World P (signature V).EventType)) : Prop :=
  ∀ t ∈ R, t ≪ w ∧ Matches ((Action.seal C : Action V r).atom code) t

theorem cast_handoff (hb : Executions code r M) {C : Set V} {R : Set (World P (signature V).EventType)}
    (hs : Seals code r w C R) (hq : ∃ k ∈ C, signs M.learner k R) :
    Handoff (safeModel r M) (safeSymbols r M) code.rank w C R := by
  refine ⟨?_, fun t ht => (hs t ht).1, ?_, ?_⟩
  · obtain ⟨k,hk,Q,hQ,h⟩ := hq
    refine ⟨k,hk,Q,hQ,fun p hp => ?_⟩
    obtain ⟨t,htp,ht⟩ := h p hp
    exact ⟨t,ht,htp⟩
  · intro t ht a _ v d hv
    have h := (support_iff (support_actual hv)).mp hv
    have hseal := (hs t ht).2
    cases d with
    | high => exact nomatch (congrArg Signature.Event.args (MaybeEvent.some.inj (hseal.symm.trans h)))
    | direct => exact nomatch (congrArg Signature.Event.args (MaybeEvent.some.inj (hseal.symm.trans h.1)))
  · intro t ht e hte hp a ha v d hv
    exact normal_after_seal hb (support_actual hv) hte hp (hs t ht).2 ha d
      ((support_iff (support_actual hv)).mp hv)

theorem cast_report {C : Set V} {R : Set (World P (signature V).EventType)}
    (hw : w.time ⪯ M.history.val) (hs : Seals code r w C R) {d : Band} {v : V} :
    Reported (safeModel r M) (safeSymbols r M) code.rank C R d v ↔ reportValue M.learner code.rank C R d v := by
  constructor <;> rintro ⟨t,ht,e,het,hp,a,ha,hv⟩ <;> refine ⟨t,ht,e,het,hp,a,ha,?_⟩
  · exact (support_iff (support_actual hv)).mp hv
  · exact (support_iff (past_mem hw (accessible_trans hw het (hs t ht).1))).mpr hv

private theorem cast_nomination {C : Set V} {R : Set (World P (signature V).EventType)}
    (hw : w.time ⪯ M.history.val) (hs : Seals code r w C R) {v : V} :
    Nominates (safeModel r M) (safeSymbols r M) code.rank C R v ↔
      (reportValue M.learner code.rank C R .high v ∨
        ((∀ u, ¬ reportValue M.learner code.rank C R .high u) ∧ reportValue M.learner code.rank C R .direct v)) := by
  unfold Nominates
  simp only [cast_report hw hs]
  rfl

/-- Interpret actual recovery labels without erasing or changing any stored histories. -/
noncomputable def recoveryRules (hb : Executions code r M) :
    RecoveryRules (safeModel r M) (safeSymbols r M) code.rank where
  echo C v e := e ∈ M.history.val ∧ Matches ((Action.echoR C v : Action V r).atom code) e
  ready C v e := e ∈ M.history.val ∧ Matches ((Action.readyR C v : Action V r).atom code) e
  echoSame := by
    intro C v u e hv hu
    have hh := FrozenRecovery.Pooled.Action.atom_injective code.toCode (qualified_of_matches (hb e hv.1) hv.2) (MaybeEvent.some.inj (hv.2.symm.trans hu.2))
    exact (Action.echoR.inj hh).2
  echoNE := by
    intro C v u e f hef hp hv hu
    have hh := permitted_of_matches (hb f hu.1) hu.2
    exact (hh.2 v (own_iff.mpr ⟨e,hef,hp,hv.2⟩)).symm
  echoReport := by
    intro C v e he hv
    obtain ⟨R,hs,hq,hc⟩ := (permitted_of_matches (hb e he) hv.2).1
    have hh : Seals code r e C R := fun t ht => ⟨(hs t ht).1.1,(hs t ht).2⟩
    exact ⟨R,cast_handoff hb hh hq,(cast_nomination (M.time_le_of_mem he) hh).mpr hc⟩
  readyPast := by
    intro C v e he hv
    rcases permitted_of_matches (hb e he) hv.2 with ⟨k,hk,hq⟩ | hs
    · exact Or.inl ⟨k,hk,(raw_signed (M.time_le_of_mem he) _).mpr hq⟩
    · obtain ⟨f,hf,hE⟩ := seen_iff.mp hs
      exact Or.inr ⟨f,hf,M.history.time_subset he f hf,hE⟩


theorem safe_depth (he : Env (budgetSymbols code r) M) (a : V) :
    maxDepth (safeModel r M) (Correlated (safeModel r M) (safeSymbols r M).correlationSymb) a ≤ code.rank a+1 := by
  rw [stripLive_maxDepth]
  have hd := he.1.depthBound_dominates a
  change maxDepth M (Correlated M (safeSymbols r M).correlationSymb) a ≤ code.budget a at hd
  unfold Code.rank
  omega

theorem safe_causal (he : Env (budgetSymbols code r) M) :
    CausalMonotonicity (safeModel r M) (safeSymbols r M) :=
  by
    intro w hw a b hab t ht
    exact (stripLive_correlated M _ t _ _).mpr
      (he.2 hw ((stripLive_correlated M _ _ _ _).mp hab) ht)

theorem final_class (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {t : World P (signature V).EventType} (ht : t ∈ M.history.val)
    {C : Set V} {a : V} (htr : Matches ((Action.trigger C a : Action V r).atom code) t)
    (p : P) {k : V} (hk : k ∈ C) :
    Row (safeModel r M) (safeSymbols r M) (finalWorld M p) k = C :=
  frozen_class (safetyVM hb he) (safe_causal he) (safe_depth he) (t := finalWorld M p) (M.time_le_of_mem ht)
    (PreHistory.happensBeforeEq_refl _) ht (cast_trigger hb ht htr) hk

theorem final_pair (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {C : Set V} (htr : ∃ t ∈ M.history.val, ∃ a, Matches ((Action.trigger C a : Action V r).atom code) t)
    (p : P) : ∀ i ∈ C, ∀ j ∈ C, Row (safeModel r M) (safeSymbols r M) (finalWorld M p) i j := by
  obtain ⟨t,ht,a,ha⟩ := htr
  intro i hi j hj
  rw [final_class hb he ht ha p hi]
  exact hj

def GlobalCert (M : Model (signature V) P) (code : Code V) (d : Band) (a v : V) : Prop :=
  signs M.learner a (fun e => e ∈ M.history.val ∧ Support M.learner code.rank d a v e)

theorem echoR_agrees_decided (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {C : Set V} {a v u : V} (ha : a ∈ C) {d : Band} (hc : GlobalCert M code d a v)
    (htr : ∃ t ∈ M.history.val, ∃ l, Matches ((Action.trigger C l : Action V r).atom code) t)
    (hw : w ∈ M.history.val) (hE : Matches ((Action.echoR C u : Action V r).atom code) w) :
    u = v := by
  let f := finalWorld M w.place
  have hf : f.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hec : (recoveryRules hb).echo C u w := ⟨hw,hE⟩
  obtain ⟨R,hh,hn⟩ := (recoveryRules hb).echoReport hw hec
  have hh' : Handoff (safeModel r M) (safeSymbols r M) code.rank f C R :=
    { hh with observed := fun t ht => M.history.time_subset hw t (hh.observed t ht) }
  exact (handoff_iff_decided (safetyVM hb he) hf (fun i _ => safe_depth he i)
    (final_pair hb he htr w.place) hh' ha ((raw_cert hf).mpr hc)).mp hn

/-- Every live target which sees a seal quorum can nominate the value of the
normal source even when the deciding participant is silent. -/
theorem handoff_decided (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {C : Set V} {a k v : V} (ha : a ∈ C) (hk : k ∈ C) {d : Band}
    (hc : GlobalCert M code d a v)
    (htr : ∃ t ∈ M.history.val, ∃ l, Matches ((Action.trigger C l : Action V r).atom code) t)
    (hw : w ∈ M.history.val) (hs : Cert M.learner (ctx r M w) k ((Action.seal C : Action V r).atom code)) :
    handoff code M.learner r (ctx r M w) C v := by
  let R := fun t : World P (signature V).EventType =>
    t ∈ (ctx r M w).evidence ∧ Matches ((Action.seal C : Action V r).atom code) t
  have hq : ∃ k ∈ C, signs M.learner k R := ⟨k,hk,hs⟩
  let f := finalWorld M w.place
  have hf : f.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hR : Seals code r f C R := fun t ht => ⟨M.history.time_subset hw t ht.1.1,ht.2⟩
  have hn := (handoff_iff_decided (safetyVM hb he) hf (fun i _ => safe_depth he i)
    (final_pair hb he htr w.place) (cast_handoff hb hR hq) ha ((raw_cert hf).mpr hc)).mpr rfl
  exact ⟨R,fun _ ht => ht,hq,(cast_nomination hf hR).mp hn⟩

/-- An observed recovery ready carries an actual trigger for its exact class tag. -/
theorem ready_trigger (hb : Executions code r M) {C : Set V} {v : V}
    (hw : w.time ⪯ M.history.val)
    (hr : Seen (ctx r M w) ((Action.readyR C v : Action V r).atom code)) :
    ∃ a, Seen (ctx r M w) ((Action.trigger C a : Action V r).atom code) := by
  obtain ⟨t,ht,hE⟩ := seen_iff.mp hr
  have hready : ∃ e, e ≪ w ∧ (recoveryRules hb).ready C v e := ⟨t,ht,past_mem hw ht,hE⟩
  obtain ⟨_,_,Q,hQ,hecho⟩ := ready_origin (recoveryRules hb) hw hready
  obtain ⟨q,hq,_⟩ := (M.learner _).pairwiseInter hQ hQ
  obtain ⟨e,he,_,heM,hE⟩ := hecho q hq
  obtain ⟨R,hs,⟨k,_,T,hT,h⟩,_⟩ := (permitted_of_matches (hb e heM) hE).1
  obtain ⟨p,hp,_⟩ := (M.learner k).pairwiseInter hT hT
  obtain ⟨s,_,hsR⟩ := h p hp
  obtain ⟨hsM,hsE⟩ := hs s hsR
  have hsw := accessible_trans hw hsM.1 he
  obtain ⟨a,ha⟩ := permitted_of_matches (hb s (past_mem hw hsw)) hsE
  obtain ⟨g,hg,hgE⟩ := seen_iff.mp ha
  exact ⟨a,seen_iff.mpr ⟨g,accessible_trans hw hg hsw,hgE⟩⟩

private theorem cast_decision (hb : Executions code r M) {a v : V} (p : P)
    (hw : w ∈ M.history.val) (hE : Matches ((Action.deliver a v : Action V r).atom code) w) :
    Outcome (safeModel r M) (safeSymbols r M) code.rank (recoveryRules hb) (finalWorld M p) a v := by
  let f := finalWorld M p
  have hf : f.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  rcases permitted_of_matches (hb w hw) hE with ⟨d,Q,hQ,h⟩ | ⟨C,ha,⟨b,ht⟩,k,hk,hq⟩
  · apply Or.inl
    refine ⟨d,(raw_cert hf).mpr ⟨Q,hQ,fun q hq => ?_⟩⟩
    obtain ⟨e,hep,he,hs⟩ := h q hq
    exact ⟨e,hep,M.history.time_subset hw e he.1,hs⟩
  · obtain ⟨t,ht,htE⟩ := seen_iff.mp ht
    have htM := M.history.time_subset hw t ht
    refine Or.inr ⟨C,ha,⟨t,htM,b,cast_trigger hb htM htE⟩,k,hk,?_⟩
    obtain ⟨Q,hQ,h⟩ := hq
    refine ⟨Q,hQ,fun q hq => ?_⟩
    obtain ⟨e,hep,he,hs⟩ := h q hq
    have heM := M.history.time_subset hw e he.1
    exact ⟨e,heM,hep,heM,hs⟩

/-- Agreement for the concrete external delivery symbol and all three permissions. -/
theorem agreement (hb : Executions code r M) (he : Env (budgetSymbols code r) M)
    {a b v u : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hv : Occurs M ((symbols r).deliverSlow a v)) (hu : Occurs M ((symbols r).deliverSlow b u)) : v = u := by
  obtain ⟨e,hem,hv⟩ := hv
  obtain ⟨f,hf,hu⟩ := hu
  exact outcomes_agree (safetyVM hb he) (safe_causal he) (recoveryRules hb)
    (w := finalWorld M e.place) (PreHistory.happensBeforeEq_refl _) (safe_depth he)
    ((stripLive_correlated M _ _ a b).mpr (hc e.place))
    (cast_decision hb e.place hem (ofEvent_iff.mp hv).1) (cast_decision hb e.place hf (ofEvent_iff.mp hu).1)

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled
