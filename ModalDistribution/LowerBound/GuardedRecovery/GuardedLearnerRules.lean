import ModalDistribution.LowerBound.GuardedRecovery.LearnerEchoProvenance
import ModalDistribution.LowerBound.SeedCompiler.SeedClassScopedParameters
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryActions
import ModalDistribution.LowerBound.TopologyOptimum.HubFastProtocol
import ModalDistribution.LowerBound.SeedCompiler.SeedFamilySafety

/-! # Guarded learner-indexed recovery rules

One rule set serves every guarded learner protocol. The seed is a hereditary
family of worlds, and every seed world remains permitted. Learner echoes and
normal votes check a history-dependent guard. New slow deliveries check seed
safety. Frozen recovery uses the original ranked handoff discipline, and its
class labels must use a supported row. Every new nonproposal action has a
nonempty strict past.

The flag `Config.fast` states whether the protocol also has public echoes and
fast deliveries. With the flag off, the original echo label is ignored by the
rules and both actions are never permitted.
-/

namespace ModalDistribution.LowerBound.GuardedLearner

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (View view Matches signs Seen Own Cert)
open SeedFamilySafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Hist (P V : Type) := History P (signature V).EventType

structure Config (P V : Type) [Nonempty P] where
  seed : SeedFamily P V
  topology : Topology (signature V) P
  correlation : Correlation (signature V) P
  budget : V → Nat
  learners : Set V
  rows : Set (Set V)
  index : Set V → Nat
  injective : ∀ {C D}, C ∈ rows → index C = index D → C = D
  tag : Nat
  ceiling : Nat
  guarded : History P (signature V).EventType → V → V → Prop
  fast : Bool

def Config.rank (cfg : Config P V) (a : V) : Nat := cfg.budget a - 1

def Config.symbols (cfg : Config P V) : ThyHBB4C.ProtocolSignature (signature V) :=
  { BudgetDepth.Rounds.symbols 0 with depthBound := cfg.budget }

inductive Action (V : Type) (r : Nat) where
  | echo (a v : V)
  | publicEcho (v : V)
  | fast (a v : V)
  | vote (a v : V) (n : Fin (r+2))
  | deliver (a v : V)
  | trigger (C : Set V) (a : V)
  | seal (C : Set V)
  | echoR (C : Set V) (v : V)
  | readyR (C : Set V) (v : V)

def echoAtom (a v : V) : (signature V).EventType := ⟨.echo,[a,v]⟩

def Action.atom {r : Nat} (act : Action V r) (index : Set V → Nat) (tag : Nat) :
    (signature V).EventType :=
  match act with
  | .echo a v => echoAtom a v
  | .publicEcho v => ⟨.echo,[v]⟩
  | .fast a v => ⟨.deliverFast,[a,v]⟩
  | .vote a v n => ⟨.vote n.val,[a,v]⟩
  | .deliver a v => ⟨.deliverSlow,[a,v]⟩
  | .trigger C a => ⟨.vote (tag+4*index C),[a]⟩
  | .seal C => ⟨.vote (tag+4*index C+1),[]⟩
  | .echoR C v => ⟨.vote (tag+4*index C+2),[v]⟩
  | .readyR C v => ⟨.vote (tag+4*index C+3),[v]⟩

/-- The actions that a seed world never carries. Public echoes count only
when the protocol has them. -/
def Action.auxiliary {r : Nat} (fast : Bool) : Action V r → Prop
  | .deliver _ _ | .fast _ _ => False
  | .publicEcho _ => fast = true
  | _ => True

/-- Recovery actions name a supported row. -/
def Action.Qualified {r : Nat} (rows : Set (Set V)) : Action V r → Prop
  | .trigger C _ | .seal C | .echoR C _ | .readyR C _ => C ∈ rows
  | _ => True

theorem Action.atom_nonproposal {r : Nat} (act : Action V r) (index : Set V → Nat) (tag : Nat) :
    (act.atom index tag).sym ≠ .propose := by
  cases act <;> simp [Action.atom,echoAtom]

/-- One qualified source action suffices: no unsupported action can alias
its row label. -/
theorem Action.atom_injective {r : Nat} (cfg : Config P V)
    {a b : Action V r} (qualified : a.Qualified cfg.rows)
    (same : a.atom cfg.index cfg.tag = b.atom cfg.index cfg.tag) : a = b := by
  cases a <;> cases b <;> simp only [Action.Qualified] at qualified
    <;> simp_all [Action.atom,echoAtom,Fin.ext_iff]
  all_goals first
    | have he := BudgetDepth.Rounds.EventSymbol.vote.inj same.1
    | have he := BudgetDepth.Rounds.EventSymbol.vote.inj same
  all_goals first | exact he | exact cfg.injective qualified (by omega) | omega

def Input (H : PreHistory P (signature V).EventType) (v : V) : Prop :=
  PaddedEcho.Proposed H v ∨
    ∃ x y : V, x ≠ y ∧ PaddedEcho.Proposed H x ∧ PaddedEcho.Proposed H y

/-- A private learner echo, or an original public echo when the protocol has
public echoes. -/
def EchoLabel (cfg : Config P V) (a v : V) (e : World P (signature V).EventType) : Prop :=
  Matches (echoAtom a v) e ∨ (cfg.fast = true ∧ Matches ⟨.echo,[v]⟩ e)

def EchoCert (cfg : Config P V) (x : View P V) (a v : V) : Prop :=
  signs cfg.topology a (fun e => e ∈ x.evidence ∧ EchoLabel cfg a v e)

def EchoRoot (cfg : Config P V) (a v : V) (w : World P (signature V).EventType) : Prop :=
  signs cfg.topology a (fun e => e ≪ w ∧ EchoLabel cfg a v e)

/-- Without public echoes, a root certificate uses private echoes only. -/
theorem echoLabel_slow {cfg : Config P V} (slow : cfg.fast = false) {a v : V}
    {e : World P (signature V).EventType} : EchoLabel cfg a v e ↔ Matches (echoAtom a v) e := by
  simp [EchoLabel,slow]

theorem echoCert_slow {cfg : Config P V} (slow : cfg.fast = false) {x : View P V} {a v : V} :
    EchoCert cfg x a v ↔ Cert cfg.topology x a (echoAtom a v) := by
  simp only [EchoCert,Cert,echoLabel_slow slow]

theorem echoRoot_slow {cfg : Config P V} (slow : cfg.fast = false) {a v : V}
    {w : World P (signature V).EventType} :
    EchoRoot cfg a v w ↔ HBB4.HasCert cfg.topology a w (echoAtom a v) := by
  simp only [EchoRoot,echoLabel_slow slow]
  constructor
  · rintro ⟨Q,quorum,members⟩
    refine ⟨Q,quorum,fun q hq => ?_⟩
    obtain ⟨e,author,before,label⟩ := members q hq
    exact ⟨e,before,author,label⟩
  · rintro ⟨Q,quorum,members⟩
    refine ⟨Q,quorum,fun q hq => ?_⟩
    obtain ⟨e,before,author,label⟩ := members q hq
    exact ⟨e,author,before,label⟩

def Support (cfg : Config P V) (s : HBB4.FrozenRecovery.Band) (a v : V)
    (w : World P (signature V).EventType) : Prop :=
  match s with
  | .direct => Matches ⟨.vote (cfg.rank a),[a,v]⟩ w ∧ EchoRoot cfg a v w
  | .high => Matches ⟨.vote (cfg.rank a+1),[a,v]⟩ w

def Reported (cfg : Config P V) (C : Set V)
    (reports : Set (World P (signature V).EventType)) (s : HBB4.FrozenRecovery.Band) (v : V) : Prop :=
  ∃ t ∈ reports, ∃ e, e ≪ t ∧ e.place = t.place ∧ ∃ a ∈ C, Support cfg s a v e

def Handoff (cfg : Config P V) (x : View P V) (C : Set V) (v : V) : Prop :=
  ∃ reports : Set (World P (signature V).EventType),
    (∀ t ∈ reports, t ∈ x.evidence ∧
      Matches ((Action.seal C : Action V cfg.ceiling).atom cfg.index cfg.tag) t) ∧
    (∃ a ∈ C, signs cfg.topology a reports) ∧
    (Reported cfg C reports .high v ∨
      ((∀ u, ¬ Reported cfg C reports .high u) ∧ Reported cfg C reports .direct v))

def VotePermission (cfg : Config P V) (p : P) (x : View P V) (a v : V) (n : Nat) : Prop :=
  (match n with
   | 0 => EchoCert cfg x a v ∨
       ∃ b m, x.row a b ∧ Seen x ⟨.vote m,[b,v]⟩
   | m+1 => Cert cfg.topology x a ⟨.vote m,[a,v]⟩) ∧
  (∀ b u, Own x p ⟨.vote n,[b,u]⟩ → x.row a b → u ≠ v →
    ∃ c m, n < m ∧ x.row a c ∧ Seen x ⟨.vote m,[c,v]⟩) ∧
  ∀ C, a ∈ C → Own x p ((Action.seal C : Action V cfg.ceiling).atom cfg.index cfg.tag) →
    n ≠ cfg.rank a+1 ∧ (n = cfg.rank a → ¬ EchoCert cfg x a v)

def Permitted (cfg : Config P V) (p : P) (H : History P (signature V).EventType)
    (act : Action V cfg.ceiling) : Prop :=
  let x := view cfg.correlation p H.val
  match act with
  | .echo a v => a ∈ cfg.learners ∧ Input H.val v ∧ cfg.guarded H a v ∧
      (∀ b u, Own x p (echoAtom b u) → x.row a b → v = u) ∧
      (cfg.fast = true → ∀ u, Own x p ⟨.echo,[u]⟩ → v = u)
  | .publicEcho v => cfg.fast = true ∧ Input H.val v ∧ (∀ a ∈ cfg.learners, cfg.guarded H a v) ∧
      (∀ b u, Own x p (echoAtom b u) → v = u) ∧
      ∀ u, Own x p ⟨.echo,[u]⟩ → v = u
  | .fast a v => cfg.fast = true ∧ a ∈ cfg.learners ∧ HubFast.CanFast H.val v
  | .vote a v n => a ∈ cfg.learners ∧ cfg.guarded H a v ∧ VotePermission cfg p x a v n.val
  | .trigger C a =>
      C = x.row a ∧ ∃ i j v u n k, i ∈ C ∧ j ∈ C ∧ v ≠ u ∧ cfg.rank a ≤ n ∧ cfg.rank a ≤ k ∧
        Seen x ⟨.vote n,[i,v]⟩ ∧ Seen x ⟨.vote k,[j,u]⟩
  | .seal C => ∃ a, Seen x ((Action.trigger C a : Action V cfg.ceiling).atom cfg.index cfg.tag)
  | .echoR C v => Handoff cfg x C v ∧
      ∀ u, Own x p ((Action.echoR C u : Action V cfg.ceiling).atom cfg.index cfg.tag) → v = u
  | .readyR C v =>
      (∃ a ∈ C, Cert cfg.topology x a ((Action.echoR C v : Action V cfg.ceiling).atom cfg.index cfg.tag)) ∨
      Seen x ((Action.readyR C v : Action V cfg.ceiling).atom cfg.index cfg.tag)
  | .deliver a v => a ∈ cfg.learners ∧ Safe cfg.seed H cfg.topology cfg.correlation cfg.budget a v ∧
      ((∃ d, signs cfg.topology a (fun e => e ∈ x.evidence ∧ Support cfg d a v e)) ∨
       ∃ C, a ∈ C ∧ (∃ b, Seen x ((Action.trigger C b : Action V cfg.ceiling).atom cfg.index cfg.tag)) ∧
        ∃ b ∈ C, Cert cfg.topology x b ((Action.readyR C v : Action V cfg.ceiling).atom cfg.index cfg.tag))

inductive Step (cfg : Config P V) (w : World P (signature V).EventType) : Prop
  | seed (member : cfg.seed.member w)
  | proposal (v : V) (label : w.event = .some ⟨.propose,[v]⟩)
  | late (act : Action V cfg.ceiling) (label : w.event = .some (act.atom cfg.index cfg.tag))
      (past : isHereditarilyTransitive w.time)
      (nonempty : ∃ e, e ∈ w.time)
      (qualified : act.Qualified cfg.rows)
      (permitted : Permitted cfg w.place ⟨w.time,past⟩ act)

def Rules (cfg : Config P V) (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E → Step cfg w

def Fresh (cfg : Config P V) : Prop :=
  (∀ w, cfg.seed.member w → ∀ a v n, w.event ≠ .some ⟨.vote n,[a,v]⟩) ∧
  ∀ w, cfg.seed.member w → ∀ act : Action V cfg.ceiling,
    act.auxiliary cfg.fast → w.event ≠ .some (act.atom cfg.index cfg.tag)

theorem permitted_or_seed (cfg : Config P V)
    {H : History P (signature V).EventType} (rules : Rules cfg H)
    {w : World P (signature V).EventType} (member : w ∈ H.val)
    {act : Action V cfg.ceiling} (label : w.event = .some (act.atom cfg.index cfg.tag)) :
    cfg.seed.member w ∨ (act.Qualified cfg.rows ∧
      Permitted cfg w.place ⟨w.time,H.time_hered member⟩ act) := by
  cases rules w member _ label with
  | seed old => exact Or.inl old
  | proposal v prop =>
    exact ((Action.atom_nonproposal act cfg.index cfg.tag)
      (congrArg Signature.Event.sym (MaybeEvent.some.inj (label.symm.trans prop)))).elim
  | late other otherLabel _ _ qualified permission =>
    have same := Action.atom_injective cfg qualified
      (MaybeEvent.some.inj (otherLabel.symm.trans label))
    subst other
    exact Or.inr ⟨qualified,permission⟩

theorem auxiliary_rule (cfg : Config P V) (fresh : Fresh cfg)
    {H : History P (signature V).EventType} (rules : Rules cfg H)
    {w : World P (signature V).EventType} (member : w ∈ H.val)
    {act : Action V cfg.ceiling} (auxiliary : act.auxiliary cfg.fast)
    (label : w.event = .some (act.atom cfg.index cfg.tag)) :
    Permitted cfg w.place ⟨w.time,H.time_hered member⟩ act := by
  rcases permitted_or_seed cfg rules member label with old | permitted
  · exact (fresh.2 w old act auxiliary label).elim
  · exact permitted.2

theorem auxiliary_qualified (cfg : Config P V) (fresh : Fresh cfg)
    {H : History P (signature V).EventType} (rules : Rules cfg H)
    {w : World P (signature V).EventType} (member : w ∈ H.val)
    {act : Action V cfg.ceiling} (auxiliary : act.auxiliary cfg.fast)
    (label : w.event = .some (act.atom cfg.index cfg.tag)) :
    act.Qualified cfg.rows := by
  rcases permitted_or_seed cfg rules member label with old | permitted
  · exact (fresh.2 w old act auxiliary label).elim
  · exact permitted.1

theorem vote_rule (cfg : Config P V) (fresh : Fresh cfg)
    {H : History P (signature V).EventType} (rules : Rules cfg H)
    {w : World P (signature V).EventType} (member : w ∈ H.val)
    {a v : V} {n : Nat} (label : w.event = .some ⟨.vote n,[a,v]⟩) :
    a ∈ cfg.learners ∧ cfg.guarded ⟨w.time,H.time_hered member⟩ a v ∧
      VotePermission cfg w.place (view cfg.correlation w.place w.time) a v n := by
  cases rules w member _ label with
  | seed old => exact (fresh.1 w old a v n label).elim
  | proposal u prop => cases label.symm.trans prop
  | late act other _ _ _ permission =>
    have same := MaybeEvent.some.inj (other.symm.trans label)
    cases act <;> simp [Action.atom,echoAtom] at same
    rename_i b u m
    rcases same with ⟨rank,rfl,rfl⟩
    exact BudgetDepth.Rounds.EventSymbol.vote.inj rank ▸ permission

theorem rules_sub {cfg : Config P V} {H J : History P (signature V).EventType}
    (rules : Rules cfg H) (sub : J.val ⊆ H.val) : Rules cfg J :=
  fun w hw => rules w (sub w hw)

theorem initial_nonproposal_seed {cfg : Config P V}
    {H : History P (signature V).EventType} (rules : Rules cfg H)
    {w : World P (signature V).EventType} (member : w ∈ H.val)
    (empty : ¬ ∃ e, e ∈ w.time) {E : (signature V).EventType} (label : w.event = .some E)
    (nonproposal : ∀ v : V, E ≠ ⟨.propose,[v]⟩) : cfg.seed.member w := by
  cases rules w member E label with
  | seed old => exact old
  | proposal v prop => exact (nonproposal v (MaybeEvent.some.inj (label.symm.trans prop))).elim
  | late _ _ _ nonempty _ _ => exact (empty nonempty).elim

/-- info: 'ModalDistribution.LowerBound.GuardedLearner.vote_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms vote_rule

end ModalDistribution.LowerBound.GuardedLearner
