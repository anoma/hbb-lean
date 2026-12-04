import ModalDistribution.LowerBound.ExposureSeedSafety

/-! # A late echo/ready layer protected against finite early decisions

The early permissions are exact seed tuples. Two fresh vote symbols implement
late echoes and ready certificates. Every late echo checks the finite seed
safety predicate and does not change its author's earlier late-echo value.
A late delivery requires a quorum of ready certificates. This file proves
Agreement; completion is treated separately.
-/

namespace ModalDistribution.LowerBound.SeedReady

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def echoAtom (tag : Nat) (v : V) : (signature V).EventType := ⟨.vote tag,[v]⟩
def readyAtom (tag : Nat) (v : V) : (signature V).EventType := ⟨.vote (tag+1),[v]⟩

def Fresh (F : History P (signature V).EventType) (tag : Nat) : Prop :=
  ∀ w ∈ F.val, ∀ v : V,
    w.event ≠ .some (echoAtom tag v) ∧ w.event ≠ .some (readyAtom tag v)

def EchoNE (tag : Nat) (w : World P (signature V).EventType) (v : V) : Prop :=
  ∀ t ∈ w.time, t.place = w.place → ∀ u : V,
    t.event = .some (echoAtom tag u) → u = v

def AnyEchoCert (T : Topology (signature V) P) (tag : Nat) (learners : Set V)
    (w : World P (signature V).EventType) (v : V) : Prop :=
  ∃ a ∈ learners, HBB4.HasCert T a w (echoAtom tag v)

inductive Step (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (anchor : V) (tag : Nat)
    (w : World P (signature V).EventType) : Prop
  | seed (member : w ∈ F.val)
  | proposal (v : V) (label : w.event = .some ⟨.propose,[v]⟩)
  | echo (v : V) (label : w.event = .some (echoAtom tag v))
      (deep : seedDepth F.val.toList < worldDepth w)
      (proposed : PaddedEcho.Proposed w.time v)
      (past : isHereditarilyTransitive w.time)
      (safe : Safe F ⟨w.time,past⟩ T κ B anchor v)
      (ne : EchoNE tag w v)
  | ready (v : V) (label : w.event = .some (readyAtom tag v))
      (deep : seedDepth F.val.toList < worldDepth w)
      (cert : AnyEchoCert T tag learners w v)
  | slow (a v : V) (label : w.event = .some ⟨.deliverSlow,[a,v]⟩)
      (deep : seedDepth F.val.toList < worldDepth w)
      (member : a ∈ learners)
      (cert : HBB4.HasCert T a w (readyAtom tag v))

def Rules (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (anchor : V) (tag : Nat)
    (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, ∀ A, w.event = .some A → Step F T κ B learners anchor tag w

omit [Nonempty P] in
private theorem echo_value {tag : Nat} {v u : V}
    (same : (MaybeEvent.some (echoAtom tag v)) = .some (echoAtom tag u)) : v = u := by
  have hs := congrArg Signature.Event.args (MaybeEvent.some.inj same)
  simp [echoAtom] at hs
  exact hs

omit [Nonempty P] in
private theorem ready_value {tag : Nat} {v u : V}
    (same : (MaybeEvent.some (readyAtom tag v)) = .some (readyAtom tag u)) : v = u := by
  have hs := congrArg Signature.Event.args (MaybeEvent.some.inj same)
  simp [readyAtom] at hs
  exact hs

omit [Nonempty P] in
private theorem echo_ne_ready (tag : Nat) (v u : V) :
    (MaybeEvent.some (echoAtom tag v)) ≠ .some (readyAtom tag u) := by
  intro same
  have eq := congrArg Signature.Event.sym (MaybeEvent.some.inj same)
  change BudgetDepth.Rounds.EventSymbol.vote tag = .vote (tag+1) at eq
  have eq := BudgetDepth.Rounds.EventSymbol.vote.inj eq
  omega

theorem echo_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners anchor tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (echoAtom tag v)) :
    PaddedEcho.Proposed w.time v ∧
      Safe F ⟨w.time,H.time_hered mem⟩ T κ B anchor v ∧ EchoNE tag w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old v).1 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo u echo _ proposed _ safe ne =>
    have eq := echo_value (label.symm.trans echo)
    subst u
    exact ⟨proposed,safe,ne⟩
  | ready u ready _ _ => exact (echo_ne_ready tag v u (label.symm.trans ready)).elim
  | slow a u slow _ _ _ => cases label.symm.trans slow

theorem ready_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners anchor tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (readyAtom tag v)) : AnyEchoCert T tag learners w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old v).2 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo u echo _ _ _ _ _ => exact (echo_ne_ready tag u v (echo.symm.trans label)).elim
  | ready u ready _ cert =>
    have eq := ready_value (label.symm.trans ready)
    subst u
    exact cert
  | slow a u slow _ _ _ => cases label.symm.trans slow

theorem slow_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (rules : Rules F T κ B learners anchor tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {a v : V}
    (label : w.event = .some ⟨.deliverSlow,[a,v]⟩) :
    w ∈ F.val ∨ a ∈ learners ∧ HBB4.HasCert T a w (readyAtom tag v) := by
  cases rules w mem _ label with
  | seed old => exact Or.inl old
  | proposal u prop => cases label.symm.trans prop
  | echo u echo _ _ _ _ _ => cases label.symm.trans echo
  | ready u ready _ _ => cases label.symm.trans ready
  | slow b u slow _ member cert =>
    have eq : a = b ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans slow))
      simp at hs
      exact hs
    obtain ⟨rfl,rfl⟩ := eq
    exact Or.inr ⟨member,cert⟩

theorem echo_certificates_agree
    {F : History P (signature V).EventType}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (fresh : Fresh F tag) {M : Model (signature V) P}
    (rules : Rules F M.learner κ B learners anchor tag M.history)
    (valid : EnvOK (symbols 0).toBase M)
    {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    {d e : World P (signature V).EventType} (hd : d ∈ M.history.val) (he : e ∈ M.history.val)
    (left : HBB4.HasCert M.learner a d (echoAtom tag v))
    (right : HBB4.HasCert M.learner b e (echoAtom tag u)) : v = u := by
  obtain ⟨Q,hQ,hq⟩ := left
  obtain ⟨R,hR,hr⟩ := right
  let p : P := Classical.ofNonempty
  obtain ⟨q,hqQR,seq⟩ := (sat_diamond_pair_iff M (finalWorld M p) a b Formula.seq).mp
    (valid (PreHistory.happensBeforeEq_refl _) (edge p)) Q hQ R hR
  obtain ⟨s,hs,sp,sl⟩ := hq q hqQR.1
  obtain ⟨t,ht,tp,tl⟩ := hr q hqQR.2
  have sM := M.history.time_subset hd s hs
  have tM := M.history.time_subset he t ht
  rcases seq s t sM tM sp tp with before | after | same
  · exact (echo_rule fresh rules tM tl).2.2 s before (sp.trans tp.symm) v sl
  · exact ((echo_rule fresh rules sM sl).2.2 t after (tp.trans sp.symm) u tl).symm
  · subst t
    exact echo_value (sl.symm.trans tl)

theorem ready_cert_has_echo_cert
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners anchor tag H)
    {d : World P (signature V).EventType} (hd : d ∈ H.val) {a v : V}
    (cert : HBB4.HasCert T a d (readyAtom tag v)) :
    ∃ e ∈ H.val, ∃ b ∈ learners, HBB4.HasCert T b e (echoAtom tag v) := by
  obtain ⟨Q,hQ,quorum⟩ := cert
  obtain ⟨q,hq,_⟩ := (T a).pairwiseInter hQ hQ
  obtain ⟨e,he,_,label⟩ := quorum q hq
  have eH := H.time_subset hd e he
  obtain ⟨b,member,echo⟩ := ready_rule fresh rules eH label
  exact ⟨e,eH,b,member,echo⟩

/-- The finite early/early condition. It tests only a pair of exact seed
delivery cones, in the original environment. -/
def SeedAgreement (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) : Prop :=
  ∀ d (hd : d ∈ F.val) e (he : e ∈ F.val) a b v u,
    d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    e.event = .some ⟨.deliverSlow,[b,u]⟩ →
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist (coneHist F d hd) (coneHist F e he))) →
    v = u

theorem agreement
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (fresh : Fresh F tag) (early : SeedAgreement F T κ B)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (total : ∀ p h a b, κ p h a b)
    {M : Model (signature V) P}
    (rules : Rules F T κ B learners anchor tag M.history)
    (valid : Environment B T κ 0 M)
    {a b v u : V} (left : Occurs M ((symbols 0).toBase.deliver a v))
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u := by
  obtain ⟨d,hd,dl⟩ := left
  obtain ⟨e,he,el⟩ := right
  have dLabel := (ofEvent_iff.mp dl).1
  have eLabel := (ofEvent_iff.mp el).1
  have envRun : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  have old_late {x y : World P (signature V).EventType} {c z t : V}
      (xM : x ∈ M.history.val) (yM : y ∈ M.history.val)
      (xF : x ∈ F.val) (xLabel : x.event = .some ⟨.deliverSlow,[c,z]⟩)
      (cert : ∃ l, HBB4.HasCert T l y (echoAtom tag t)) : z = t := by
    obtain ⟨l,Q,hQ,members⟩ := cert
    obtain ⟨q,hq,_⟩ := (T l).pairwiseInter hQ hQ
    obtain ⟨w,hw,_,label⟩ := members q hq
    have wM := M.history.time_subset yM w hw
    exact (safe_agrees_with_seed exposure stable participants allP
      (M.history.time_subset wM) envRun (echo_rule fresh rules wM label).2.1
      (fun p => total p M.history.val anchor c) xF xM xLabel).symm
  rcases slow_rule rules hd dLabel with dF | ⟨_,dCert⟩ <;>
    rcases slow_rule rules he eLabel with eF | ⟨_,eCert⟩
  · apply early d dF e eF a b v u dLabel eLabel
    apply ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..)
    intro p
    apply isSequential_of_events_in
    intro w hw _
    rcases mem_unionHist.mp hw with dw | ew
    · rcases mem_coneHist.mp dw with rfl | before
      · exact hd
      · exact M.history.time_subset hd w before
    · rcases mem_coneHist.mp ew with rfl | before
      · exact he
      · exact M.history.time_subset he w before
  · obtain ⟨w,hw,c,_,cert⟩ := ready_cert_has_echo_cert fresh rules he eCert
    exact old_late hd hw dF dLabel ⟨c,cert⟩
  · obtain ⟨w,hw,c,_,cert⟩ := ready_cert_has_echo_cert fresh rules hd dCert
    exact (old_late he hw eF eLabel ⟨c,cert⟩).symm
  · obtain ⟨w,hw,c,_,wc⟩ := ready_cert_has_echo_cert fresh rules hd dCert
    obtain ⟨z,hz,f,_,zc⟩ := ready_cert_has_echo_cert fresh rules he eCert
    have modelRules : Rules F M.learner κ B learners anchor tag M.history := valid.2.1.symm ▸ rules
    have edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) c f := by
      intro p
      change corrOf (symbols 0).toBase M p M.history.val c f
      rw [valid.2.2]
      exact total p M.history.val c f
    exact echo_certificates_agree fresh modelRules valid.1.1.correlationSeq edge hw hz
      (valid.2.1.symm ▸ wc) (valid.2.1.symm ▸ zc)

end ModalDistribution.LowerBound.SeedReady
