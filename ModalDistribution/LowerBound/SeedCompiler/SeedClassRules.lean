import ModalDistribution.LowerBound.SeedCompiler.SeedReadyParameters

/-! # Seed-preserving ready rules for fixed admitted correlation classes

The original correlation program and environment are retained. The finite
class code describes correlation only on histories admitted by that original
environment. Each class has separate echo and ready labels. Learners with
empty correlation rows may deliver any observed proposal directly.
-/

namespace ModalDistribution.LowerBound.SeedClass

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

structure Code (V : Type) where
  key : V → Option Nat
  anchor : Nat → V
  classes : List Nat
  cover : ∀ a c, key a = some c → c ∈ classes
  anchor_key : ∀ c ∈ classes, key (anchor c) = some c

def Code.Related (code : Code V) (a b : V) : Prop :=
  ∃ c, code.key a = some c ∧ code.key b = some c

omit [Nonempty P] in
theorem Code.related_symm (code : Code V) {a b : V} (edge : code.Related a b) :
    code.Related b a := by
  obtain ⟨c,ac,bc⟩ := edge
  exact ⟨c,bc,ac⟩

omit [Nonempty P] in
theorem Code.related_trans (code : Code V) {a b d : V}
    (left : code.Related a b) (right : code.Related b d) : code.Related a d := by
  obtain ⟨c,ac,bc⟩ := left
  obtain ⟨e,be,de⟩ := right
  have same : c = e := Option.some.inj (bc.symm.trans be)
  subst e
  exact ⟨c,ac,de⟩

def FixedRows (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (code : Code V) : Prop :=
  ∀ M : Model (signature V) P, Environment B T κ 0 M →
    ∀ p a b, κ p M.history.val a b ↔ code.Related a b

/-- Complete rows are required only for listed learners and learners with a
class key. -/
def FixedRowsOn (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) : Prop :=
  ∀ M : Model (signature V) P, Environment B T κ 0 M → ∀ p a,
    (a ∈ learners ∨ ∃ c, code.key a = some c) → ∀ b,
      κ p M.history.val a b ↔ code.Related a b

/-- Every coded edge is an edge of the original admitted correlation relation. -/
def SoundRows (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (code : Code V) : Prop :=
  ∀ M : Model (signature V) P, Environment B T κ 0 M →
    ∀ p a b, code.Related a b → κ p M.history.val a b

theorem FixedRows.on
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {code : Code V} (rows : FixedRows T κ B code) (learners : Set V) :
    FixedRowsOn T κ B learners code :=
  fun M valid p a _ b => rows M valid p a b

theorem FixedRowsOn.sound
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code) :
    SoundRows T κ B code := by
  intro M valid p a b edge
  obtain ⟨c,ac,bc⟩ := edge
  exact (rows M valid p a (Or.inr ⟨c,ac⟩) b).mpr ⟨c,ac,bc⟩

theorem FixedRowsOn.protected
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (p : P) {a b : V} (member : a ∈ learners) :
    κ p M.history.val a b ↔ code.Related a b :=
  rows M valid p a (Or.inl member) b

theorem FixedRowsOn.right
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (p : P) {a b : V} (scope : b ∈ learners ∨ ∃ c, code.key b = some c) :
    κ p M.history.val a b ↔ code.Related a b := by
  constructor
  · intro edge
    have semantic : Correlated M (symbols 0).correlationSymb (finalWorld M p) a b := by
      change corrOf (symbols 0).toBase M p M.history.val a b
      rwa [valid.2.2]
    have reverse := valid.1.1.correlationSymm (w := finalWorld M p)
      (PreHistory.happensBeforeEq_refl _) semantic
    change corrOf (symbols 0).toBase M p M.history.val b a at reverse
    rw [valid.2.2] at reverse
    exact code.related_symm ((rows M valid p b scope a).mp reverse)
  · exact rows.sound M valid p a b

theorem FixedRowsOn.safe_change_learner
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code)
    {F H : History P (signature V).EventType} {a b v : V}
    (related : code.Related a b) (safe : Safe F H T κ B a v) : Safe F H T κ B b v := by
  intro d hd c u label
  dsimp only
  intro valid edge
  apply safe d hd c u label valid
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d hd))) p
    (unionHist H (coneHist F d hd)).val a c
  rw [PaddedEcho.run_corr]
  apply rows.sound _ valid p a c
  apply code.related_trans related
  obtain ⟨k,_,bk⟩ := related
  apply (rows _ valid p b (Or.inr ⟨k,bk⟩) c).mp
  have old := edge p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d hd))) p
    (unionHist H (coneHist F d hd)).val b c at old
  simp only [PaddedEcho.run_corr] at old; exact old

def echoAtom (tag c : Nat) (v : V) : (signature V).EventType :=
  ⟨.vote (tag+2*c),[v]⟩

def readyAtom (tag c : Nat) (v : V) : (signature V).EventType :=
  ⟨.vote (tag+2*c+1),[v]⟩

def Fresh (F : History P (signature V).EventType) (tag : Nat) : Prop :=
  ∀ w ∈ F.val, ∀ c (v : V),
    w.event ≠ .some (echoAtom tag c v) ∧ w.event ≠ .some (readyAtom tag c v)

omit [Nonempty P] in
theorem freshTag_spec (F : History P (signature V).EventType) :
    Fresh F (SeedReady.freshTag F) := by
  intro w hw c v
  have bound := SeedReady.voteIndex_le (mem_toList.mpr hw)
  constructor
  · intro label
    have index : SeedReady.voteIndex w = SeedReady.freshTag F + 2*c := by
      unfold SeedReady.voteIndex
      rw [label]
      rfl
    rw [index] at bound
    simp only [SeedReady.freshTag] at bound
    omega
  · intro label
    have index : SeedReady.voteIndex w = SeedReady.freshTag F + 2*c+1 := by
      unfold SeedReady.voteIndex
      rw [label]
      rfl
    rw [index] at bound
    simp only [SeedReady.freshTag] at bound
    omega

def EchoNE (tag c : Nat) (w : World P (signature V).EventType) (v : V) : Prop :=
  ∀ t ∈ w.time, t.place = w.place → ∀ u : V,
    t.event = .some (echoAtom tag c u) → u = v

def AnyEchoCert (T : Topology (signature V) P) (code : Code V)
    (tag c : Nat) (learners : Set V) (w : World P (signature V).EventType) (v : V) : Prop :=
  ∃ a ∈ learners, code.key a = some c ∧ HBB4.HasCert T a w (echoAtom tag c v)

def SlowPremise (T : Topology (signature V) P) (code : Code V) (tag : Nat)
    (w : World P (signature V).EventType) (a v : V) : Prop :=
  (code.key a = none ∧ PaddedEcho.Proposed w.time v) ∨
    ∃ c, code.key a = some c ∧ HBB4.HasCert T a w (readyAtom tag c v)

inductive Step (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) (tag : Nat)
    (w : World P (signature V).EventType) : Prop
  | seed (member : w ∈ F.val)
  | proposal (v : V) (label : w.event = .some ⟨.propose,[v]⟩)
  | echo (c : Nat) (v : V) (label : w.event = .some (echoAtom tag c v))
      (deep : seedDepth F.val.toList < worldDepth w)
      (class_mem : c ∈ code.classes) (proposed : PaddedEcho.Proposed w.time v)
      (past : isHereditarilyTransitive w.time)
      (safe : Safe F ⟨w.time,past⟩ T κ B (code.anchor c) v)
      (ne : EchoNE tag c w v)
  | ready (c : Nat) (v : V) (label : w.event = .some (readyAtom tag c v))
      (deep : seedDepth F.val.toList < worldDepth w)
      (cert : AnyEchoCert T code tag c learners w v)
  | slow (a v : V) (label : w.event = .some ⟨.deliverSlow,[a,v]⟩)
      (deep : seedDepth F.val.toList < worldDepth w)
      (member : a ∈ learners) (premise : SlowPremise T code tag w a v)

def Rules (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) (tag : Nat)
    (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, ∀ A, w.event = .some A → Step F T κ B learners code tag w

omit [Nonempty P] in
theorem echo_injective {tag c k : Nat} {v u : V}
    (same : (MaybeEvent.some (echoAtom tag c v)) = .some (echoAtom tag k u)) : c = k ∧ v = u := by
  have index := congrArg Signature.Event.sym (MaybeEvent.some.inj same)
  change BudgetDepth.Rounds.EventSymbol.vote (tag+2*c) = .vote (tag+2*k) at index
  have index := BudgetDepth.Rounds.EventSymbol.vote.inj index
  have value : v = u := by
    have hs := congrArg Signature.Event.args (MaybeEvent.some.inj same)
    simp [echoAtom] at hs
    exact hs
  exact ⟨by omega,value⟩

omit [Nonempty P] in
theorem ready_injective {tag c k : Nat} {v u : V}
    (same : (MaybeEvent.some (readyAtom tag c v)) = .some (readyAtom tag k u)) : c = k ∧ v = u := by
  have index := congrArg Signature.Event.sym (MaybeEvent.some.inj same)
  change BudgetDepth.Rounds.EventSymbol.vote (tag+2*c+1) = .vote (tag+2*k+1) at index
  have index := BudgetDepth.Rounds.EventSymbol.vote.inj index
  have value : v = u := by
    have hs := congrArg Signature.Event.args (MaybeEvent.some.inj same)
    simp [readyAtom] at hs
    exact hs
  exact ⟨by omega,value⟩

omit [Nonempty P] in
theorem echo_ne_ready (tag c k : Nat) (v u : V) :
    (MaybeEvent.some (echoAtom tag c v)) ≠ .some (readyAtom tag k u) := by
  intro same
  have index := congrArg Signature.Event.sym (MaybeEvent.some.inj same)
  change BudgetDepth.Rounds.EventSymbol.vote (tag+2*c) = .vote (tag+2*k+1) at index
  have index := BudgetDepth.Rounds.EventSymbol.vote.inj index
  omega

theorem echo_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (echoAtom tag c v)) :
    c ∈ code.classes ∧ PaddedEcho.Proposed w.time v ∧
      Safe F ⟨w.time,H.time_hered mem⟩ T κ B (code.anchor c) v ∧ EchoNE tag c w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old c v).1 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ class_mem proposed _ safe ne =>
    obtain ⟨rfl,rfl⟩ := echo_injective (label.symm.trans echo)
    exact ⟨class_mem,proposed,safe,ne⟩
  | ready k u ready _ _ => exact (echo_ne_ready tag c k v u (label.symm.trans ready)).elim
  | slow a u slow _ _ _ => cases label.symm.trans slow

theorem ready_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (readyAtom tag c v)) : AnyEchoCert T code tag c learners w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old c v).2 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ _ _ _ _ _ => exact (echo_ne_ready tag k c u v (echo.symm.trans label)).elim
  | ready k u ready _ cert =>
    obtain ⟨rfl,rfl⟩ := ready_injective (label.symm.trans ready)
    exact cert
  | slow a u slow _ _ _ => cases label.symm.trans slow

theorem slow_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {a v : V}
    (label : w.event = .some ⟨.deliverSlow,[a,v]⟩) :
    w ∈ F.val ∨ a ∈ learners ∧ SlowPremise T code tag w a v := by
  cases rules w mem _ label with
  | seed old => exact Or.inl old
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ _ _ _ _ _ => cases label.symm.trans echo
  | ready k u ready _ _ => cases label.symm.trans ready
  | slow b u slow _ member premise =>
    have eq : a = b ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans slow))
      simp at hs
      exact hs
    obtain ⟨rfl,rfl⟩ := eq
    exact Or.inr ⟨member,premise⟩

omit [Nonempty P] in
/-- A class ready certificate is backed by an echo certificate of a listed
learner in that class. -/
theorem ready_cert_has_echo_cert
    {H : History P (signature V).EventType} {T : Topology (signature V) P}
    {learners : Set V} {code : Code V} {tag c : Nat}
    (readyRule : ∀ w ∈ H.val, ∀ {v : V}, w.event = .some (readyAtom tag c v) →
      AnyEchoCert T code tag c learners w v)
    {d : World P (signature V).EventType} (hd : d ∈ H.val) {a v : V}
    (cert : HBB4.HasCert T a d (readyAtom tag c v)) :
    ∃ e ∈ H.val, ∃ b ∈ learners, code.key b = some c ∧ HBB4.HasCert T b e (echoAtom tag c v) := by
  obtain ⟨Q,hQ,quorum⟩ := cert
  obtain ⟨q,hq,_⟩ := (T a).pairwiseInter hQ hQ
  obtain ⟨e,he,_,label⟩ := quorum q hq
  have eH := H.time_subset hd e he
  obtain ⟨b,member,key,echo⟩ := readyRule e eH label
  exact ⟨e,eH,b,member,key,echo⟩

theorem related_of_edge
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V}
    (rows : FixedRows T κ B code) {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {a b : V} (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b) :
    code.Related a b := by
  let p : P := Classical.ofNonempty
  apply (rows M valid p a b).mp
  have corr := edge p
  change corrOf (symbols 0).toBase M p M.history.val a b at corr
  rwa [valid.2.2] at corr

def SeedAgreement (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (code : Code V) : Prop :=
  ∀ d (hd : d ∈ F.val) e (he : e ∈ F.val) a b v u,
    d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    e.event = .some ⟨.deliverSlow,[b,u]⟩ → code.Related a b →
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist (coneHist F d hd) (coneHist F e he))) →
    v = u

def SeedInput (F : History P (signature V).EventType) (learners : Set V)
    (code : Code V) : Prop :=
  ∀ d ∈ F.val, ∀ a v : V, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    (∃ b ∈ learners, code.Related a b) → PaddedEcho.Proposed d.time v

/-- Agreement of a class ready layer from the inversion facts of its echo,
ready and late delivery labels. -/
theorem agreement_of
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (early : SeedAgreement F T κ B code)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rows : FixedRows T κ B code)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (echoRule : ∀ w (mem : w ∈ M.history.val) {c : Nat} {v : V},
      w.event = .some (echoAtom tag c v) →
      c ∈ code.classes ∧ PaddedEcho.Proposed w.time v ∧
        Safe F ⟨w.time,M.history.time_hered mem⟩ T κ B (code.anchor c) v ∧ EchoNE tag c w v)
    (readyRule : ∀ w ∈ M.history.val, ∀ {c : Nat} {v : V}, w.event = .some (readyAtom tag c v) →
      AnyEchoCert T code tag c learners w v)
    (slowRule : ∀ w ∈ M.history.val, ∀ {a v : V}, w.event = .some ⟨.deliverSlow,[a,v]⟩ →
      w ∈ F.val ∨ a ∈ learners ∧ SlowPremise T code tag w a v)
    {a b v u : V} (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (left : Occurs M ((symbols 0).toBase.deliver a v))
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u := by
  obtain ⟨d,hd,dl⟩ := left
  obtain ⟨e,he,el⟩ := right
  have dLabel := (ofEvent_iff.mp dl).1
  have eLabel := (ofEvent_iff.mp el).1
  obtain ⟨c,ac,bc⟩ := related_of_edge rows valid edge
  have envRun : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  have old_late {x y : World P (signature V).EventType} {a' z t : V}
      (xM : x ∈ M.history.val) (yM : y ∈ M.history.val)
      (xF : x ∈ F.val) (xLabel : x.event = .some ⟨.deliverSlow,[a',z]⟩)
      (key : code.key a' = some c)
      (cert : ∃ l, HBB4.HasCert T l y (echoAtom tag c t)) : z = t := by
    obtain ⟨l,Q,hQ,members⟩ := cert
    obtain ⟨q,hq,_⟩ := (T l).pairwiseInter hQ hQ
    obtain ⟨w,hw,_,label⟩ := members q hq
    have wM := M.history.time_subset yM w hw
    have info := echoRule w wM label
    exact (safe_agrees_with_seed exposure stable participants allP
      (M.history.time_subset wM) envRun info.2.2.1
      (fun p => (rows _ envRun p _ _).mpr ⟨c,code.anchor_key c info.1,key⟩)
      xF xM xLabel).symm
  have active {w : World P (signature V).EventType} {a' z : V}
      (key : code.key a' = some c) (premise : SlowPremise T code tag w a' z) :
      HBB4.HasCert T a' w (readyAtom tag c z) := by
    rcases premise with ⟨none,_⟩ | ⟨k,some,cert⟩
    · rw [key] at none
      cases none
    · have same : c = k := Option.some.inj (key.symm.trans some)
      subst k
      exact cert
  have echoes {w : World P (signature V).EventType} (hw : w ∈ M.history.val) {a' z : V}
      (cert : HBB4.HasCert T a' w (readyAtom tag c z)) :=
    ready_cert_has_echo_cert (fun x hx _ label => readyRule x hx label) hw cert
  rcases slowRule d hd dLabel with dF | ⟨_,dPrem⟩ <;>
    rcases slowRule e he eLabel with eF | ⟨_,ePrem⟩
  · apply early d dF e eF a b v u dLabel eLabel ⟨c,ac,bc⟩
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
  · obtain ⟨w,hw,l,_,_,cert⟩ := echoes he (active bc ePrem)
    exact old_late hd hw dF dLabel ac ⟨l,cert⟩
  · obtain ⟨w,hw,l,_,_,cert⟩ := echoes hd (active ac dPrem)
    exact (old_late he hw eF eLabel bc ⟨l,cert⟩).symm
  · obtain ⟨w,hw,l,_,lc,wc⟩ := echoes hd (active ac dPrem)
    obtain ⟨z,hz,f,_,fc,zc⟩ := echoes he (active bc ePrem)
    have edge' : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) l f := by
      intro p
      change corrOf (symbols 0).toBase M p M.history.val l f
      rw [valid.2.2]
      exact (rows M valid p l f).mpr ⟨c,lc,fc⟩
    exact SeedReady.certificates_agree (fun same => (echo_injective same).2)
      (fun w hw _ label => (echoRule w hw label).2.2.2) valid.1.1.correlationSeq edge' hw hz
      (valid.2.1.symm ▸ wc) (valid.2.1.symm ▸ zc)

theorem agreement
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (fresh : Fresh F tag) (early : SeedAgreement F T κ B code)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rows : FixedRows T κ B code)
    {M : Model (signature V) P}
    (rules : Rules F T κ B learners code tag M.history)
    (valid : Environment B T κ 0 M)
    {a b v u : V} (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (left : Occurs M ((symbols 0).toBase.deliver a v))
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u :=
  agreement_of early exposure stable participants allP rows valid
    (fun _ mem _ _ label => echo_rule fresh rules mem label)
    (fun _ mem _ _ label => ready_rule fresh rules mem label)
    (fun _ mem _ _ label => slow_rule rules mem label) edge left right

/-- info: 'ModalDistribution.LowerBound.SeedClass.agreement' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreement

end ModalDistribution.LowerBound.SeedClass
