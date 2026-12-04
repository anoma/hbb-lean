import ModalDistribution.LowerBound.SeedClassRules
import ModalDistribution.LowerBound.SeedReadyFastRules

/-! # Public fast rules with class-specific slow recovery

The original correlation program and environment are retained. The finite
class code describes correlation only on histories admitted by that original
environment. Each class has separate private echo and ready labels. Public
echoes use the original HBB4C symbol and guard fast delivery by `CanFast`.
Private echoes respect prior public echoes; public echoes respect prior
echoes from every class. Exact seed tuples retain their original permissions.
Learners with empty correlation rows may deliver any observed proposal directly.
-/

namespace ModalDistribution.LowerBound.SeedClass.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Clean := SeedReady.Fast.Clean (P := P) (V := V)
abbrev CanFast := HubFast.CanFast (P := P) (V := V)
abbrev startupAtom := SeedReady.Fast.startupAtom (V := V)

def PublicNE (w : World P (signature V).EventType) (v : V) : Prop :=
  ∀ t ∈ w.time, t.place = w.place → ∀ u : V,
    t.event = .some ⟨.echo,[u]⟩ → u = v

def PublicEchoNE (tag : Nat) (code : Code V)
    (w : World P (signature V).EventType) (v : V) : Prop :=
  ∀ t ∈ w.time, t.place = w.place → ∀ u : V,
    (t.event = .some ⟨.echo,[u]⟩ ∨
      ∃ c ∈ code.classes, t.event = .some (echoAtom tag c u)) → u = v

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
      (ne : EchoNE tag c w v) (public_ne : PublicNE w v)
  | ready (c : Nat) (v : V) (label : w.event = .some (readyAtom tag c v))
      (deep : seedDepth F.val.toList < worldDepth w)
      (cert : AnyEchoCert T code tag c learners w v)
  | slow (a v : V) (label : w.event = .some ⟨.deliverSlow,[a,v]⟩)
      (deep : seedDepth F.val.toList < worldDepth w)
      (member : a ∈ learners) (premise : SlowPremise T code tag w a v)
  | publicEcho (v : V) (label : w.event = .some ⟨.echo,[v]⟩)
      (proposed : PaddedEcho.Proposed w.time v) (past : isHereditarilyTransitive w.time)
      (safe : ∀ b ∈ learners, Safe F ⟨w.time,past⟩ T κ B b v)
      (ne : PublicEchoNE tag code w v)
  | fast (a v : V) (label : w.event = .some ⟨.deliverFast,[a,v]⟩)
      (member : a ∈ learners) (guard : CanFast w.time v)
  | startup (label : w.event = .some (startupAtom tag)) (initial : w.time = emptyHist.val)

def Rules (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) (tag : Nat)
    (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, ∀ A, w.event = .some A → Step F T κ B learners code tag w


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
  | echo k u echo _ class_mem proposed _ safe ne _ =>
    obtain ⟨rfl,rfl⟩ := echo_injective (label.symm.trans echo)
    exact ⟨class_mem,proposed,safe,ne⟩
  | ready k u ready _ _ => exact (echo_ne_ready tag c k v u (label.symm.trans ready)).elim
  | slow a u slow _ _ _ => cases label.symm.trans slow
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ =>
    have args := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans startup))
    change [v] = [] at args
    cases args

theorem ready_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (readyAtom tag c v)) : AnyEchoCert T code tag c learners w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old c v).2 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ _ _ _ _ _ _ => exact (echo_ne_ready tag k c u v (echo.symm.trans label)).elim
  | ready k u ready _ cert =>
    obtain ⟨rfl,rfl⟩ := ready_injective (label.symm.trans ready)
    exact cert
  | slow a u slow _ _ _ => cases label.symm.trans slow
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ =>
    have args := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans startup))
    change [v] = [] at args
    cases args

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
  | echo k u echo _ _ _ _ _ _ _ => cases label.symm.trans echo
  | ready k u ready _ _ => cases label.symm.trans ready
  | slow b u slow _ member premise =>
    have eq : a = b ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans slow))
      simp at hs
      exact hs
    obtain ⟨rfl,rfl⟩ := eq
    exact Or.inr ⟨member,premise⟩
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ => cases label.symm.trans startup

theorem echo_certificates_agree
    {F : History P (signature V).EventType}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) {M : Model (signature V) P}
    (rules : Rules F M.learner κ B learners code tag M.history)
    (valid : EnvOK (symbols 0).toBase M)
    {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    {d e : World P (signature V).EventType} (hd : d ∈ M.history.val) (he : e ∈ M.history.val)
    (left : HBB4.HasCert M.learner a d (echoAtom tag c v))
    (right : HBB4.HasCert M.learner b e (echoAtom tag c u)) : v = u := by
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
  · exact (echo_rule fresh rules tM tl).2.2.2 s before (sp.trans tp.symm) v sl
  · exact ((echo_rule fresh rules sM sl).2.2.2 t after (tp.trans sp.symm) u tl).symm
  · subst t
    exact (echo_injective (sl.symm.trans tl)).2

theorem ready_cert_has_echo_cert
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {d : World P (signature V).EventType} (hd : d ∈ H.val) {a v : V}
    (cert : HBB4.HasCert T a d (readyAtom tag c v)) :
    ∃ e ∈ H.val, ∃ b ∈ learners, code.key b = some c ∧ HBB4.HasCert T b e (echoAtom tag c v) := by
  obtain ⟨Q,hQ,quorum⟩ := cert
  obtain ⟨q,hq,_⟩ := (T a).pairwiseInter hQ hQ
  obtain ⟨e,he,_,label⟩ := quorum q hq
  have eH := H.time_subset hd e he
  obtain ⟨b,member,key,echo⟩ := ready_rule fresh rules eH label
  exact ⟨e,eH,b,member,key,echo⟩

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
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u := by
  obtain ⟨d,hd,dl⟩ := left
  obtain ⟨e,he,el⟩ := right
  have dLabel := (ofEvent_iff.mp dl).1
  have eLabel := (ofEvent_iff.mp el).1
  have related : code.Related a b := by
    let p : P := Classical.ofNonempty
    apply (rows M valid p a b).mp
    have old := edge p
    change corrOf (symbols 0).toBase M p M.history.val a b at old
    rwa [valid.2.2] at old
  obtain ⟨c,ac,bc⟩ := related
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
    have info := echo_rule fresh rules wM label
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
  rcases slow_rule rules hd dLabel with dF | ⟨_,dPrem⟩ <;>
    rcases slow_rule rules he eLabel with eF | ⟨_,ePrem⟩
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
  · obtain ⟨w,hw,l,_,_,cert⟩ := ready_cert_has_echo_cert fresh rules he (active bc ePrem)
    exact old_late hd hw dF dLabel ac ⟨l,cert⟩
  · obtain ⟨w,hw,l,_,_,cert⟩ := ready_cert_has_echo_cert fresh rules hd (active ac dPrem)
    exact (old_late he hw eF eLabel bc ⟨l,cert⟩).symm
  · obtain ⟨w,hw,l,_,lc,wc⟩ := ready_cert_has_echo_cert fresh rules hd (active ac dPrem)
    obtain ⟨z,hz,f,_,fc,zc⟩ := ready_cert_has_echo_cert fresh rules he (active bc ePrem)
    have modelRules : Rules F M.learner κ B learners code tag M.history := valid.2.1.symm ▸ rules
    have edge' : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) l f := by
      intro p
      change corrOf (symbols 0).toBase M p M.history.val l f
      rw [valid.2.2]
      exact (rows M valid p l f).mpr ⟨c,lc,fc⟩
    exact echo_certificates_agree fresh modelRules valid.1.1.correlationSeq edge' hw hz
      (valid.2.1.symm ▸ wc) (valid.2.1.symm ▸ zc)

/-- info: 'ModalDistribution.LowerBound.SeedClass.Fast.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreement

end ModalDistribution.LowerBound.SeedClass.Fast
