import ModalDistribution.LowerBound.SeedClassScopedParameters
import ModalDistribution.LowerBound.ExposureProfileOrder

/-! # Global agreement when only protected and active rows are fixed

The tuple permissions are exactly `SeedClass.Rules`. Early deliveries at
uncoded learners are checked against the original correlation of their two
cones. Every newly generated slow delivery targets a protected learner.
-/

namespace ModalDistribution.LowerBound.SeedClass.Scoped

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem agreement_related
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (fresh : Fresh F tag) (early : OriginalSeedAgreement F T κ B)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rows : SoundRows T κ B code)
    {M : Model (signature V) P}
    (rules : Rules F T κ B learners code tag M.history)
    (valid : Environment B T κ 0 M)
    {a b v u : V} (related : code.Related a b)
    (left : Occurs M ((symbols 0).toBase.deliver a v))
    (right : Occurs M ((symbols 0).toBase.deliver b u)) : v = u := by
  obtain ⟨d,hd,dl⟩ := left
  obtain ⟨e,he,el⟩ := right
  have dLabel := (ofEvent_iff.mp dl).1
  have eLabel := (ofEvent_iff.mp el).1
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
      (fun p => rows _ envRun p _ _ ⟨c,code.anchor_key c info.1,key⟩)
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
  · apply early.to_class rows d dF e eF a b v u dLabel eLabel ⟨c,ac,bc⟩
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
      exact rows M valid p l f ⟨c,lc,fc⟩
    exact echo_certificates_agree fresh modelRules valid.1.1.correlationSeq edge' hw hz
      (valid.2.1.symm ▸ wc) (valid.2.1.symm ▸ zc)


theorem agreement
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (fresh : Fresh F tag) (early : OriginalSeedAgreement F T κ B)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rows : FixedRowsOn T κ B learners code)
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
  have corr (p : P) : κ p M.history.val a b := by
    have old := edge p
    change corrOf (symbols 0).toBase M p M.history.val a b at old
    rwa [valid.2.2] at old
  let p : P := Classical.ofNonempty
  rcases slow_rule rules hd dLabel with dF | ⟨dProtected,_⟩
  · rcases slow_rule rules he eLabel with eF | ⟨eProtected,_⟩
    · let G := unionHist (coneHist F d dF) (coneHist F e eF)
      have within : G.val ⊆ M.history.val := by
        intro w hw
        rcases mem_unionHist.mp hw with dw | ew
        · rcases mem_coneHist.mp dw with rfl | before
          · exact hd
          · exact M.history.time_subset hd w before
        · rcases mem_coneHist.mp ew with rfl | before
          · exact he
          · exact M.history.time_subset he w before
      have keep (q : P) : isSequential q M.history.val → isSequential q G.val :=
        isSequential_of_events_in (fun w hw _ => within w hw)
      apply early d dF e eF a b v u dLabel eLabel
      · exact ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
          rfl (PaddedEcho.run_corr ..) keep
      · intro q
        exact ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
          valid keep q q (corr q)
    · exact agreement_related fresh early exposure stable participants allP rows.sound rules valid
        ((rows.right valid p (Or.inl eProtected)).mp (corr p)) ⟨d,hd,dl⟩ ⟨e,he,el⟩
  · exact agreement_related fresh early exposure stable participants allP rows.sound rules valid
      ((rows.protected valid p dProtected).mp (corr p)) ⟨d,hd,dl⟩ ⟨e,he,el⟩

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreement

end ModalDistribution.LowerBound.SeedClass.Scoped
