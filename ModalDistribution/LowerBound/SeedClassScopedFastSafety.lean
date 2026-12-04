import ModalDistribution.LowerBound.SeedClassScopedParameters
import ModalDistribution.LowerBound.ExposureProfileOrder
import ModalDistribution.LowerBound.SeedClassFastSafety

/-! # Global agreement when only protected and active rows are fixed

The tuple permissions are exactly `SeedClass.Fast.Rules`. Early deliveries at
uncoded learners are checked against the original correlation of their two
cones. Every newly generated slow delivery targets a protected learner.
-/

namespace ModalDistribution.LowerBound.SeedClass.Scoped.Fast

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
    (rules : SeedClass.Fast.Rules F T κ B learners code tag M.history)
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
    have info := SeedClass.Fast.echo_rule fresh rules wM label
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
  rcases SeedClass.Fast.slow_rule rules hd dLabel with dF | ⟨_,dPrem⟩ <;>
    rcases SeedClass.Fast.slow_rule rules he eLabel with eF | ⟨_,ePrem⟩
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
  · obtain ⟨w,hw,l,_,_,cert⟩ := SeedClass.Fast.ready_cert_has_echo_cert fresh rules he (active bc ePrem)
    exact old_late hd hw dF dLabel ac ⟨l,cert⟩
  · obtain ⟨w,hw,l,_,_,cert⟩ := SeedClass.Fast.ready_cert_has_echo_cert fresh rules hd (active ac dPrem)
    exact (old_late he hw eF eLabel bc ⟨l,cert⟩).symm
  · obtain ⟨w,hw,l,_,lc,wc⟩ := SeedClass.Fast.ready_cert_has_echo_cert fresh rules hd (active ac dPrem)
    obtain ⟨z,hz,f,_,fc,zc⟩ := SeedClass.Fast.ready_cert_has_echo_cert fresh rules he (active bc ePrem)
    have modelRules : SeedClass.Fast.Rules F M.learner κ B learners code tag M.history := valid.2.1.symm ▸ rules
    have edge' : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) l f := by
      intro p
      change corrOf (symbols 0).toBase M p M.history.val l f
      rw [valid.2.2]
      exact rows M valid p l f ⟨c,lc,fc⟩
    exact SeedClass.Fast.echo_certificates_agree fresh modelRules valid.1.1.correlationSeq edge' hw hz
      (valid.2.1.symm ▸ wc) (valid.2.1.symm ▸ zc)


theorem agreement
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (fresh : Fresh F tag) (early : OriginalSeedAgreement F T κ B)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (rows : FixedRowsOn T κ B learners code)
    {M : Model (signature V) P}
    (rules : SeedClass.Fast.Rules F T κ B learners code tag M.history)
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
  rcases SeedClass.Fast.slow_rule rules hd dLabel with dF | ⟨dProtected,_⟩
  · rcases SeedClass.Fast.slow_rule rules he eLabel with eF | ⟨eProtected,_⟩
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

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.Fast.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreement

theorem related_of_edge
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V} {learners : Set V}
    (rows : FixedRowsOn T κ B learners code) {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {a b : V} (member : a ∈ learners) (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b) :
    code.Related a b := by
  let p : P := Classical.ofNonempty
  apply (rows.protected valid p member).mp
  have corr := edge p
  change corrOf (symbols 0).toBase M p M.history.val a b at corr
  rwa [valid.2.2] at corr

theorem sequential_in_class_quorum
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V}
    (rows : SoundRows T κ B code) {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {a : V} {c : Nat} (key : code.key a = some c) {Q : Set P} (quorum : Q ∈ (T a).quorums) :
    ∃ p ∈ Q, isSequential p M.history.val := by
  let observer : P := Classical.ofNonempty
  have corr : Correlated M (symbols 0).correlationSymb (finalWorld M observer) a a := by
    change corrOf (symbols 0).toBase M observer M.history.val a a
    rw [valid.2.2]
    exact rows M valid observer a a ⟨c,key,key⟩
  obtain ⟨p,hp,seq⟩ := (sat_diamond_pair_iff M (finalWorld M observer) a a Formula.seq).mp
    (valid.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) corr)
    Q (valid.2.1.symm ▸ quorum) Q (valid.2.1.symm ▸ quorum)
  exact ⟨p,hp.1,seq⟩

theorem fast_agreement
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (clean : SeedClass.Fast.Clean F) (fresh : Fresh F tag)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants) (rows : FixedRowsOn T κ B learners code)
    {M : Model (signature V) P} (rules : SeedClass.Fast.Rules F T κ B learners code tag M.history)
    (valid : Environment B T κ 0 M) {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (left : Occurs M ((symbols 0).deliverFast a v)) (right : Occurs M ((symbols 0).deliver b u)) : v = u := by
  obtain ⟨d,hd,dl⟩ := left
  have label := (ofEvent_iff.mp dl).1
  have inLearners := (SeedClass.Fast.fast_rule clean rules hd label).1
  obtain ⟨c,keyA,keyB⟩ := related_of_edge rows valid inLearners edge
  obtain ⟨Q,hQ⟩ := (T a).nonempty
  obtain ⟨p,_,seq⟩ := sequential_in_class_quorum rows.sound valid keyA hQ
  rcases occurs_deliver_iff.mp right with slow | fast
  · obtain ⟨e,he,el⟩ := slow
    have eLabel := (ofEvent_iff.mp el).1
    rcases SeedClass.Fast.slow_rule rules he eLabel with old | ⟨_,premise⟩
    · obtain ⟨s,hs,_,sl⟩ := SeedClass.Fast.fast_public_echo clean rules seq hd label
      apply safe_agrees_with_seed exposure stable participants allP (M.history.time_subset hs)
        (ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
          rfl (PaddedEcho.run_corr ..) (fun _ => id))
        ((SeedClass.Fast.public_rule clean rules hs sl).2.1 a inLearners) _ old he eLabel
      intro q
      have corr := edge q
      change corrOf (symbols 0).toBase M q M.history.val a b at corr
      rwa [valid.2.2] at corr
    · have cert : HBB4.HasCert T b e (readyAtom tag c u) := by
        rcases premise with ⟨none,_⟩ | ⟨k,key,cert⟩
        · rw [keyB] at none
          cases none
        · obtain rfl := Option.some.inj (keyB.symm.trans key)
          exact cert
      obtain ⟨w,hw,f,_,keyF,R,hR,members⟩ := SeedClass.Fast.ready_cert_has_echo_cert fresh rules he cert
      obtain ⟨q,hq,seqQ⟩ := sequential_in_class_quorum rows.sound valid keyF hR
      obtain ⟨s,hs,author,sl⟩ := members q hq
      exact SeedClass.Fast.public_private_agree clean fresh rules seqQ (SeedClass.Fast.fast_public_echo clean rules seqQ hd label)
        ⟨s,M.history.time_subset hw s hs,author,sl⟩
  · obtain ⟨e,he,el⟩ := fast
    exact SeedClass.Fast.public_echoes_agree clean rules seq (SeedClass.Fast.fast_public_echo clean rules seq hd label)
      (SeedClass.Fast.fast_public_echo clean rules seq he (ofEvent_iff.mp el).1)


/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.Fast.fast_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_agreement

end ModalDistribution.LowerBound.SeedClass.Scoped.Fast
