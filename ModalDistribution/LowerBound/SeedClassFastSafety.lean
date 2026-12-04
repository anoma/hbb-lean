import ModalDistribution.LowerBound.SeedClassFastRules

/-! # Agreement of public fast delivery with class-specific slow delivery -/

namespace ModalDistribution.LowerBound.SeedClass.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedExtension ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem echo_public_ne
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some (echoAtom tag c v)) : PublicNE w v := by
  cases rules w mem _ label with
  | seed old => exact ((fresh w old c v).1 label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo k u echo _ _ _ _ _ _ ne =>
    obtain ⟨rfl,rfl⟩ := echo_injective (label.symm.trans echo)
    exact ne
  | ready k u ready _ _ => exact (echo_ne_ready tag c k v u (label.symm.trans ready)).elim
  | slow a u slow _ _ _ => cases label.symm.trans slow
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ =>
    have args := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans startup))
    change [v] = [] at args
    cases args

theorem public_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (clean : Clean F) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {v : V}
    (label : w.event = .some ⟨.echo,[v]⟩) :
    PaddedEcho.Proposed w.time v ∧
      (∀ b ∈ learners, Safe F ⟨w.time,H.time_hered mem⟩ T κ B b v) ∧
      PublicEchoNE tag code w v := by
  cases rules w mem _ label with
  | seed old => exact ((clean w old).1 v label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo c u echo _ _ _ _ _ _ _ => cases label.symm.trans echo
  | ready c u ready _ _ => cases label.symm.trans ready
  | slow a u slow _ _ _ => cases label.symm.trans slow
  | publicEcho u pub proposed _ safe ne =>
    have same : v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans pub))
      simp at hs
      exact hs
    subst u
    exact ⟨proposed,safe,ne⟩
  | fast a u fast _ _ => cases label.symm.trans fast
  | startup startup _ => cases label.symm.trans startup

theorem fast_rule
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (clean : Clean F) (rules : Rules F T κ B learners code tag H)
    {w : World P (signature V).EventType} (mem : w ∈ H.val) {a v : V}
    (label : w.event = .some ⟨.deliverFast,[a,v]⟩) : a ∈ learners ∧ CanFast w.time v := by
  cases rules w mem _ label with
  | seed old => exact ((clean w old).2 a v label).elim
  | proposal u prop => cases label.symm.trans prop
  | echo c u echo _ _ _ _ _ _ _ => cases label.symm.trans echo
  | ready c u ready _ _ => cases label.symm.trans ready
  | slow b u slow _ _ _ => cases label.symm.trans slow
  | publicEcho u pub _ _ _ _ => cases label.symm.trans pub
  | fast b u fast member guard =>
    have same : a = b ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans fast))
      simp at hs
      exact hs
    obtain ⟨rfl,rfl⟩ := same
    exact ⟨member,guard⟩
  | startup startup _ => cases label.symm.trans startup

theorem public_echoes_agree
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (clean : Clean F) (rules : Rules F T κ B learners code tag H)
    {p : P} (sequential : isSequential p H.val) {v u : V}
    (left : HubFast.OwnEcho p H.val v) (right : HubFast.OwnEcho p H.val u) : v = u := by
  obtain ⟨s,hs,sp,sl⟩ := left
  obtain ⟨t,ht,tp,tl⟩ := right
  rcases sequential s t hs ht sp tp with before | after | same
  · exact (public_rule clean rules ht tl).2.2 s before (sp.trans tp.symm) v (Or.inl sl)
  · exact ((public_rule clean rules hs sl).2.2 t after (tp.trans sp.symm) u (Or.inl tl)).symm
  · subst t
    have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (sl.symm.trans tl))
    simp at hs
    exact hs

theorem public_private_agree
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag c : Nat}
    (clean : Clean F) (fresh : Fresh F tag) (rules : Rules F T κ B learners code tag H)
    {p : P} (sequential : isSequential p H.val) {v u : V}
    (left : HubFast.OwnEcho p H.val v)
    (right : ∃ t ∈ H.val, t.place = p ∧ t.event = .some (echoAtom tag c u)) : v = u := by
  obtain ⟨s,hs,sp,sl⟩ := left
  obtain ⟨t,ht,tp,tl⟩ := right
  rcases sequential s t hs ht sp tp with before | after | same
  · exact echo_public_ne fresh rules ht tl s before (sp.trans tp.symm) v sl
  · exact ((public_rule clean rules hs sl).2.2 t after (tp.trans sp.symm) u
      (Or.inr ⟨c,(echo_rule fresh rules ht tl).1,tl⟩)).symm
  · subst t
    cases sl.symm.trans tl

theorem fast_public_echo
    {F H : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (clean : Clean F) (rules : Rules F T κ B learners code tag H)
    {p : P} (sequential : isSequential p H.val)
    {d : World P (signature V).EventType} (hd : d ∈ H.val) {a v : V}
    (label : d.event = .some ⟨.deliverFast,[a,v]⟩) : HubFast.OwnEcho p H.val v := by
  obtain ⟨e,he,author,el⟩ := (fast_rule clean rules hd label).2 p
    (isSequential_of_events_in (fun w hw _ => H.time_subset hd w hw) sequential)
  exact ⟨e,H.time_subset hd e he,author,el⟩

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

theorem sequential_in_class_quorum
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V}
    (rows : FixedRows T κ B code) {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    {a : V} {c : Nat} (key : code.key a = some c) {Q : Set P} (quorum : Q ∈ (T a).quorums) :
    ∃ p ∈ Q, isSequential p M.history.val := by
  let observer : P := Classical.ofNonempty
  have corr : Correlated M (symbols 0).correlationSymb (finalWorld M observer) a a := by
    change corrOf (symbols 0).toBase M observer M.history.val a a
    rw [valid.2.2]
    exact (rows M valid observer a a).mpr ⟨c,key,key⟩
  obtain ⟨p,hp,seq⟩ := (sat_diamond_pair_iff M (finalWorld M observer) a a Formula.seq).mp
    (valid.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) corr)
    Q (valid.2.1.symm ▸ quorum) Q (valid.2.1.symm ▸ quorum)
  exact ⟨p,hp.1,seq⟩

theorem fast_agreement
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {learners : Set V} {code : Code V} {tag : Nat}
    (clean : Clean F) (fresh : Fresh F tag)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants) (rows : FixedRows T κ B code)
    {M : Model (signature V) P} (rules : Rules F T κ B learners code tag M.history)
    (valid : Environment B T κ 0 M) {a b v u : V}
    (edge : ∀ p, Correlated M (symbols 0).correlationSymb (finalWorld M p) a b)
    (left : Occurs M ((symbols 0).deliverFast a v)) (right : Occurs M ((symbols 0).deliver b u)) : v = u := by
  obtain ⟨c,keyA,keyB⟩ := related_of_edge rows valid edge
  obtain ⟨d,hd,dl⟩ := left
  have label := (ofEvent_iff.mp dl).1
  have inLearners := (fast_rule clean rules hd label).1
  obtain ⟨Q,hQ⟩ := (T a).nonempty
  obtain ⟨p,_,seq⟩ := sequential_in_class_quorum rows valid keyA hQ
  rcases occurs_deliver_iff.mp right with slow | fast
  · obtain ⟨e,he,el⟩ := slow
    have eLabel := (ofEvent_iff.mp el).1
    rcases slow_rule rules he eLabel with old | ⟨_,premise⟩
    · obtain ⟨s,hs,_,sl⟩ := fast_public_echo clean rules seq hd label
      apply safe_agrees_with_seed exposure stable participants allP (M.history.time_subset hs)
        (ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
          rfl (PaddedEcho.run_corr ..) (fun _ => id))
        ((public_rule clean rules hs sl).2.1 a inLearners) _ old he eLabel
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
      obtain ⟨w,hw,f,_,keyF,R,hR,members⟩ := ready_cert_has_echo_cert fresh rules he cert
      obtain ⟨q,hq,seqQ⟩ := sequential_in_class_quorum rows valid keyF hR
      obtain ⟨s,hs,author,sl⟩ := members q hq
      exact public_private_agree clean fresh rules seqQ (fast_public_echo clean rules seqQ hd label)
        ⟨s,M.history.time_subset hw s hs,author,sl⟩
  · obtain ⟨e,he,el⟩ := fast
    exact public_echoes_agree clean rules seq (fast_public_echo clean rules seq hd label)
      (fast_public_echo clean rules seq he (ofEvent_iff.mp el).1)

/-- info: 'ModalDistribution.LowerBound.SeedClass.Fast.fast_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_agreement

end ModalDistribution.LowerBound.SeedClass.Fast
