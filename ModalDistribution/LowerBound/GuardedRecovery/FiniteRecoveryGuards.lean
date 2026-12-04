import ModalDistribution.LowerBound.GuardedRecovery.FiniteRecoveryExecutable

/-! # Executable ranked guards with a parameterized echo certificate

The private and public-echo compilers use the same ranked handoff rules.
Only their echo-root and current echo-certificate predicates differ. These
checkers expose those two computations as parameters and prove exact finite
specifications for the remaining recovery conditions.
-/

namespace ModalDistribution.LowerBound.FiniteRecoveryExecutable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery (Band)
open ExposureSeedFiniteTest (liveLists liveLists_within liveLists_complete_on)
open HBB4.FrozenRecovery.Concrete (View view Matches Seen Own Cert signs Code)
open ExposureProfileEnvironment (Table QuorumBasis fromTable rowCheck)
open SeedReady.Executable (labelCheck labelCheck_spec proposedCheck proposedCheck_spec)
open scoped Formula PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def triggerLabel (code : Code V) (tag : Nat) (C : Set V) (a : V) : (signature V).EventType :=
  ⟨.vote (tag+4*code.index C),[a]⟩
def sealLabel (code : Code V) (tag : Nat) (C : Set V) : (signature V).EventType :=
  ⟨.vote (tag+4*code.index C+1),[]⟩
def echoRLabel (code : Code V) (tag : Nat) (C : Set V) (v : V) : (signature V).EventType :=
  ⟨.vote (tag+4*code.index C+2),[v]⟩
def readyRLabel (code : Code V) (tag : Nat) (C : Set V) (v : V) : (signature V).EventType :=
  ⟨.vote (tag+4*code.index C+3),[v]⟩

def CodeMatch (values : List V) (code : Code V) : Prop :=
  ∀ C, code.index C = HBB4.FrozenRecovery.FiniteTags.encode values C

omit [DecidableEq P] [DecidableEq V] in
theorem tagged_atoms (values : List V) (code : Code V) (matching : CodeMatch values code)
    (tag : Nat) (mask : Mask V) (a : V) :
    triggerAtom values tag mask a = triggerLabel code tag (asSet mask) a ∧
    sealAtom values tag mask = sealLabel code tag (asSet mask) ∧
    echoRAtom values tag mask a = echoRLabel code tag (asSet mask) a ∧
    readyRAtom values tag mask a = readyRLabel code tag (asSet mask) a := by
  have index := matching (asSet mask)
  simp only [triggerAtom,triggerLabel,sealAtom,sealLabel,echoRAtom,echoRLabel,readyRAtom,readyRLabel,
    index,encodeMask_spec,true_and]

def inputCheck (values : List V) (h : PreHistory P (signature V).EventType) (v : V) : Bool :=
  proposedCheck h v || decide (∃ x ∈ values, ∃ y ∈ values,
    x ≠ y ∧ proposedCheck h x = true ∧ proposedCheck h y = true)

theorem inputCheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (h : PreHistory P (signature V).EventType) (v : V) :
    inputCheck values h v = true ↔ GuardedLearner.Input h v := by
  simp only [inputCheck,Bool.or_eq_true,decide_eq_true_eq,proposedCheck_spec,GuardedLearner.Input]
  constructor
  · rintro (proposal | ⟨x,_,y,_,different,px,py⟩)
    · exact Or.inl proposal
    · exact Or.inr ⟨x,y,different,px,py⟩
  · rintro (proposal | ⟨x,y,different,px,py⟩)
    · exact Or.inl proposal
    · exact Or.inr ⟨x,allV x,y,allV y,different,px,py⟩

def SupportSem (B : V → Nat) (Root : V → V → W P V → Prop)
    (band : Band) (a v : V) (w : W P V) : Prop :=
  match band with
  | .direct => Matches ⟨.vote (B a-1),[a,v]⟩ w ∧ Root a v w
  | .high => Matches ⟨.vote (B a-1+1),[a,v]⟩ w

def supportCheck (B : V → Nat) (rootCheck : V → V → W P V → Bool)
    (band : Band) (a v : V) (w : W P V) : Bool :=
  match band with
  | .direct => labelCheck w ⟨.vote (B a-1),[a,v]⟩ && rootCheck a v w
  | .high => labelCheck w ⟨.vote (B a-1+1),[a,v]⟩

theorem supportCheck_spec (B : V → Nat) (Root : V → V → W P V → Prop)
    (rootCheck : V → V → W P V → Bool)
    (rootSpec : ∀ a v w, rootCheck a v w = true ↔ Root a v w)
    (band : Band) (a v : V) (w : W P V) :
    supportCheck B rootCheck band a v w = true ↔ SupportSem B Root band a v w := by
  cases band <;> simp only [supportCheck,SupportSem,Bool.and_eq_true,labelCheck_spec,rootSpec,Matches]

omit [DecidableEq P] [DecidableEq V] in
theorem SupportSem.nonnull {B : V → Nat} {Root : V → V → W P V → Prop}
    {band : Band} {a v : V} {w : W P V} (support : SupportSem B Root band a v w) : w.event ≠ † := by
  cases band with
  | direct => rw [support.1]; exact fun impossible => nomatch impossible
  | high => rw [support]; exact fun impossible => nomatch impossible

def ReportedSem (B : V → Nat) (Root : V → V → W P V → Prop) (C : Set V)
    (reports : Set (W P V)) (band : Band) (v : V) : Prop :=
  ∃ t ∈ reports, ∃ e, e ≪ t ∧ e.place = t.place ∧ ∃ a ∈ C, SupportSem B Root band a v e

def reportedCheck (values : List V) (B : V → Nat) (rootCheck : V → V → W P V → Bool)
    (mask : Mask V) (reports : List (W P V)) (band : Band) (v : V) : Bool :=
  decide (∃ t ∈ reports, ∃ e ∈ t.time.toList, e.place = t.place ∧
    ∃ a ∈ values, mask a = true ∧ supportCheck B rootCheck band a v e = true)

theorem reportedCheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (B : V → Nat) (Root : V → V → W P V → Prop) (rootCheck : V → V → W P V → Bool)
    (rootSpec : ∀ a v w, rootCheck a v w = true ↔ Root a v w)
    (mask : Mask V) (reports : List (W P V)) (band : Band) (v : V) :
    reportedCheck values B rootCheck mask reports band v = true ↔
      ReportedSem B Root (asSet mask) (fun w => w ∈ reports) band v := by
  simp only [reportedCheck,decide_eq_true_eq,mem_toList,supportCheck_spec B Root rootCheck rootSpec]
  constructor
  · rintro ⟨t,member,e,before,author,a,_,inside,support⟩
    exact ⟨t,member,e,before,author,a,inside,support⟩
  · rintro ⟨t,member,e,before,author,a,inside,support⟩
    exact ⟨t,member,e,before,author,a,allV a,inside,support⟩

def HandoffSem (T : Topology (signature V) P) (B : V → Nat)
    (Root : V → V → W P V → Prop) (code : Code V) (tag : Nat)
    (x : View P V) (C : Set V) (v : V) : Prop :=
  ∃ reports : Set (W P V),
    (∀ t ∈ reports, t ∈ x.evidence ∧ Matches (sealLabel code tag C) t) ∧
    (∃ a ∈ C, signs T a reports) ∧
    (ReportedSem B Root C reports .high v ∨
      ((∀ u, ¬ ReportedSem B Root C reports .high u) ∧ ReportedSem B Root C reports .direct v))

def handoffCheck (values : List V) (bases : V → List (List P)) (B : V → Nat) (tag : Nat)
    (rootCheck : V → V → W P V → Bool) (h : PreHistory P (signature V).EventType)
    (mask : Mask V) (v : V) : Bool :=
  (liveLists h.toList).any fun reports =>
    decide ((∀ t ∈ reports, labelCheck t (sealAtom values tag mask) = true) ∧
      (∃ a ∈ values, mask a = true ∧ signsCheck bases reports a (fun _ => true) = true) ∧
      (reportedCheck values B rootCheck mask reports .high v = true ∨
        ((∀ u ∈ values, reportedCheck values B rootCheck mask reports .high u ≠ true) ∧
          reportedCheck values B rootCheck mask reports .direct v = true)))

theorem handoffCheck_spec (T : Topology (signature V) P)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (B : V → Nat)
    (Root : V → V → W P V → Prop) (rootCheck : V → V → W P V → Bool)
    (rootSpec : ∀ a v w, rootCheck a v w = true ↔ Root a v w)
    (code : Code V) (matching : CodeMatch values code) (tag : Nat)
    (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType)
    (mask : Mask V) (v : V) :
    handoffCheck values bases B tag rootCheck h mask v = true ↔
      HandoffSem T B Root code tag (view κ p h) (asSet mask) v := by
  simp only [handoffCheck,List.any_eq_true,decide_eq_true_eq,labelCheck_spec,Ne,
    (tagged_atoms values code matching tag mask v).2.1,
    reportedCheck_spec values allV B Root rootCheck rootSpec,signsCheck_spec T bases basis,
    and_true]
  constructor
  · rintro ⟨reports,listed,seals,quorum,priority⟩
    refine ⟨fun w => w ∈ reports,?_,?_,?_⟩
    · intro t member
      have label := seals t member
      refine ⟨⟨mem_toList.mp (liveLists_within h.toList listed t member),?_⟩,label⟩
      rw [label]
      exact fun impossible => nomatch impossible
    · obtain ⟨a,_,inside,signed⟩ := quorum
      exact ⟨a,inside,signed⟩
    · rcases priority with high | ⟨none,direct⟩
      · exact Or.inl high
      · exact Or.inr ⟨fun u => none u (allV u),direct⟩
  · rintro ⟨reports,seals,quorum,priority⟩
    obtain ⟨listed,member,same⟩ := liveLists_complete_on h.toList reports
      (fun t ht => mem_toList.mpr (seals t ht).1.1)
    have equal : (fun w => w ∈ listed) = reports := funext fun w => propext (same w)
    refine ⟨listed,member,?_,?_,?_⟩
    · intro t ht
      exact (seals t ((same t).mp ht)).2
    · obtain ⟨a,inside,signed⟩ := quorum
      exact ⟨a,allV a,inside,equal ▸ signed⟩
    · rw [equal]
      rcases priority with high | ⟨none,direct⟩
      · exact Or.inl high
      · exact Or.inr ⟨fun u _ => none u,direct⟩

def relatedVoteCheck (values : List V) (table : Table P V)
    (h : PreHistory P (signature V).EventType) (p : P) (a v : V) (rankOK : Nat → Bool) : Bool :=
  decide (∃ b ∈ values, ∃ n ∈ ranks h,
    rankOK n = true ∧ rowCheck table p h a b = true ∧ seenCheck h ⟨.vote n,[b,v]⟩ = true)

theorem relatedVoteCheck_spec (values : List V) (allV : ∀ v, v ∈ values) (table : Table P V)
    (h : PreHistory P (signature V).EventType) (p : P) (a v : V) (rankOK : Nat → Bool) :
    relatedVoteCheck values table h p a v rankOK = true ↔
      ∃ b n, rankOK n = true ∧ fromTable table p h a b ∧
        Seen (view (fromTable table) p h) ⟨.vote n,[b,v]⟩ := by
  simp only [relatedVoteCheck,decide_eq_true_eq,seenCheck_spec (fromTable table) p]
  constructor
  · rintro ⟨b,_,n,_,rank,edge,seen⟩
    exact ⟨b,n,rank,edge,seen⟩
  · rintro ⟨b,n,rank,edge,seen⟩
    exact ⟨b,allV b,n,rank_mem_of_seen (fromTable table) p h b v n seen,rank,edge,seen⟩

def VoteSem (T : Topology (signature V) P) (B : V → Nat) (EchoCert : V → V → Prop)
    (code : Code V) (tag : Nat) (p : P) (x : View P V) (a v : V) (n : Nat) : Prop :=
  (match n with
   | 0 => EchoCert a v ∨ ∃ b m, x.row a b ∧ Seen x ⟨.vote m,[b,v]⟩
   | m+1 => Cert T x a ⟨.vote m,[a,v]⟩) ∧
  (∀ b u, Own x p ⟨.vote n,[b,u]⟩ → x.row a b → u ≠ v →
    ∃ c m, n < m ∧ x.row a c ∧ Seen x ⟨.vote m,[c,v]⟩) ∧
  ∀ C, a ∈ C → Own x p (sealLabel code tag C) →
    n ≠ B a-1+1 ∧ (n = B a-1 → ¬ EchoCert a v)

def voteCheck (values : List V) (bases : V → List (List P)) (table : Table P V)
    (B : V → Nat) (tag : Nat) (echoCert : V → V → Bool)
    (h : PreHistory P (signature V).EventType) (p : P) (a v : V) (n : Nat) : Bool :=
  (match n with
    | 0 => echoCert a v || relatedVoteCheck values table h p a v (fun _ => true)
    | m+1 => certCheck bases h a ⟨.vote m,[a,v]⟩) &&
    (decide (∀ b ∈ values, ∀ u ∈ values, ownCheck h p ⟨.vote n,[b,u]⟩ = true →
      rowCheck table p h a b = true → u ≠ v →
      relatedVoteCheck values table h p a v (fun m => decide (n < m)) = true) &&
    (masks values).all fun mask => decide (mask a = true →
      ownCheck h p (sealAtom values tag mask) = true →
      n ≠ B a-1+1 ∧ (n = B a-1 → echoCert a v ≠ true)))

theorem voteCheck_spec (T : Topology (signature V) P)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (code : Code V) (matching : CodeMatch values code)
    (tag : Nat) (EchoCert : V → V → Prop) (echoCert : V → V → Bool)
    (echoSpec : ∀ a v, echoCert a v = true ↔ EchoCert a v)
    (h : PreHistory P (signature V).EventType) (p : P) (a v : V) (n : Nat) :
    voteCheck values bases table B tag echoCert h p a v n = true ↔
      VoteSem T B EchoCert code tag p (view (fromTable table) p h) a v n := by
  have seals (mask : Mask V) : sealAtom values tag mask = sealLabel code tag (asSet mask) :=
    (tagged_atoms values code matching tag mask v).2.1
  have first : (match n with
      | 0 => echoCert a v || relatedVoteCheck values table h p a v (fun _ => true)
      | m+1 => certCheck bases h a ⟨.vote m,[a,v]⟩) = true ↔
      (match n with
      | 0 => EchoCert a v ∨ ∃ b m, (view (fromTable table) p h).row a b ∧
          Seen (view (fromTable table) p h) ⟨.vote m,[b,v]⟩
      | m+1 => Cert T (view (fromTable table) p h) a ⟨.vote m,[a,v]⟩) := by
    cases n with
    | zero =>
        simp only [Bool.or_eq_true,echoSpec,relatedVoteCheck_spec values allV, true_and]
        rfl
    | succ n => exact certCheck_spec T bases basis (fromTable table) p h a _
  simp only [voteCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,first,
    ownCheck_spec (fromTable table) p p,
    relatedVoteCheck_spec values allV,decide_eq_true_eq,seals,Ne,echoSpec,VoteSem]
  constructor
  · rintro ⟨initial,conflict,sealed⟩
    refine ⟨initial,fun b u => conflict b (allV b) u (allV u),?_⟩
    intro C member own
    obtain ⟨mask,listed,same⟩ := masks_complete values allV C
    subst C
    exact sealed mask listed member own
  · rintro ⟨initial,conflict,sealed⟩
    exact ⟨initial,fun b _ u _ => conflict b u,fun mask _ => sealed (asSet mask)⟩

def TriggerSem (B : V → Nat) (x : View P V) (C : Set V) (a : V) : Prop :=
  C = x.row a ∧ ∃ i j v u n k, i ∈ C ∧ j ∈ C ∧ v ≠ u ∧ B a-1 ≤ n ∧ B a-1 ≤ k ∧
    Seen x ⟨.vote n,[i,v]⟩ ∧ Seen x ⟨.vote k,[j,u]⟩

def triggerCheck (values : List V) (table : Table P V) (B : V → Nat)
    (h : PreHistory P (signature V).EventType) (p : P) (mask : Mask V) (a : V) : Bool :=
  decide ((∀ b ∈ values, mask b = rowCheck table p h a b) ∧
    ∃ i ∈ values, ∃ j ∈ values, ∃ v ∈ values, ∃ u ∈ values,
      ∃ n ∈ ranks h, ∃ k ∈ ranks h,
        mask i = true ∧ mask j = true ∧ v ≠ u ∧ B a-1 ≤ n ∧ B a-1 ≤ k ∧
          seenCheck h ⟨.vote n,[i,v]⟩ = true ∧ seenCheck h ⟨.vote k,[j,u]⟩ = true)

theorem triggerCheck_spec (values : List V) (allV : ∀ v, v ∈ values) (table : Table P V)
    (B : V → Nat) (h : PreHistory P (signature V).EventType) (p : P) (mask : Mask V) (a : V) :
    triggerCheck values table B h p mask a = true ↔
      TriggerSem B (view (fromTable table) p h) (asSet mask) a := by
  have row : (∀ b ∈ values, mask b = rowCheck table p h a b) ↔
      asSet mask = (view (fromTable table) p h).row a := by
    constructor
    · intro equal
      apply funext
      intro b
      apply propext
      change (mask b = true) ↔ (rowCheck table p h a b = true)
      rw [equal b (allV b)]
    · intro equal b _
      have same := congrFun equal b
      change (mask b = true) = (rowCheck table p h a b = true) at same
      cases hm : mask b <;> cases hr : rowCheck table p h a b <;> simp_all
  simp only [triggerCheck,decide_eq_true_eq,row,seenCheck_spec (fromTable table) p,TriggerSem]
  constructor
  · rintro ⟨equal,i,_,j,_,v,_,u,_,n,_,k,_,hi,hj,different,rn,rk,si,sj⟩
    exact ⟨equal,i,j,v,u,n,k,hi,hj,different,rn,rk,si,sj⟩
  · rintro ⟨equal,i,j,v,u,n,k,hi,hj,different,rn,rk,si,sj⟩
    exact ⟨equal,i,allV i,j,allV j,v,allV v,u,allV u,
      n,rank_mem_of_seen (fromTable table) p h i v n si,
      k,rank_mem_of_seen (fromTable table) p h j u k sj,hi,hj,different,rn,rk,si,sj⟩

def sealCheck (values : List V) (tag : Nat) (h : PreHistory P (signature V).EventType)
    (mask : Mask V) : Bool :=
  values.any fun a => seenCheck h (triggerAtom values tag mask a)

theorem sealCheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (code : Code V) (matching : CodeMatch values code) (tag : Nat)
    (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType)
    (mask : Mask V) :
    sealCheck values tag h mask = true ↔
      ∃ a, Seen (view κ p h) (triggerLabel code tag (asSet mask) a) := by
  have labels (a : V) := (tagged_atoms values code matching tag mask a).1
  simp only [sealCheck,List.any_eq_true,labels,seenCheck_spec κ p]
  exact ⟨fun ⟨a,_,seen⟩ => ⟨a,seen⟩,fun ⟨a,seen⟩ => ⟨a,allV a,seen⟩⟩

def recoveryNECheck (values : List V) (tag : Nat) (h : PreHistory P (signature V).EventType)
    (p : P) (mask : Mask V) (v : V) : Bool :=
  decide (∀ u ∈ values, ownCheck h p (echoRAtom values tag mask u) = true → v = u)

theorem recoveryNECheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (code : Code V) (matching : CodeMatch values code) (tag : Nat)
    (κ : Correlation (signature V) P) (observer p : P) (h : PreHistory P (signature V).EventType)
    (mask : Mask V) (v : V) :
    recoveryNECheck values tag h p mask v = true ↔
      ∀ u, Own (view κ observer h) p (echoRLabel code tag (asSet mask) u) → v = u := by
  have labels (u : V) := (tagged_atoms values code matching tag mask u).2.2.1
  simp only [recoveryNECheck,decide_eq_true_eq,labels,ownCheck_spec κ observer p]
  exact ⟨fun test u => test u (allV u),fun test u _ => test u⟩

def readyRCheck (values : List V) (bases : V → List (List P)) (tag : Nat)
    (h : PreHistory P (signature V).EventType) (mask : Mask V) (v : V) : Bool :=
  decide (∃ a ∈ values, mask a = true ∧ certCheck bases h a (echoRAtom values tag mask v) = true) ||
    seenCheck h (readyRAtom values tag mask v)

theorem readyRCheck_spec (T : Topology (signature V) P)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (code : Code V) (matching : CodeMatch values code) (tag : Nat)
    (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType)
    (mask : Mask V) (v : V) :
    readyRCheck values bases tag h mask v = true ↔
      (∃ a ∈ asSet mask, Cert T (view κ p h) a (echoRLabel code tag (asSet mask) v)) ∨
      Seen (view κ p h) (readyRLabel code tag (asSet mask) v) := by
  simp only [readyRCheck,Bool.or_eq_true,decide_eq_true_eq,
    (tagged_atoms values code matching tag mask v).2.2.1,
    (tagged_atoms values code matching tag mask v).2.2.2,
    certCheck_spec T bases basis κ p,seenCheck_spec κ p]
  constructor
  · rintro (⟨a,_,member,cert⟩ | seen)
    · exact Or.inl ⟨a,member,cert⟩
    · exact Or.inr seen
  · rintro (⟨a,member,cert⟩ | seen)
    · exact Or.inl ⟨a,allV a,member,cert⟩
    · exact Or.inr seen

def supportCertificateCheck (bases : V → List (List P)) (B : V → Nat)
    (rootCheck : V → V → W P V → Bool) (h : PreHistory P (signature V).EventType)
    (band : Band) (a v : V) : Bool :=
  signsCheck bases h.toList a (supportCheck B rootCheck band a v)

theorem supportCertificateCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (B : V → Nat)
    (Root : V → V → W P V → Prop) (rootCheck : V → V → W P V → Bool)
    (rootSpec : ∀ a v w, rootCheck a v w = true ↔ Root a v w)
    (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType)
    (band : Band) (a v : V) :
    supportCertificateCheck bases B rootCheck h band a v = true ↔
      signs T a (fun e => e ∈ (view κ p h).evidence ∧ SupportSem B Root band a v e) := by
  simp only [supportCertificateCheck,signsCheck_spec T bases basis,
    mem_toList,supportCheck_spec B Root rootCheck rootSpec]
  have same : (fun e : W P V => e ∈ h ∧ SupportSem B Root band a v e) =
      (fun e => e ∈ (view κ p h).evidence ∧ SupportSem B Root band a v e) := by
    funext e
    apply propext
    exact ⟨fun ⟨member,support⟩ => ⟨⟨member,support.nonnull⟩,support⟩,
      fun ⟨member,support⟩ => ⟨member.1,support⟩⟩
  rw [same]

def DeliverySem (T : Topology (signature V) P) (B : V → Nat)
    (Root : V → V → W P V → Prop) (code : Code V) (tag : Nat) (x : View P V) (a v : V) : Prop :=
  (∃ band, signs T a (fun e => e ∈ x.evidence ∧ SupportSem B Root band a v e)) ∨
  ∃ C, a ∈ C ∧ (∃ b, Seen x (triggerLabel code tag C b)) ∧
    ∃ b ∈ C, Cert T x b (readyRLabel code tag C v)

def deliveryCheck (values : List V) (bases : V → List (List P)) (B : V → Nat) (tag : Nat)
    (rootCheck : V → V → W P V → Bool) (h : PreHistory P (signature V).EventType) (a v : V) : Bool :=
  (supportCertificateCheck bases B rootCheck h .direct a v ||
    supportCertificateCheck bases B rootCheck h .high a v) ||
  (masks values).any fun mask =>
    mask a && (sealCheck values tag h mask &&
      decide (∃ b ∈ values, mask b = true ∧ certCheck bases h b (readyRAtom values tag mask v) = true))

theorem deliveryCheck_spec (T : Topology (signature V) P)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (B : V → Nat)
    (Root : V → V → W P V → Prop) (rootCheck : V → V → W P V → Bool)
    (rootSpec : ∀ a v w, rootCheck a v w = true ↔ Root a v w)
    (code : Code V) (matching : CodeMatch values code) (tag : Nat)
    (κ : Correlation (signature V) P) (p : P) (h : PreHistory P (signature V).EventType) (a v : V) :
    deliveryCheck values bases B tag rootCheck h a v = true ↔
      DeliverySem T B Root code tag (view κ p h) a v := by
  have labels (mask : Mask V) := (tagged_atoms values code matching tag mask v).2.2.2
  simp only [deliveryCheck,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,
    supportCertificateCheck_spec T bases basis B Root rootCheck rootSpec κ p,
    sealCheck_spec values allV code matching tag κ p,labels,certCheck_spec T bases basis κ p,
    DeliverySem]
  constructor
  · rintro ((direct | high) | ⟨mask,_,member,trigger,b,_,inside,cert⟩)
    · exact Or.inl ⟨.direct,direct⟩
    · exact Or.inl ⟨.high,high⟩
    · exact Or.inr ⟨asSet mask,member,trigger,b,inside,cert⟩
  · rintro (⟨band,signed⟩ | ⟨C,member,trigger,b,inside,cert⟩)
    · cases band with
      | direct => exact Or.inl (Or.inl signed)
      | high => exact Or.inl (Or.inr signed)
    · obtain ⟨mask,listed,equal⟩ := masks_complete values allV C
      subst C
      exact Or.inr ⟨mask,listed,member,trigger,b,allV b,inside,cert⟩

end ModalDistribution.LowerBound.FiniteRecoveryExecutable
