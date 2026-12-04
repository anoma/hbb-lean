import ModalDistribution.LowerBound.FiniteHistories.HiddenObservation
import ModalDistribution.LowerBound.HBB4Analysis.OwnCompatibility
import ModalDistribution.LowerBound.FiniteHistories.FiniteSaturation
import ModalDistribution.LowerBound.FuseLowerBound.OneRound
import ModalDistribution.LowerBound.HBB4Analysis.StableSaturation

/-!
# Own-vote recovery on a finite fuse topology

Votes have the original backward prerequisites and exact own-vote guard.
Only members of the target's base vote. The hub follows the matching fuse
through decision rank `r`; rank `r + 1` provides recovery. Deliveries observe
rank-`r` certificates. Fairness uses terminal actual local views and `ThyLive`.
-/

namespace ModalDistribution.LowerBound.HBB4.OwnVoteRecovery

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction (LocalRules Action Present append mem_append append_subset append_mem)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- The protocol's actual event vocabulary. Natural vote ranks remain unbounded. -/
inductive Form : MaybeEvent (signature V).EventType → Prop
  | null : Form †
  | propose (v : V) : Form (.some ⟨.propose, [v]⟩)
  | echo (v : V) : Form (.some ⟨.echo, [v]⟩)
  | vote (n : Nat) (l v : V) : Form (.some ⟨.vote n, [l, v]⟩)
  | deliver (l v : V) : Form (.some ⟨.deliverSlow, [l, v]⟩)

/-- Complete local permissions, defined even away from the fixed environment. -/
structure Rules (π : Params (signature V) P) (r : Nat)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (w : World P (signature V).EventType) : Prop where
  backward : LocalRules (symbols r) T κ w
  form : Form w.event
  voter : ∀ n l v, w.event = .some ⟨.vote n, [l, v]⟩ → w.place ∈ π.base l
  follows : ∀ i, π.isFuse i → ∀ n v, n ≤ r → w.place = π.f 0 →
    w.event = .some ⟨.vote n, [π.g i, v]⟩ →
    ∃ t ∈ w.time, t.place = π.f i ∧ t.event = .some ⟨.vote n, [π.g i, v]⟩

def Executions (π : Params (signature V) P) (r : Nat) (M : Model (signature V) P) : Prop :=
  ∀ w ∈ M.history.val, Rules π r M.learner (corrOf (symbols r).toBase M) w

def Environment (π : Params (signature V) P) (r : Nat)
    (M : Model (signature V) P) : Prop :=
  Env (symbols (r + 1)) M ∧ M.learner = π.T ∧ corrOf (symbols r).toBase M = π.κ

def Terminal (M : Model (signature V) P) (p : P)
    (t : World P (signature V).EventType) : Prop :=
  t ∈ M.history.val ∧ t.place = p ∧ t.event = † ∧
    ∀ u ∈ M.history.val, u.place = p → u ≪ t ∨ u = t

/-- The only special echo obligation is to echo some observed proposal before
any own echo exists. All other actions use their exact backward permissions. -/
def EligibleAt (π : Params (signature V) P) (r : Nat)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (t : World P (signature V).EventType) (a : Action V (r + 1)) : Prop :=
  Rules π r T κ (t.place, .some a.atom, t.time) ∧
    match a with
    | .echo _ => ∀ u v, u ∈ t.time → u.place = t.place →
        u.event ≠ .some ⟨.echo, [v]⟩
    | _ => True

def Fair (π : Params (signature V) P) (r : Nat) (M : Model (signature V) P) : Prop :=
  (M ⊨ᵀ ThyLive (symbols r).liveSymb) ∧
    ∀ p, IsLive (symbols r).toBase M p M.history.val →
      ∃ t, Terminal M p t ∧ ∀ a : Action V (r + 1),
        EligibleAt π r M.learner (corrOf (symbols r).toBase M) t a →
          Present M.history p a

theorem executions_backward {π : Params (signature V) P} {r : Nat}
    {M : Model (signature V) P} (h : Executions π r M) : BackwardRules M (symbols r) :=
  Stable.Construction.backward_of_local fun w hw => (h w hw).backward

theorem executions_cover (π : Params (signature V) P) (r : Nat)
    (M : Model (signature V) P)
    (h : ∀ w ∈ M.history.val, ∀ E, w.event = .some E →
      ∃ N, Executions π r N ∧ N.learner = M.learner ∧
        corrOf (symbols r).toBase N = corrOf (symbols r).toBase M ∧ w ∈ N.history.val) :
    Executions π r M := by
  intro w hw
  rcases w with ⟨p, ev, past⟩
  cases ev with
  | none =>
    refine ⟨?_, Form.null, ?_, ?_⟩
    · constructor <;> intros <;> simp_all [World.event]
    · intros; simp_all [World.event]
    · intros; simp_all [World.event]
  | some E =>
    obtain ⟨N, hN, hT, hκ, hwN⟩ := h (p, .some E, past) hw E rfl
    have hr := hN (p, .some E, past) hwN
    rw [hT, hκ] at hr
    exact hr

/-- Delivery safety at the earlier threshold requires only the original
echo/vote rules; the depth budget is `r + 1`, not the delivery threshold `r`. -/
theorem agreement (π : Params (signature V) P) (r : Nat)
    {M : Model (signature V) P} (hb : Executions π r M) (he : Environment π r M)
    {a b v u : V}
    (hab : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hv : Occurs M ((symbols r).deliverSlow a v))
    (hu : Occurs M ((symbols r).deliverSlow b u)) : v = u := by
  let p : P := Classical.ofNonempty
  let w := finalWorld M p
  have hw : w.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hback := executions_backward hb
  have hc := π.coherent he.2.2
  have hsame := hc.trans hw (hab p) (hc.symm hw (hab p))
  have cert {l x : V} (h : Occurs M ((symbols r).deliverSlow l x)) :
      ⟪w⟫ ⊨[M] (symbols r).voteCertificate l x r := by
    obtain ⟨d, hd, hdel⟩ := h
    exact quorum_lift hw hd (hback.deliverSlow? (M.time_le_of_mem hd) hdel)
  exact CertificateSafety.certificates_agree_of_backward r hback
    he.1.1.correlationSeq hc hw hsame (hab p)
    (he.1.1.depthBound_dominates a) (cert hv) (cert hu)

/-! Local rules inspect only actual event evidence and the local correlation
row. Null observation layers preserve both on a fuse topology. -/

def SameAtoms (h k : PreHistory P (signature V).EventType) : Prop :=
  ∀ t E, t.event = .some E → (t ∈ h ↔ t ∈ k)

omit [Nonempty P] in
theorem rules_transport {π : Params (signature V) P} {r : Nat}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {p : P} {ev : MaybeEvent (signature V).EventType}
    {h k : PreHistory P (signature V).EventType}
    (hatoms : SameAtoms h k)
    (hseq : ∀ q, isSequential (Event := (signature V).EventType) q h ↔
      isSequential (Event := (signature V).EventType) q k)
    (hcorr : ∀ a b, κ p h a b ↔ κ p k a b)
    (hr : Rules π r T κ (p, ev, h)) : Rules π r T κ (p, ev, k) := by
  have exists_event (E : (signature V).EventType) :
      (∃ t ∈ h, t.event = .some E) ↔ (∃ t ∈ k, t.event = .some E) := by
    constructor <;> rintro ⟨t, ht, he⟩
    · exact ⟨t, (hatoms t E he).mp ht, he⟩
    · exact ⟨t, (hatoms t E he).mpr ht, he⟩
  have own (E : (signature V).EventType) :
      (∃ t ∈ h, t.place = p ∧ t.event = .some E) ↔
        (∃ t ∈ k, t.place = p ∧ t.event = .some E) := by
    constructor <;> rintro ⟨t, ht, hp, he⟩
    · exact ⟨t, (hatoms t E he).mp ht, hp, he⟩
    · exact ⟨t, (hatoms t E he).mpr ht, hp, he⟩
  have cert (l : V) (E : (signature V).EventType)
      (hc : HasCert T l (p, ev, h) E) : HasCert T l (p, ev, k) E := by
    obtain ⟨Q, hQ, hall⟩ := hc
    refine ⟨Q, hQ, fun q hq => ?_⟩
    obtain ⟨t, ht, hp, he⟩ := hall q hq
    exact ⟨t, (hatoms t E he).mp ht, hp, he⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hr.form, hr.voter, ?_⟩
  · intro v he
    exact (exists_event _).mp (hr.backward.echo v he)
  · intro l v he
    rcases hr.backward.voteZero l v he with hc | ⟨s, m, hls, ho⟩
    · exact Or.inl (cert _ _ hc)
    · exact Or.inr ⟨s, m, (hcorr l s).mp hls, (exists_event _).mp ho⟩
  · intro l v n he
    exact cert _ _ (hr.backward.voteSucc l v n he)
  · intro l v he
    exact cert _ _ (hr.backward.slow l v he)
  · intro l v he q hq
    obtain ⟨t, ht, hp, htE⟩ := hr.backward.fast l v he q ((hseq q).mpr hq)
    exact ⟨t, (hatoms t _ htE).mp ht, hp, htE⟩
  · intro v u he hu
    exact hr.backward.echoNE v u he ((own _).mpr hu)
  · intro l b v u n he hu hlb hne
    obtain ⟨c, m, hn, hlc, ho⟩ :=
      hr.backward.voteNE l b v u n he ((own _).mpr hu) ((hcorr l b).mpr hlb) hne
    exact ⟨c, m, hn, (hcorr l c).mp hlc, (exists_event _).mp ho⟩
  · intro i hi n v hn hp he
    obtain ⟨t, ht, htp, htE⟩ := hr.follows i hi n v hn hp he
    exact ⟨t, (hatoms t _ htE).mp ht, htp, htE⟩

omit [Nonempty P] in
theorem null_rules (π : Params (signature V) P) (r : Nat)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (p : P) (h : PreHistory P (signature V).EventType) :
    Rules π r T κ (p, †, h) := by
  refine ⟨?_, Form.null, ?_, ?_⟩
  · constructor <;> intros <;> simp_all [World.event]
  · intros; simp_all [World.event]
  · intros; simp_all [World.event]

omit [Nonempty P] in
theorem sameAtoms_layer (H : History P (signature V).EventType) (ps : List P) :
    SameAtoms H.val (ObservationClosure.layer H ps).val := by
  intro t E he
  exact ⟨fun ht => ObservationClosure.subset_layer H ps t ht,
    fun ht => ObservationClosure.atom_original ht he⟩

omit [Nonempty P] in
theorem correlation_same {π : Params (signature V) P}
    {h k : PreHistory P (signature V).EventType}
    (hseq : ∀ q, isSequential (Event := (signature V).EventType) q h ↔
      isSequential (Event := (signature V).EventType) q k)
    (p : P) (a b : V) : π.κ p h a b ↔ π.κ p k a b := by
  have ok (l : V) : π.fuseOk h l ↔ π.fuseOk k l := by
    unfold Params.fuseOk
    constructor <;> rintro (he | ⟨i, hi, he, hs⟩)
    · exact Or.inl he
    · exact Or.inr ⟨i, hi, he, (hseq _).mp hs⟩
    · exact Or.inl he
    · exact Or.inr ⟨i, hi, he, (hseq _).mpr hs⟩
  change a = b ∨ (π.fuseOk h a ∧ π.fuseOk h b) ↔
    a = b ∨ (π.fuseOk k a ∧ π.fuseOk k b)
  rw [ok a, ok b]

omit [Nonempty P] in
theorem eligible_transport {π : Params (signature V) P} {r : Nat}
    {T : Topology (signature V) P} {p : P}
    {h k : PreHistory P (signature V).EventType}
    (hatoms : SameAtoms h k)
    (hseq : ∀ q, isSequential (Event := (signature V).EventType) q h ↔
      isSequential (Event := (signature V).EventType) q k)
    {a : Action V (r + 1)}
    (he : EligibleAt π r T π.κ (p, †, h) a) :
    EligibleAt π r T π.κ (p, †, k) a := by
  refine ⟨rules_transport hatoms hseq (correlation_same hseq p) he.1, ?_⟩
  cases a with
  | echo v =>
    intro u x hu hp hev
    exact he.2 u x ((hatoms u _ hev).mpr hu) hp hev
  | vote => trivial
  | slow => trivial
  | fast => trivial

namespace Construction

variable (π : Params (signature V) P) (r : Nat) (M₀ : Model (signature V) P)
variable (Live : Set P) (Vis : Set (World P (signature V).EventType))

def run (H : History P (signature V).EventType) : Model (signature V) P :=
  π.mkModel (symbols r).toBase (unionHist M₀.history H) Live

def Eligible (H : History P (signature V).EventType) (p : P)
    (a : Action V (r + 1)) : Prop :=
  p ∈ Live ∧ EligibleAt π r π.T π.κ (p, †, H.val) a

structure Good (ps : List P) (H : History P (signature V).EventType) : Prop where
  executions : Executions π r (run π r M₀ Live H)
  environment : Environment π r (run π r M₀ Live H)
  ownVisible : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val
  oldVisible : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis
  sequential : ∀ p,
    isSequential (Event := (signature V).EventType) p (unionHist M₀.history H).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val
  newOnly : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
    ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩
  closed : ∃ J, H = ObservationClosure.twice J ps

theorem environment_of_sequential (hD : π.D = r + 2)
    (he : Environment π r M₀) (H : History P (signature V).EventType)
    (hs : ∀ p, isSequential (Event := (signature V).EventType) p M₀.history.val →
      isSequential (Event := (signature V).EventType) p (unionHist M₀.history H).val) :
    Environment π r (run π r M₀ Live H) := by
  refine ⟨?_, rfl, π.mkModel_corrOf _ _⟩
  exact Stable.Construction.environment_of_final π (r + 1) Live (by omega)
    M₀ he.1 he.2.1 he.2.2 (unionHist M₀.history H) hs

theorem close_good (hD : π.D = r + 2) (he : Environment π r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (signature V).EventType)
    (hb : Executions π r (run π r M₀ Live H))
    (ho : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val)
    (hv : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis)
    (hs : ∀ p,
      isSequential (Event := (signature V).EventType) p (unionHist M₀.history H).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hn : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩) :
    Good π r M₀ Live Vis ps (ObservationClosure.twice H ps) := by
  have hownps : ∀ t ∈ M₀.history.val, t.place ∈ ps → t ∈ H.val :=
    fun t ht hp => ho t ht ((hps _).mp hp)
  have hseq : ∀ p,
      isSequential (Event := (signature V).EventType) p
        (unionHist M₀.history (ObservationClosure.twice H ps)).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val :=
    fun p => (HiddenObservation.union_twice_sequential_iff hownps).trans (hs p)
  refine ⟨?_, environment_of_sequential π r M₀ Live hD he _ (fun p hp => (hseq p).mpr hp),
    ?_, ?_, hseq, ?_, ⟨H, rfl⟩⟩
  · intro w hw
    have hκ : corrOf (symbols r).toBase (run π r M₀ Live (ObservationClosure.twice H ps)) =
        corrOf (symbols r).toBase (run π r M₀ Live H) :=
      (π.mkModel_corrOf _ _).trans (π.mkModel_corrOf _ _).symm
    rcases w with ⟨p, ev, past⟩
    cases ev with
    | none => exact null_rules π r _ _ p past
    | some E =>
      have hold : (p, .some E, past) ∈ (run π r M₀ Live H).history.val := by
        rcases mem_unionHist.mp hw with hw | hw
        · exact mem_unionHist.mpr (Or.inl hw)
        · exact mem_unionHist.mpr (Or.inr (ObservationClosure.twice_atom_original hw rfl))
      have hr := hb _ hold
      rw [hκ]
      exact hr
  · intro t ht hp
    exact ObservationClosure.subset_twice H ps t (ho t ht hp)
  · intro t ht htold
    by_cases htH : t ∈ H.val
    · exact hv t htH htold
    · exact hown t htold ((hps _).mp (ObservationClosure.twice_new ht htH).1)
  · intro t ht htold
    by_cases htH : t ∈ H.val
    · exact hn t htH htold
    · obtain ⟨hp, hev⟩ := ObservationClosure.twice_new ht htH
      exact ⟨(hps _).mp hp, fun v he => by rw [hev] at he; cases he⟩

theorem initial_good (hD : π.D = r + 2) (hb : Executions π r M₀)
    (he : Environment π r M₀) (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ H, Good π r M₀ Live Vis ps H := by
  let W := filterHist M₀.history Vis hdown
  have hunion : ∀ t, t ∈ (unionHist M₀.history W).val ↔ t ∈ M₀.history.val := by
    intro t
    exact ⟨fun ht => (mem_unionHist.mp ht).elim id (fun ht => (mem_filterHist.mp ht).1),
      fun ht => mem_unionHist.mpr (Or.inl ht)⟩
  refine ⟨ObservationClosure.twice W ps,
    close_good π r M₀ Live Vis hD he ps hps hown W ?_ ?_ ?_ ?_ ?_⟩
  · intro w hw
    have hr := hb w ((hunion w).mp hw)
    rw [he.2.1, he.2.2] at hr
    simpa only [run, Params.mkModel_learner, Params.mkModel_corrOf] using hr
  · intro t ht hp
    exact mem_filterHist.mpr ⟨ht, hown t ht hp⟩
  · intro t ht _
    exact (mem_filterHist.mp ht).2
  · intro p
    constructor
    · intro hseq
      exact isSequential_of_events_in (fun t ht _ => (hunion t).mpr ht) hseq
    · intro hseq
      exact isSequential_of_events_in (fun t ht _ => (hunion t).mp ht) hseq
  · intro t ht hn
    exact (hn (mem_filterHist.mp ht).1).elim

theorem grow_good (hD : π.D = r + 2) (he : Environment π r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (signature V).EventType) (hg : Good π r M₀ Live Vis ps H)
    (p : P) (a : Action V (r + 1)) (ha : Eligible π r Live H p a) :
    ∃ K, Good π r M₀ Live Vis ps K ∧ H.val ⊆ K.val ∧ Present K p a := by
  let J := append H p (.some a.atom)
  have hs : ∀ q,
      isSequential (Event := (signature V).EventType) q (unionHist M₀.history J).val ↔
        isSequential (Event := (signature V).EventType) q M₀.history.val := by
    intro q
    exact (HiddenObservation.union_append_sequential_iff
      (fun t ht hp => hg.ownVisible t ht (hp ▸ ha.1))).trans (hg.sequential q)
  have hb : Executions π r (run π r M₀ Live J) := by
    intro w hw
    simp only [run, Params.mkModel_learner, Params.mkModel_corrOf]
    rcases mem_unionHist.mp hw with hw | hw
    · have hr := hg.executions w (mem_unionHist.mpr (Or.inl hw))
      simp only [run, Params.mkModel_learner, Params.mkModel_corrOf] at hr
      exact hr
    · rcases mem_append.mp hw with rfl | hw
      · exact ha.2.1
      · have hr := hg.executions w (mem_unionHist.mpr (Or.inr hw))
        simp only [run, Params.mkModel_learner, Params.mkModel_corrOf] at hr
        exact hr
  have ho : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ J.val :=
    fun t ht hp => append_subset H p _ t (hg.ownVisible t ht hp)
  have hv : ∀ t ∈ J.val, t ∈ M₀.history.val → t ∈ Vis := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · exact hown _ htold ha.1
    · exact hg.oldVisible t ht htold
  have hn : ∀ t ∈ J.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩ := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨ha.1, ?_⟩
      cases a <;> simp [Action.atom, World.event]
    · exact hg.newOnly t ht htold
  refine ⟨ObservationClosure.twice J ps,
    close_good π r M₀ Live Vis hD he ps hps hown J hb ho hv hs hn,
    fun t ht => ObservationClosure.subset_twice J ps t (append_subset H p _ t ht), ?_⟩
  exact ⟨(p, .some a.atom, H.val),
    ObservationClosure.subset_twice J ps _ (append_mem H p _), rfl, rfl⟩

theorem fair_of_saturated (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (H : History P (signature V).EventType) (hg : Good π r M₀ Live Vis ps H)
    (hsat : ∀ p a, Eligible π r Live H p a → Present H p a) :
    Fair π r (run π r M₀ Live H) := by
  obtain ⟨J, rfl⟩ := hg.closed
  let M := run π r M₀ Live (ObservationClosure.twice J ps)
  have hsub : (ObservationClosure.twice J ps).val ⊆ M.history.val :=
    fun t ht => mem_unionHist.mpr (Or.inr ht)
  have hl : ∀ w : World P (signature V).EventType,
      (⟪w⟫ ⊨[M] (symbols r).live) ↔ w.place ∈ ps :=
    fun w => (π.mkModel_isLive _ _ _ _).trans (hps w.place).symm
  have hvisible : ∀ t ∈ M.history.val, t.place ∈ ps →
      t ∈ (ObservationClosure.twice J ps).val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hg.ownVisible t ht ((hps _).mp hp)
    · exact ht
  have hs : ∀ p ∈ ps, isSequential (Event := (signature V).EventType) p M.history.val :=
    fun p hp => (hg.sequential p).mpr (hlive p ((hps p).mp hp))
  refine ⟨HiddenObservation.thyLive hsub hl hvisible hs, ?_⟩
  intro p hp
  have hpL : p ∈ Live := (π.mkModel_isLive _ _ _ _).mp hp
  have hpPS : p ∈ ps := (hps p).mpr hpL
  let t := ObservationClosure.tick (ObservationClosure.layer J ps) p
  have ht : t ∈ M.history.val := hsub t (ObservationClosure.tick_mem hpPS)
  refine ⟨t, ⟨ht, rfl, rfl, ?_⟩, ?_⟩
  · intro u hu hup
    have huvis := hvisible u hu (hup ▸ hpPS)
    rcases ObservationClosure.mem_layer.mp huvis with ⟨q, _, rfl⟩ | huvis
    · exact Or.inr (by have hqp : q = p := hup; rw [hqp])
    · exact Or.inl huvis
  · intro a ha
    have hatoms := sameAtoms_layer (ObservationClosure.layer J ps) ps
    have hseq : ∀ q,
        isSequential (Event := (signature V).EventType) q (ObservationClosure.layer J ps).val ↔
          isSequential (Event := (signature V).EventType) q (ObservationClosure.twice J ps).val :=
      fun q => ObservationClosure.sequential_layer_iff.symm
    simp only [run, Params.mkModel_learner, Params.mkModel_corrOf] at ha
    have eligible := eligible_transport hatoms hseq ha
    obtain ⟨u, hu, hup, hue⟩ := hsat p a ⟨hpL, eligible⟩
    exact ⟨u, hsub u hu, hup, hue⟩

end Construction

/-- Completion preserves every permitted hidden original world, adds no
proposal, and uses the original restricted communication theory. -/
theorem completion (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M₀ : Model (signature V) P) (hb : Executions π r M₀)
    (he : Environment π r M₀) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M, Executions π r M ∧ Fair π r M ∧ Environment π r M ∧
      M.learner = M₀.learner ∧ corrOf (symbols r).toBase M = corrOf (symbols r).toBase M₀ ∧
      (∀ p h, IsLive (symbols r).toBase M p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M.history.val ∧
      ∀ w ∈ M.history.val, w ∉ M₀.history.val → w.place ∈ Live ∧
        (∀ v : V, w.event ≠ .some ⟨.propose, [v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hparticipants p, h⟩⟩
  let pairs := ps.flatMap (fun p => (Stable.Construction.actions values (r + 1)).map
    (fun a => (p, a)))
  obtain ⟨H, hg, hsat⟩ := FiniteSaturation.exists_saturated pairs
    (Construction.Good π r M₀ Live Vis ps)
    (fun H x => Present H x.1 x.2) (fun H x => Construction.Eligible π r Live H x.1 x.2)
    (Construction.initial_good π r M₀ Live Vis hD hb he ps hps hdown hown) (by
      intro H hg x _ ha _
      obtain ⟨K, hk, hsub, hp⟩ :=
        Construction.grow_good π r M₀ Live Vis hD he ps hps hown H hg x.1 x.2 ha
      exact ⟨K, hk, fun y hy => Stable.Construction.present_mono hsub hy, hp⟩)
  have hf := Construction.fair_of_saturated π r M₀ Live Vis ps hps hlive H hg (by
    intro p a ha
    apply hsat (p, a) _ ha
    exact List.mem_flatMap.mpr ⟨p, (hps p).mpr ha.1, List.mem_map.mpr
      ⟨a, Stable.Construction.actions_complete values hvalues (r + 1) a, rfl⟩⟩)
  refine ⟨Construction.run π r M₀ Live H, hg.executions, hf, hg.environment, he.2.1.symm,
    (π.mkModel_corrOf _ _).trans he.2.2.symm, π.mkModel_isLive _ _,
    fun t ht => mem_unionHist.mpr (Or.inl ht), ?_⟩
  intro w hw hwold
  have hwH : w ∈ H.val := (mem_unionHist.mp hw).elim (fun h => (hwold h).elim) id
  obtain ⟨hp, hprop⟩ := hg.newOnly w hwH hwold
  refine ⟨hp, hprop, ?_⟩
  intro u huw huold
  exact hg.oldVisible u (H.time_subset hwH u huw) huold

/-- A concrete protocol with the original restricted communication rules.
Completion is proved above from every locally valid prefix, including prefixes
with arbitrary old vote ranks. -/
def protocol (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (symbols r).toBase where
  executions := Executions π r
  env := Environment π r
  fair := Fair π r
  fair_sequential := by
    intro M hf p hp
    exact thyLive_liveSeq hf.1 (t := finalWorld M p)
      (PreHistory.happensBeforeEq_refl _) hp
  fair_observes := by
    intro M hf p hp w hw E hE hlw
    have hax := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (KnowledgeBody.event E)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have hprem : ⟪finalWorld M p⟫ ⊨[M]
        ⤒ᶠ (♢ᶠ↓[[]] ((symbols r).live ∧ᶠ Formula.ofEvent E)) := by
      apply (Sat.atEnd M _ _).mpr
      exact observedAt_iff.mp
        ⟨w, hw, Sat.and_intro M w hlw (ofEvent_iff.mpr ⟨hE, hw⟩)⟩
    obtain ⟨t, ht, htp, hs⟩ := (Sat.sometime M _ _).mp
      (Sat.imp_elim M _ (Sat.imp_elim M _ hax hprem) hp)
    exact ⟨t, ht, htp, observedAt_iff.mpr hs⟩
  local_closure := executions_cover π r
  propose_free := by
    intro M N hM hT hpred w v hev hiff
    have hκ : corrOf (symbols r).toBase M = corrOf (symbols r).toBase N := by
      unfold corrOf
      rw [hpred]
    intro t ht
    rcases (hiff t).mp ht with ht | rfl
    · have hr := hM t ht
      rw [hT, ← hκ]
      exact hr
    · rcases t with ⟨p, ev, past⟩
      change ev = .some ⟨.propose, [v]⟩ at hev
      subst ev
      refine ⟨?_, Form.propose v, ?_, ?_⟩
      · constructor <;> intros <;> simp_all [World.event, symbols]
      · intros; simp_all [World.event, symbols]
      · intros; simp_all [World.event, symbols]
  fair_completion := by
    intro M hb he Live hlive
    obtain ⟨N, hN, hf, heN, hT, hκ, hl, hsub, hn⟩ := completion π r hD participants
      hparticipants values hvalues M hb he Live Set.univ hlive
      (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    exact ⟨N, hN, hf, heN, hT, hκ, hl, hsub,
      fun w hw hold => ⟨(hn w hw hold).1, (hn w hw hold).2.1⟩⟩

theorem hidingCompletion (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol π r hD participants hparticipants values hvalues).HidingCompletion := by
  intro M hb he Live Vis hlive hdown hown
  obtain ⟨N, hN, hf, heN, hT, hκ, hl, hsub, hn⟩ := completion π r hD participants
    hparticipants values hvalues M hb he Live Vis hlive hdown hown
  exact ⟨N, hN, hf, heN, hT, hκ, hl, hsub,
    fun w hw hold => ⟨(hn w hw hold).1, (hn w hw hold).2.2⟩⟩

theorem protocol_agreement (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol π r hD participants hparticipants values hvalues).Agreement := by
  intro M hb he a b v u hab hv hu
  exact agreement π r hb he hab hv hu

namespace Progress

variable {π : Params (signature V) P} {r : Nat} {M : Model (signature V) P}

theorem terminal_event {p : P} {τ e : World P (signature V).EventType}
    (hτ : Terminal M p τ) (he : e ∈ M.history.val) (hep : e.place = p)
    {E : (signature V).EventType} (hE : e.event = .some E) : e ≪ τ := by
  rcases hτ.2.2.2 e he hep with he | rfl
  · exact he
  · rw [hτ.2.2.1] at hE; cases hE

theorem terminal_past {p : P} {τ t u : World P (signature V).EventType}
    (hτ : Terminal M p τ) (ht : t ∈ M.history.val) (htp : t.place = p)
    (hu : u ≪ t) : u ≪ τ := by
  rcases hτ.2.2.2 t ht htp with htτ | rfl
  · exact accessible_trans (M.time_le_of_mem hτ.1) hu htτ
  · exact hu

theorem terminal_box {p : P} {τ t : World P (signature V).EventType}
    (hτ : Terminal M p τ) (ht : t ∈ M.history.val) (htp : t.place = p)
    {l : V} {φ : Formula (signature V)} (hc : ⟪t⟫ ⊨[M] □ᶠ↓[[l]] φ) :
    ⟪τ⟫ ⊨[M] □ᶠ↓[[l]] φ := by
  rcases hτ.2.2.2 t ht htp with htτ | rfl
  · exact quorum_lift (M.time_le_of_mem hτ.1) htτ hc
  · exact hc

theorem selected_event (hf : Fair π r M) {ls : List V} {q p : P}
    (selects : ∀ R : P → Prop, Sat.check M R ls Set.univ ↔ R q)
    (hq : IsLive (symbols r).toBase M q M.history.val)
    (hp : IsLive (symbols r).toBase M p M.history.val)
    {E : (signature V).EventType} (hE : OccursAt M q (Formula.ofEvent E))
    {τ : World P (signature V).EventType} (hτ : Terminal M p τ) :
    ∃ e ∈ τ.time, e.place = q ∧ e.event = .some E := by
  obtain ⟨s, hs, hsq, hsE⟩ := hE
  have hslive : ⟪s⟫ ⊨[M] (symbols r).live := live_at_event hf.1 hq hs hsq
  have hbefore : ⟪finalWorld M p⟫ ⊨[M]
      ⤒ᶠ (♢ᶠ↓[ls] ((symbols r).live ∧ᶠ Formula.ofEvent E)) := by
    apply (Sat.atEnd M _ _).mpr
    change Sat.check M (fun x =>
      ⟪(x, †, M.history.val)⟫ ⊨[M] ↓ᶠ ((symbols r).live ∧ᶠ Formula.ofEvent E)) ls Set.univ
    apply (selects _).mpr
    exact (Sat.past ..).mpr ⟨s, hs, hsq, Sat.and_intro M s hslive hsE⟩
  have hknow := thyLive_knowledgeDiamond hf.1 ls (Formula.ofEvent E) (.event E)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  obtain ⟨t, ht, htp, htE⟩ := (Sat.sometime ..).mp (hknow hbefore hp)
  change Sat.check M (fun x => ⟪(x, †, t.time)⟫ ⊨[M] ↓ᶠ Formula.ofEvent E) ls Set.univ at htE
  obtain ⟨e, he, heq, hEE⟩ := (Sat.past ..).mp ((selects _).mp htE)
  exact ⟨e, terminal_past hτ ht htp he, heq, (ofEvent_iff.mp hEE).1⟩

theorem fuse_selector (he : Environment π r M) (i : Nat) (hi : π.isFuse i)
    (R : P → Prop) : Sat.check M R [π.g 0, π.g i] Set.univ ↔ R (π.f i) := by
  change (∀ Q ∈ (M.learner (π.g 0)).quorums,
    ∀ U ∈ (M.learner (π.g i)).quorums, ∃ p, ((p ∈ Set.univ ∧ p ∈ Q) ∧ p ∈ U) ∧ R p) ↔ _
  rw [he.2.1]
  constructor
  · intro h
    obtain ⟨p, ⟨⟨_, hpQ⟩, hpU⟩, hR⟩ := h π.Q π.Q_quorum
      (π.base (π.g i)) (fun _ hp => hp)
    rcases (π.mem_base_fuse hi).mp hpU with hpi | hpc
    · simpa only [hpi] using hR
    · obtain ⟨j, hj, hpj⟩ := π.mem_Q.mp hpQ
      exact False.elim (π.f_fuse_ne_zero hj (hpj.symm.trans hpc))
  · intro hR Q hQ U hU
    exact ⟨π.f i, ⟨⟨trivial, hQ _ (π.mem_Q.mpr ⟨i, hi, rfl⟩)⟩,
      hU _ ((π.mem_base_fuse hi).mpr (Or.inl rfl))⟩, hR⟩

theorem hub_selector (he : Environment π r M) (R : P → Prop) :
    Sat.check M R [π.g (π.D + 1)] Set.univ ↔ R (π.f 0) := by
  have base : ∀ p ∈ π.base (π.g (π.D + 1)), p = π.f 0 := by
    intro p hp
    rcases hp with ⟨_, hp⟩ | ⟨i, hi, _, h | h⟩
    · exact hp
    · have hh := π.g_inj (Nat.le_refl _) (Nat.zero_le _) h
      omega
    · have hh := π.g_inj (Nat.le_refl _) (by have := hi.2; omega) h
      have := hi.2; omega
  have hmain : π.g (π.D + 1) ≠ π.g 0 := by
    intro h
    have hh := π.g_inj (Nat.le_refl _) (Nat.zero_le _) h
    have := π.D_pos; omega
  change (∀ Q ∈ (M.learner (π.g (π.D + 1))).quorums,
    ∃ p, (p ∈ Set.univ ∧ p ∈ Q) ∧ R p) ↔ _
  rw [he.2.1]
  constructor
  · intro h
    obtain ⟨p, ⟨_, hp⟩, hR⟩ := h (π.base (π.g (π.D + 1))) (fun _ hp => hp)
    simpa only [base p hp] using hR
  · intro hR Q hQ
    exact ⟨π.f 0, ⟨trivial, hQ _ (Or.inl ⟨hmain, rfl⟩)⟩, hR⟩

theorem cert_at_terminal (hf : Fair π r M) {p : P}
    (hp : IsLive (symbols r).toBase M p M.history.val)
    {l : V} {E : (signature V).EventType}
    (hc : ⊨[M] □ᶠ↓[[l]] ((symbols r).live ∧ᶠ Formula.ofEvent E))
    {τ : World P (signature V).EventType} (hτ : Terminal M p τ) :
    ⟪τ⟫ ⊨[M] □ᶠ↓[[l]] Formula.ofEvent E := by
  have hknow := live_eventually_knows_box (M := M) (hTheory := hf.1)
    (hAllowed := .event E) (hQuorum := hc)
  obtain ⟨t, ht, htp, htc⟩ := (Sat.sometime ..).mp (hknow p hp)
  exact terminal_box hτ ht htp htc

theorem eligible_echo {τ : World P (signature V).EventType} (hτ : τ ∈ M.history.val)
    {v : V} (hprop : ObservedAt M τ ((symbols r).propose v))
    (hnone : ∀ u x, u ∈ τ.time → u.place = τ.place →
      u.event ≠ .some ⟨.echo, [x]⟩) :
    EligibleAt π r M.learner (corrOf (symbols r).toBase M) τ (.echo v) := by
  refine ⟨⟨?_, Form.echo v, ?_, ?_⟩, hnone⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x he
      simp only [Action.atom, World.event, symbols, MaybeEvent.some.injEq,
        Signature.Event.mk.injEq, List.cons.injEq, and_true, true_and] at he
      subst x
      exact (observed_iff (M.time_le_of_mem hτ) _).mp (observedAt_iff.mp hprop)
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intro x u _ ⟨t, ht, htp, he⟩
      exact (hnone t u ht htp he).elim
    · intros; simp_all [Action.atom, World.event, symbols]
  · intros; simp_all [Action.atom, World.event]
  · intros; simp_all [Action.atom, World.event]

theorem eligible_slow {τ : World P (signature V).EventType} (hτ : τ ∈ M.history.val)
    {l v : V} (hc : ⟪τ⟫ ⊨[M] (symbols r).voteCertificate l v r) :
    EligibleAt π r M.learner (corrOf (symbols r).toBase M) τ (.slow l v) := by
  refine ⟨⟨?_, Form.deliver l v, ?_, ?_⟩, trivial⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intro a x he
      simp only [Action.atom, World.event, symbols, MaybeEvent.some.injEq,
        Signature.Event.mk.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (cert_iff (M.time_le_of_mem hτ) _ _).mp hc
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
  · intros; simp_all [Action.atom, World.event]
  · intros; simp_all [Action.atom, World.event]

def Prerequisite (M : Model (signature V) P) (r : Nat)
    (τ : World P (signature V).EventType) (l v : V) (n : Nat) : Prop :=
  (n = 0 ∧ ((⟪τ⟫ ⊨[M] (symbols r).echoCertificate l v) ∨
    ∃ a m, Correlated M (symbols r).correlationSymb τ l a ∧
      ObservedAt M τ ((symbols r).vote a v m))) ∨
    ∃ k, n = k + 1 ∧ (⟪τ⟫ ⊨[M] (symbols r).voteCertificate l v k)

theorem eligible_vote {τ : World P (signature V).EventType} (hτ : τ ∈ M.history.val)
    {l v : V} {n : Fin (r + 2)} (hvoter : τ.place ∈ π.base l)
    (hpre : Prerequisite M r τ l v n.val)
    (hpermit : OwnCompatibility.AdmissibleAt M (symbols r) τ l v n.val)
    (hfollows : ∀ i, π.isFuse i → l = π.g i → n.val ≤ r → τ.place = π.f 0 →
      ∃ t ∈ τ.time, t.place = π.f i ∧ t.event = .some ⟨.vote n.val, [π.g i, v]⟩) :
    EligibleAt π r M.learner (corrOf (symbols r).toBase M) τ (.vote l v n) := by
  have hw := M.time_le_of_mem hτ
  refine ⟨⟨?_, Form.vote n.val l v, ?_, ?_⟩, trivial⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros; simp_all [Action.atom, World.event, symbols]
    · intro a x he
      simp only [Action.atom, World.event, symbols, MaybeEvent.some.injEq,
        Signature.Event.mk.injEq, List.cons.injEq, and_true] at he
      obtain ⟨hn, rfl, rfl⟩ := he
      have hn' := EventSymbol.vote.inj hn
      rcases hpre with ⟨_, hc⟩ | ⟨k, hk, _⟩
      · rcases hc with hc | ⟨b, m, hcorr, hobs⟩
        · exact Or.inl ((cert_iff hw _ _).mp hc)
        · exact Or.inr ⟨b, m, hcorr, (observed_iff hw _).mp (observedAt_iff.mp hobs)⟩
      · omega
    · intro a x k he
      simp only [Action.atom, World.event, symbols, MaybeEvent.some.injEq,
        Signature.Event.mk.injEq, List.cons.injEq, and_true] at he
      obtain ⟨hn, rfl, rfl⟩ := he
      have hn' := EventSymbol.vote.inj hn
      rcases hpre with ⟨hk, _⟩ | ⟨j, hj, hc⟩
      · omega
      · have hjeq : j = k := by omega
        subst j
        exact (cert_iff hw _ _).mp hc
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intros; simp_all [Action.atom, World.event, symbols]
    · intro a b x u k he hu hab hne
      simp only [Action.atom, World.event, symbols, MaybeEvent.some.injEq,
        Signature.Event.mk.injEq, List.cons.injEq, and_true] at he
      obtain ⟨hn, rfl, rfl⟩ := he
      have hn' := EventSymbol.vote.inj hn
      subst k
      obtain ⟨c, m, hm, hac, ho⟩ := hpermit b u ((past_iff hw _).mpr hu) hab hne
      exact ⟨c, m, hm, hac, (observed_iff hw _).mp (observedAt_iff.mp ho)⟩
  · intro k a x he
    simp only [Action.atom, World.event, MaybeEvent.some.injEq,
      Signature.Event.mk.injEq, List.cons.injEq, and_true] at he
    obtain ⟨_, rfl, rfl⟩ := he
    exact hvoter
  · intro i hi k x hk hp he
    simp only [Action.atom, World.event, MaybeEvent.some.injEq,
      Signature.Event.mk.injEq, List.cons.injEq, and_true] at he
    obtain ⟨hn, hl, hx⟩ := he
    have hn' := EventSymbol.vote.inj hn
    subst k
    subst x
    exact hfollows i hi hl hk hp

theorem live_base_certificate (hf : Fair π r M) (he : Environment π r M)
    {l : V} {E : (signature V).EventType}
    (hbase : ∀ q ∈ π.base l, IsLive (symbols r).toBase M q M.history.val)
    (hperformed : ∀ q ∈ π.base l, OccursAt M q (Formula.ofEvent E)) :
    ⊨[M] □ᶠ↓[[l]] ((symbols r).live ∧ᶠ Formula.ofEvent E) := by
  intro p
  apply quorum_exists_iff.mpr
  refine ⟨π.base l, ?_, fun q hq => ?_⟩
  · rw [he.2.1]; exact fun _ hp => hp
  · obtain ⟨t, ht, htq, hE⟩ := hperformed q hq
    exact ⟨t, ht, htq, Sat.and_intro M t (live_at_event hf.1 (hbase q hq) ht htq) hE⟩

theorem perform_rank (he : Environment π r M) (hf : Fair π r M)
    {l v : V} {n : Nat} (hn : n ≤ r)
    (hbase : ∀ q ∈ π.base l, IsLive (symbols r).toBase M q M.history.val)
    (hpre : ∀ q ∈ π.base l, ∀ τ, Terminal M q τ → Prerequisite M r τ l v n)
    (hpermit : ∀ q ∈ π.base l, ∀ τ, Terminal M q τ →
      OwnCompatibility.AdmissibleAt M (symbols r) τ l v n) :
    ∀ q ∈ π.base l, OccursAt M q ((symbols r).vote l v n) := by
  have nonhub : ∀ q ∈ π.base l, q ≠ π.f 0 →
      OccursAt M q ((symbols r).vote l v n) := by
    intro q hq hqnh
    obtain ⟨τ, hτ, hsat⟩ := hf.2 q (hbase q hq)
    have ha := eligible_vote (π := π) hτ.1 (n := ⟨n, by omega⟩)
      (by simpa only [hτ.2.1] using hq) (hpre q hq τ hτ) (hpermit q hq τ hτ) (by
        intro i hi hl _ hhub
        exact (hqnh (hτ.2.1.symm.trans hhub)).elim)
    exact (Stable.Construction.present_occursAt (M := M) rfl).mp (hsat _ ha)
  intro q hq
  by_cases hqnh : q ≠ π.f 0
  · exact nonhub q hq hqnh
  · obtain ⟨τ, hτ, hsat⟩ := hf.2 q (hbase q hq)
    have ha := eligible_vote (π := π) hτ.1 (n := ⟨n, by omega⟩)
      (by simpa only [hτ.2.1] using hq) (hpre q hq τ hτ) (hpermit q hq τ hτ) (by
        intro i hi hl _ _
        have hqi : π.f i ∈ π.base l := by
          rw [hl]
          exact (π.mem_base_fuse hi).mpr (Or.inl rfl)
        have hperf := nonhub (π.f i) hqi (π.f_fuse_ne_zero hi)
        rw [hl] at hperf
        exact selected_event hf (fuse_selector he i hi)
          (hbase _ hqi) (hbase q hq) hperf hτ)
    exact (Stable.Construction.present_occursAt (M := M) rfl).mp (hsat _ ha)

theorem deliver_from_zero (he : Environment π r M) (hf : Fair π r M)
    {l v : V}
    (hbase : ∀ q ∈ π.base l, IsLive (symbols r).toBase M q M.history.val)
    (hzero : ∀ q ∈ π.base l, ∀ τ, Terminal M q τ → Prerequisite M r τ l v 0)
    (hpermit : ∀ n, n ≤ r → ∀ q ∈ π.base l, ∀ τ, Terminal M q τ →
      OwnCompatibility.AdmissibleAt M (symbols r) τ l v n)
    (p : P) (hp : IsLive (symbols r).toBase M p M.history.val) :
    OccursAt M p ((symbols r).deliverSlow l v) := by
  have ranks : ∀ n, n ≤ r → ∀ q ∈ π.base l, OccursAt M q ((symbols r).vote l v n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact perform_rank he hf hn hbase hzero (hpermit 0 hn)
    | succ n ih =>
      intro hn
      have hcert := live_base_certificate hf he hbase (ih (by omega))
      apply perform_rank he hf hn hbase
      · intro q hq τ hτ
        exact Or.inr ⟨n, rfl, cert_at_terminal hf (hbase q hq) hcert hτ⟩
      · exact hpermit (n + 1) hn
  have hlast := live_base_certificate hf he hbase (ranks r (Nat.le_refl _))
  obtain ⟨τ, hτ, hsat⟩ := hf.2 p hp
  exact (Stable.Construction.present_occursAt (M := M) rfl).mp
    (hsat (.slow l v) (eligible_slow hτ.1 (cert_at_terminal hf hp hlast hτ)))

theorem proposal_at_terminal (hf : Fair π r M) {v : V}
    (hO : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧
      ObservedAt M e ((symbols r).propose v)) {p : P}
    (hp : IsLive (symbols r).toBase M p M.history.val)
    {τ : World P (signature V).EventType} (hτ : Terminal M p τ) :
    ObservedAt M τ ((symbols r).propose v) := by
  obtain ⟨e, he, hel, heO⟩ := hO
  have hEvt : ⟪finalWorld M p⟫ ⊨[M]
      ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ ♢ᶠ↓[[]] ((symbols r).propose v)) :=
    observedAt_iff.mp ⟨e, he, Sat.and_intro M e hel (observedAt_iff.mp heO)⟩
  have hk := knowledgeDiamond_sometime_at_end_formula (M := M) (hTheory := hf.1)
    (hAllowed := .known _) (hLive := hp) (hEvent := hEvt)
  obtain ⟨t, ht, htp, hnest⟩ := (Sat.sometime ..).mp hk
  obtain ⟨u, hut, hu⟩ := observedAt_iff.mpr hnest
  obtain ⟨s, hsu, hs⟩ := observedAt_iff.mpr hu
  have hst := accessible_trans (M.time_le_of_mem ht) hsu hut
  exact ⟨s, terminal_past hτ ht htp hst, hs⟩

theorem unique_votes (hb : Executions π r M) (he : Environment π r M)
    {v : V} (hU : UniqueOccurrence M (symbols r).propose)
    (hV : Occurs M ((symbols r).propose v)) :
    ∀ a u n, Occurs M ((symbols r).vote a u n) → u = v := by
  have hsafe := CertificateSafety.auxiliaryVM r (executions_backward hb)
    he.1.1.correlationSeq (π.coherent he.2.2)
  obtain ⟨_, _, hOnly⟩ := hU
  intro a u n ⟨w, hw, hvote⟩
  obtain ⟨s, hsw, hprop⟩ := vote_provenance hsafe.toBaseProtocol
    (M.time_le_of_mem hw) hvote
  have hs : s ∈ M.history.val := M.history.time_subset hw s hsw
  exact (hOnly u ⟨s, hs, hprop⟩).trans (hOnly v hV).symm

theorem live_event_at_terminal (hf : Fair π r M) {q p : P}
    (hq : IsLive (symbols r).toBase M q M.history.val)
    (hp : IsLive (symbols r).toBase M p M.history.val)
    {E : (signature V).EventType} (hE : OccursAt M q (Formula.ofEvent E))
    {τ : World P (signature V).EventType} (hτ : Terminal M p τ) :
    ObservedAt M τ (Formula.ofEvent E) := by
  obtain ⟨s, hs, hsq, hsE⟩ := hE
  have hsl := live_at_event hf.1 hq hs hsq
  have hEvt : ⟪finalWorld M p⟫ ⊨[M] ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ Formula.ofEvent E) :=
    observedAt_iff.mp ⟨s, hs, Sat.and_intro M s hsl hsE⟩
  have hk := knowledgeDiamond_sometime_at_end (M := M) (hTheory := hf.1)
    (hLive := hp) (hEvent := hEvt)
  obtain ⟨t, ht, htp, hobs⟩ := (Sat.sometime ..).mp hk
  obtain ⟨u, hut, huE⟩ := observedAt_iff.mpr hobs
  exact ⟨u, terminal_past hτ ht htp hut, huE⟩

theorem certificate_live_vote (he : Environment π r M) {a b v : V}
    (hC : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hbase : ∀ q ∈ π.base b, IsLive (symbols r).toBase M q M.history.val)
    {d : World P (signature V).EventType} (hd : d ∈ M.history.val)
    (hc : ⟪d⟫ ⊨[M] (symbols r).voteCertificate a v r) :
    ∃ q, IsLive (symbols r).toBase M q M.history.val ∧
      OccursAt M q ((symbols r).vote a v r) := by
  obtain ⟨Q, hQ, hVotes⟩ := quorum_exists_iff.mp hc
  have hB : π.base b ∈ (M.learner b).quorums := by rw [he.2.1]; exact fun _ hp => hp
  have hi := he.1.1.correlationSeq (PreHistory.happensBeforeEq_refl _) (hC d.place)
  obtain ⟨q, hq, _⟩ := (sat_diamond_pair_iff M (finalWorld M d.place) a b Formula.seq).mp
    hi Q hQ (π.base b) hB
  obtain ⟨t, ht, htq, htV⟩ := hVotes q hq.1
  exact ⟨q, hbase q hq.2, t, M.history.time_subset hd t ht, htq, htV⟩

theorem hub_vote_certifies (hb : Executions π r M) (he : Environment π r M)
    {τ e : World P (signature V).EventType} (hτ : τ ∈ M.history.val)
    (heτ : e ≪ τ) (hep : e.place = π.f 0)
    {l v : V} {n : Nat} (hn : n ≤ r)
    (heV : ⟪e⟫ ⊨[M] (symbols r).vote l v n) :
    ⟪τ⟫ ⊨[M] (symbols r).voteCertificate l v n := by
  have heM : e ∈ M.history.val := M.history.time_subset hτ e heτ
  have hr := hb e heM
  have hlabel : e.event = .some ⟨.vote n, [l, v]⟩ := (ofEvent_iff.mp heV).1
  have hnonmain : l ≠ π.g 0 := by
    intro hl
    have hp := hr.voter n l v hlabel
    rw [hl, hep] at hp
    obtain ⟨i, hi, hfi⟩ := π.mem_Q.mp hp
    exact π.f_fuse_ne_zero hi hfi.symm
  apply (cert_iff (M.time_le_of_mem hτ) _ _).mpr
  refine ⟨π.base l, ?_, fun q hq => ?_⟩
  · rw [he.2.1]; exact fun _ hp => hp
  · rcases hq with ⟨_, hq⟩ | ⟨i, hi, hq, hl | hl⟩
    · exact ⟨e, heτ, hep.trans hq.symm, hlabel⟩
    · exact (hnonmain hl).elim
    · obtain ⟨t, ht, htp, htV⟩ := hr.follows i hi n v hn hep (by simpa only [hl] using hlabel)
      exact ⟨t, accessible_trans (M.time_le_of_mem hτ) ht heτ, htp.trans hq.symm,
        by rw [hl]; exact htV⟩

theorem admissible_above (hb : Executions π r M) (he : Environment π r M)
    {w : World P (signature V).EventType} (hw : w ∈ M.history.val)
    {l a v : V} (hla : Correlated M (symbols r).correlationSymb w l a)
    (hc : ⟪w⟫ ⊨[M] (symbols r).voteCertificate a v r) :
    OwnCompatibility.AdmissibleAt M (symbols r) w l v (r + 1) := by
  let σ := CertificateSafety.safetySymbols r M
  have hsafe := CertificateSafety.auxiliaryVM r (executions_backward hb)
    he.1.1.correlationSeq (π.coherent he.2.2)
  change OwnCompatibility.AdmissibleAt M σ w l v (r + 1)
  apply (OwnCompatibility.admissible_stripLive_iff M w l v (r + 1)).mp
  apply OwnCompatibility.admissible_above_certificate hsafe (M.time_le_of_mem hw)
    (Nat.lt_succ_self _) ((stripLive_correlated M _ w l a).mpr hla) _ hc
  rw [stripLive_maxDepth]
  exact he.1.1.depthBound_dominates l

theorem admissible_own (hb : Executions π r M) (he : Environment π r M)
    {p : P} {a l v : V}
    (hseq : isSequential (Event := (signature V).EventType) p M.history.val)
    (hal : Correlated M (symbols r).correlationSymb (finalWorld M p) a l)
    (hcert : ⟪finalWorld M p⟫ ⊨[M] (symbols r).voteCertificate a v r)
    {s w : World P (signature V).EventType} (hs : s ∈ M.history.val)
    (hsp : s.place = p) (hsv : ⟪s⟫ ⊨[M] (symbols r).vote a v r)
    (hw : w ∈ M.history.val) (hwp : w.place = p) (hsw : s ≪ w)
    (htargets : ∀ {e : World P (signature V).EventType}, e ≪ w → e.place = p → ∀ b u,
      (⟪e⟫ ⊨[M] (symbols r).vote b u r) → Correlated M (symbols r).correlationSymb w l b →
      Correlated M (symbols r).correlationSymb (finalWorld M p) a b) :
    OwnCompatibility.AdmissibleAt M (symbols r) w l v r := by
  let σ := CertificateSafety.safetySymbols r M
  have hsafe := CertificateSafety.auxiliaryVM r (executions_backward hb)
    he.1.1.correlationSeq (π.coherent he.2.2)
  have hCM : CausalMonotonicity (stripLive σ M) σ := by
    intro w hw a b hab u hu
    exact CertificateSafety.auxiliary_causalMonotone r (π.coherent he.2.2) hw hab hu
  change OwnCompatibility.AdmissibleAt M σ w l v r
  apply (OwnCompatibility.admissible_stripLive_iff M w l v r).mp
  have hd : maxDepth (stripLive σ M) (Correlated (stripLive σ M) σ.correlationSymb) a ≤ r + 1 := by
    rw [stripLive_maxDepth]
    exact he.1.1.depthBound_dominates a
  apply OwnCompatibility.admissible_local_of_own_support hsafe hCM hseq
    ((stripLive_correlated M _ _ a l).mpr hal) hd hcert hs hsp hsv hw hwp hsw
  intro e hew hep b u heu hlb
  exact (stripLive_correlated M _ _ a b).mpr
    (htargets hew hep b u heu ((stripLive_correlated M _ _ l b).mp hlb))

theorem admissible_hub (hb : Executions π r M) (he : Environment π r M)
    {l a v : V} {w : World P (signature V).EventType}
    (hw : w ∈ M.history.val) (hwp : w.place = π.f 0)
    (hla : Correlated M (symbols r).correlationSymb (finalWorld M (π.f 0)) l a)
    (hcert : ⟪finalWorld M (π.f 0)⟫ ⊨[M] (symbols r).voteCertificate a v r)
    (hseen : ObservedAt M w ((symbols r).vote a v r)) :
    OwnCompatibility.AdmissibleAt M (symbols r) w l v r := by
  let σ := CertificateSafety.safetySymbols r M
  have hsafe := CertificateSafety.auxiliaryVM r (executions_backward hb)
    he.1.1.correlationSeq (π.coherent he.2.2)
  have hCM : CausalMonotonicity (stripLive σ M) σ := by
    intro w hw a b hab u hu
    exact CertificateSafety.auxiliary_causalMonotone r (π.coherent he.2.2) hw hab hu
  change OwnCompatibility.AdmissibleAt M σ w l v r
  apply (OwnCompatibility.admissible_stripLive_iff M w l v r).mp
  have hd : maxDepth (stripLive σ M) (Correlated (stripLive σ M) σ.correlationSymb) l ≤ r + 1 := by
    rw [stripLive_maxDepth]
    exact he.1.1.depthBound_dominates l
  apply OwnCompatibility.admissible_local_of_certifying_own_votes hsafe hCM hw hwp
    ((stripLive_correlated M _ _ l a).mpr hla) hd hcert hseen
  intro e hew hep b u heV
  exact hub_vote_certifies hb he hw hew hep (Nat.le_refl _) heV

theorem depth_zero_of_live_main (he : Environment π r M) (hf : Fair π r M)
    (hbase : ∀ q ∈ π.Q, IsLive (symbols r).toBase M q M.history.val) (a : V) :
    maxDepth M (Correlated M (symbols r).correlationSymb) a = 0 := by
  have hseq : ∀ i, π.isFuse i → isSequential (Event := (signature V).EventType)
      (π.f i) M.history.val := by
    intro i hi
    exact thyLive_liveSeq hf.1 (t := finalWorld M (π.f i))
      (PreHistory.happensBeforeEq_refl _) (hbase _ (π.mem_Q.mpr ⟨i, hi, rfl⟩))
  have pastseq : ∀ w : World P (signature V).EventType, w.time ⪯ M.history.val →
      ∀ i, π.isFuse i → isSequential (Event := (signature V).EventType) (π.f i) w.time := by
    intro w hw i hi
    rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with hw | hw
    · exact History.sequentiality_of_predecessor hw (hseq i hi)
    · rw [hw]; exact hseq i hi
  by_cases hz : maxDepth M (Correlated M (symbols r).correlationSymb) a = 0
  · exact hz
  · obtain ⟨ws, hposs, _, hrows⟩ := maxDepth_attained M (Correlated M (symbols r).correlationSymb) a
    exact False.elim (hrows ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < 1; omega)
      (π.row_eq_of_agree he.2.2 (fun i hi =>
        ⟨fun _ => pastseq _ (hposs ⟨1, by omega⟩) i hi,
          fun _ => pastseq _ (hposs ⟨0, by omega⟩) i hi⟩) a))

theorem base_vote (he : Environment π r M) {w : World P (signature V).EventType}
    {a v : V} {n : Nat} (hc : ⟪w⟫ ⊨[M] (symbols r).voteCertificate a v n)
    (q : P) (hq : q ∈ π.base a) :
    ∃ e ∈ w.time, e.place = q ∧ (⟪e⟫ ⊨[M] (symbols r).vote a v n) := by
  obtain ⟨Q, hQ, hall⟩ := quorum_exists_iff.mp hc
  have hQ' : ∀ p ∈ π.base a, p ∈ Q := by rw [he.2.1] at hQ; exact hQ
  exact hall q (hQ' q hq)

theorem cascade_recovery (hb : Executions π r M) (he : Environment π r M)
    (hf : Fair π r M) {a b v : V} (ha : a ≠ π.g 0) (hbmain : b ≠ π.g 0)
    (hC : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hbase : ∀ q ∈ π.base b, IsLive (symbols r).toBase M q M.history.val)
    {d : World P (signature V).EventType} (hd : d ∈ M.history.val)
    (hc : ⟪d⟫ ⊨[M] (symbols r).voteCertificate a v r)
    (p : P) (hp : IsLive (symbols r).toBase M p M.history.val) :
    OccursAt M p ((symbols r).deliverSlow b v) := by
  have hcLive : IsLive (symbols r).toBase M (π.f 0) M.history.val :=
    hbase _ (Or.inl ⟨hbmain, rfl⟩)
  obtain ⟨e, hed, hec, heV⟩ := base_vote he hc (π.f 0) (Or.inl ⟨ha, rfl⟩)
  have heM := M.history.time_subset hd e hed
  obtain ⟨τ, hτ, hsat⟩ := hf.2 (π.f 0) hcLive
  have heτ := terminal_event hτ heM hec (ofEvent_iff.mp heV).1
  have hlocal := hub_vote_certifies hb he hτ.1 heτ hec (Nat.le_refl _) heV
  have hself : Correlated M (symbols r).correlationSymb τ a a :=
    (π.correlated_iff he.2.2 τ a a).mpr (Or.inl rfl)
  have hrecovery := eligible_vote (π := π) hτ.1 (n := ⟨r + 1, by omega⟩)
    (by rw [hτ.2.1]; exact Or.inl ⟨ha, rfl⟩)
    (Or.inr ⟨r, rfl, hlocal⟩) (admissible_above hb he hτ.1 hself hlocal) (by
      intro i hi hl hn _; change r + 1 ≤ r at hn; omega)
  have hperformed : OccursAt M (π.f 0) ((symbols r).vote a v (r + 1)) :=
    (Stable.Construction.present_occursAt (M := M) rfl).mp (hsat _ hrecovery)
  have hcorr : ∀ q τ, Terminal M q τ →
      Correlated M (symbols r).correlationSymb τ b a := by
    intro q τ hτ
    exact (π.coherent he.2.2).mono (PreHistory.happensBeforeEq_refl _)
      ((π.coherent he.2.2).symm (PreHistory.happensBeforeEq_refl _) (hC q)) hτ.1
  have hseen : ∀ q ∈ π.base b, ∀ τ, Terminal M q τ →
      ObservedAt M τ ((symbols r).vote a v (r + 1)) := by
    intro q hq τ hτ
    exact live_event_at_terminal hf hcLive (hbase q hq) hperformed hτ
  apply deliver_from_zero he hf hbase
  · intro q hq τ hτ
    exact Or.inl ⟨rfl, Or.inr ⟨a, r + 1, hcorr q τ hτ, hseen q hq τ hτ⟩⟩
  · intro n hn q hq τ hτ
    exact OwnCompatibility.admissible_below_observed_vote (by omega)
      (hcorr q τ hτ) (hseen q hq τ hτ)
  · exact hp

theorem cascade_main_source (hb : Executions π r M) (he : Environment π r M)
    (hf : Fair π r M) (i : Nat) (hi : π.isFuse i) {v : V}
    (hC : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) (π.g 0) (π.g i))
    (hbase : ∀ q ∈ π.base (π.g i), IsLive (symbols r).toBase M q M.history.val)
    {d : World P (signature V).EventType} (hd : d ∈ M.history.val)
    (hc : ⟪d⟫ ⊨[M] (symbols r).voteCertificate (π.g 0) v r)
    (p : P) (hp : IsLive (symbols r).toBase M p M.history.val) :
    OccursAt M p ((symbols r).deliverSlow (π.g i) v) := by
  have hqi := hbase (π.f i) ((π.mem_base_fuse hi).mpr (Or.inl rfl))
  have hseq : isSequential (Event := (signature V).EventType) (π.f i) M.history.val :=
    thyLive_liveSeq hf.1 (t := finalWorld M (π.f i)) (PreHistory.happensBeforeEq_refl _) hqi
  obtain ⟨e, hed, heq, heV⟩ := base_vote he hc (π.f i) (π.mem_Q.mpr ⟨i, hi, rfl⟩)
  have heM := M.history.time_subset hd e hed
  have heOcc : OccursAt M (π.f i) ((symbols r).vote (π.g 0) v r) := ⟨e, heM, heq, heV⟩
  have hcF : ∀ q, ⟪finalWorld M q⟫ ⊨[M] (symbols r).voteCertificate (π.g 0) v r :=
    fun q => quorum_lift (w := finalWorld M q) (PreHistory.happensBeforeEq_refl _) hd hc
  have hcorr : ∀ q τ, Terminal M q τ →
      Correlated M (symbols r).correlationSymb τ (π.g i) (π.g 0) := by
    intro q τ hτ
    exact (π.coherent he.2.2).mono (PreHistory.happensBeforeEq_refl _)
      ((π.coherent he.2.2).symm (PreHistory.happensBeforeEq_refl _) (hC q)) hτ.1
  have hseen : ∀ q ∈ π.base (π.g i), ∀ τ, Terminal M q τ →
      ObservedAt M τ ((symbols r).vote (π.g 0) v r) := by
    intro q hq τ hτ
    exact live_event_at_terminal hf hqi (hbase q hq) heOcc hτ
  apply deliver_from_zero he hf hbase
  · intro q hq τ hτ
    exact Or.inl ⟨rfl, Or.inr ⟨π.g 0, r, hcorr q τ hτ, hseen q hq τ hτ⟩⟩
  · intro n hn q hq τ hτ
    by_cases hnr : n < r
    · exact OwnCompatibility.admissible_below_observed_vote hnr
        (hcorr q τ hτ) (hseen q hq τ hτ)
    · have hnr : n = r := by omega
      subst n
      rcases (π.mem_base_fuse hi).mp hq with hq | hq
      · subst q
        apply admissible_own hb he hseq (hC (π.f i)) (hcF (π.f i))
          heM heq heV hτ.1 hτ.2.1 (terminal_event hτ heM heq (ofEvent_iff.mp heV).1)
        intro s hs hsp b u hsV _
        have hsM := M.history.time_subset hτ.1 s hs
        have hvoter := (hb s hsM).voter r b u (ofEvent_iff.mp hsV).1
        rcases hvoter with ⟨_, hhub⟩ | ⟨j, hj, hsj, hb0 | hbj⟩
        · exact (π.f_fuse_ne_zero hi (hsp.symm.trans hhub)).elim
        · exact (π.correlated_iff he.2.2 _ _ _).mpr (Or.inl hb0.symm)
        · have hij : i = j := π.f_inj hi.2 hj.2 (hsp.symm.trans hsj)
          subst j
          rw [hbj]
          exact hC (π.f i)
      · subst q
        exact admissible_hub hb he hτ.1 hτ.2.1
          ((π.coherent he.2.2).symm (PreHistory.happensBeforeEq_refl _) (hC (π.f 0)))
          (hcF (π.f 0)) (hseen (π.f 0) hq τ hτ)
  · exact hp

theorem cascade_main_target (hb : Executions π r M) (he : Environment π r M)
    (hf : Fair π r M) {a v : V}
    (hC : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a (π.g 0))
    (hbase : ∀ q ∈ π.Q, IsLive (symbols r).toBase M q M.history.val)
    {d : World P (signature V).EventType} (hd : d ∈ M.history.val)
    (hc : ⟪d⟫ ⊨[M] (symbols r).voteCertificate a v r)
    (p : P) (hp : IsLive (symbols r).toBase M p M.history.val) :
    OccursAt M p ((symbols r).deliverSlow (π.g 0) v) := by
  obtain ⟨q, hql, hqV⟩ := certificate_live_vote he hC hbase hd hc
  have hseen : ∀ t ∈ π.Q, ∀ τ, Terminal M t τ →
      ObservedAt M τ ((symbols r).vote a v r) := by
    intro t ht τ hτ
    exact live_event_at_terminal hf hql (hbase t ht) hqV hτ
  have hcorr : ∀ t τ, Terminal M t τ →
      Correlated M (symbols r).correlationSymb τ (π.g 0) a := by
    intro t τ hτ
    exact (π.coherent he.2.2).mono (PreHistory.happensBeforeEq_refl _)
      ((π.coherent he.2.2).symm (PreHistory.happensBeforeEq_refl _) (hC t)) hτ.1
  have hz := depth_zero_of_live_main he hf hbase (π.g 0)
  have hglobalseq : ∀ i, π.isFuse i →
      isSequential (Event := (signature V).EventType) (π.f i) M.history.val := by
    intro i hi
    exact thyLive_liveSeq hf.1 (t := finalWorld M (π.f i)) (PreHistory.happensBeforeEq_refl _)
      (hbase _ (π.mem_Q.mpr ⟨i, hi, rfl⟩))
  have hsafe := CertificateSafety.auxiliaryVM r (executions_backward hb)
    he.1.1.correlationSeq (π.coherent he.2.2)
  let σ := CertificateSafety.safetySymbols r M
  let N := stripLive σ M
  have hzN : maxDepth N (Correlated N σ.correlationSymb) (π.g 0) = 0 := by
    rw [stripLive_maxDepth]; exact hz
  apply deliver_from_zero he hf hbase
  · intro t ht τ hτ
    exact Or.inl ⟨rfl, Or.inr ⟨a, r, hcorr t τ hτ, hseen t ht τ hτ⟩⟩
  · intro n hn t ht τ hτ b u hpast hlb hne
    obtain ⟨e, heτ, _, heV⟩ := (Sat.past ..).mp hpast
    have hseqτ : ∀ i, π.isFuse i →
        isSequential (Event := (signature V).EventType) (π.f i) τ.time :=
      fun i hi => Params.isSequential_mono (M.history.time_subset hτ.1) (hglobalseq i hi)
    have hrow := π.row_eq_of_agree he.2.2
      (u := τ) (w := finalWorld M t) (fun i hi =>
        ⟨fun _ => hglobalseq i hi, fun _ => hseqτ i hi⟩) (π.g 0)
    have hlbF : Correlated M (symbols r).correlationSymb (finalWorld M t) (π.g 0) b :=
      Eq.mp (congrFun hrow b) hlb
    have hlaF := (π.coherent he.2.2).symm (PreHistory.happensBeforeEq_refl _) (hC t)
    have hv : ObservedAt N (finalWorld N t) (σ.vote a v r) := by
      obtain ⟨s, hs, hsp, hsV⟩ := hqV
      exact ⟨s, hs, hsV⟩
    have hu : ObservedAt N (finalWorld N t) (σ.vote b u n) :=
      ⟨e, M.history.time_subset hτ.1 e heτ, heV⟩
    have hlt := ThyHBB4C.VM.conflicting_rank_lt hsafe
      (w := finalWorld N t) (PreHistory.happensBeforeEq_refl _)
      ((stripLive_correlated M _ _ (π.g 0) a).mpr hlaF)
      ((stripLive_correlated M _ _ (π.g 0) b).mpr hlbF) (Ne.symm hne)
      (by rw [hzN]; exact Nat.zero_le r) hv hu
    change n < maxDepth N (Correlated N σ.correlationSymb) (π.g 0) at hlt
    rw [hzN] at hlt
    omega
  · exact hp

end Progress

theorem livenessOne (π : Params (signature V) P) (r : Nat)
    {M : Model (signature V) P} (hb : Executions π r M) (he : Environment π r M)
    (hf : Fair π r M) {l v : V}
    (hQ : ∃ Q ∈ (M.learner l).quorums,
      ∀ p ∈ Q, IsLive (symbols r).toBase M p M.history.val)
    (hU : UniqueOccurrence M (symbols r).propose)
    (hO : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧
      ObservedAt M e ((symbols r).propose v))
    (p : P) (hp : IsLive (symbols r).toBase M p M.history.val) :
    OccursAt M p ((symbols r).deliverSlow l v) := by
  obtain ⟨Q, hQ, hQl⟩ := hQ
  have hbase : ∀ q ∈ π.base l, IsLive (symbols r).toBase M q M.history.val := by
    intro q hq
    have hQ' : ∀ t ∈ π.base l, t ∈ Q := by rw [he.2.1] at hQ; exact hQ
    exact hQl q (hQ' q hq)
  have hV : Occurs M ((symbols r).propose v) := by
    obtain ⟨e, he, _, s, hse, hs⟩ := hO
    exact ⟨s, M.history.time_subset he s hse, hs⟩
  have hVotes := Progress.unique_votes hb he hU hV
  have hEchoes : ∀ u, Occurs M ((symbols r).echo u) → u = v := by
    obtain ⟨_, _, hOnly⟩ := hU
    intro u ⟨e, he, hE⟩
    obtain ⟨s, hs, hS⟩ := observedAt_iff.mpr
      ((executions_backward hb).echo? (M.time_le_of_mem he) hE)
    exact (hOnly u ⟨s, M.history.time_subset he s hs, hS⟩).trans (hOnly v hV).symm
  have hE : ∀ q ∈ π.base l, OccursAt M q ((symbols r).echo v) := by
    intro q hq
    obtain ⟨τ, hτ, hsat⟩ := hf.2 q (hbase q hq)
    by_cases hdone : ∃ u, OccursAt M q ((symbols r).echo u)
    · obtain ⟨u, e, he, heq, hEcho⟩ := hdone
      have huv := hEchoes u ⟨e, he, hEcho⟩
      subst u
      exact ⟨e, he, heq, hEcho⟩
    · have hnone : ∀ u x, u ∈ τ.time → u.place = τ.place →
          u.event ≠ .some ⟨.echo, [x]⟩ := by
        intro u x hu hup hue
        have huM := M.history.time_subset hτ.1 u hu
        exact hdone ⟨x, u, huM, hup.trans hτ.2.1, ofEvent_iff.mpr ⟨hue, huM⟩⟩
      exact (Stable.Construction.present_occursAt (M := M) rfl).mp
        (hsat (.echo v) (Progress.eligible_echo hτ.1
          (Progress.proposal_at_terminal hf hO (hbase q hq) hτ) hnone))
  have hc := Progress.live_base_certificate hf he hbase hE
  apply Progress.deliver_from_zero he hf hbase
  · intro q hq τ hτ
    exact Or.inl ⟨rfl, Or.inl (Progress.cert_at_terminal hf (hbase q hq) hc hτ)⟩
  · intro n hn q hq τ hτ b u hpast _ hne
    obtain ⟨t, ht, _, hVote⟩ := (Sat.past ..).mp hpast
    exact (hne (hVotes b u n ⟨t, (ofEvent_iff.mp hVote).2, hVote⟩)).elim
  · exact hp

theorem livenessTwo (π : Params (signature V) P) (r : Nat)
    {M : Model (signature V) P} (hb : Executions π r M) (he : Environment π r M)
    (hf : Fair π r M) {a b v : V}
    (hC : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hQ : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, IsLive (symbols r).toBase M p M.history.val)
    (hD : Occurs M ((symbols r).deliverSlow a v))
    (p : P) (hp : IsLive (symbols r).toBase M p M.history.val) :
    OccursAt M p ((symbols r).deliverSlow b v) := by
  obtain ⟨Q, hQ, hQl⟩ := hQ
  have hbase : ∀ q ∈ π.base b, IsLive (symbols r).toBase M q M.history.val := by
    intro q hq
    have hQ' : ∀ t ∈ π.base b, t ∈ Q := by rw [he.2.1] at hQ; exact hQ
    exact hQl q (hQ' q hq)
  obtain ⟨d, hd, hDel⟩ := hD
  have hc := (executions_backward hb).deliverSlow? (M.time_le_of_mem hd) hDel
  by_cases hab : a = b
  · subst a
    have hperformed : ∀ q ∈ π.base b, OccursAt M q ((symbols r).vote b v r) := by
      intro q hq
      obtain ⟨e, hed, heq, heV⟩ := Progress.base_vote he hc q hq
      exact ⟨e, M.history.time_subset hd e hed, heq, heV⟩
    have hlast := Progress.live_base_certificate hf he hbase hperformed
    obtain ⟨τ, hτ, hsat⟩ := hf.2 p hp
    exact (Stable.Construction.present_occursAt (M := M) rfl).mp
      (hsat (.slow b v) (Progress.eligible_slow hτ.1 (Progress.cert_at_terminal hf hp hlast hτ)))
  · by_cases hbmain : b = π.g 0
    · subst b
      exact Progress.cascade_main_target hb he hf hC hbase hd hc p hp
    · by_cases hamain : a = π.g 0
      · subst a
        let q : P := Classical.ofNonempty
        have hcorr := (π.correlated_iff he.2.2 (finalWorld M q) (π.g 0) b).mp (hC q)
        rcases hcorr with heq | ⟨_, hbok⟩
        · exact (hab heq).elim
        · rcases hbok with heq | ⟨i, hi, hbi, _⟩
          · exact (hbmain heq).elim
          · subst b
            exact Progress.cascade_main_source hb he hf i hi hC hbase hd hc p hp
      · exact Progress.cascade_recovery hb he hf hamain hbmain hC hbase hd hc p hp

theorem protocol_correct (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol π r hD participants hparticipants values hvalues).Correct := by
  refine ⟨protocol_agreement π r hD participants hparticipants values hvalues, ?_, ?_⟩
  · intro M hb he hf l v hQ hU hO p hp
    exact livenessOne π r hb he hf hQ hU hO p hp
  · intro M hb he hf a b v hC hQ hD p hp
    exact livenessTwo π r hb he hf hC hQ hD p hp

/-- Coverage holds for every standard model on the fixed fuse environment,
independently of whether that model is a protocol execution. -/
theorem protocol_covers (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M : Model (signature V) P) (hT : M.learner = π.T)
    (hκ : corrOf (symbols r).toBase M = π.κ)
    (hE : EnvOK (symbols r).toBase M) (hC : Coherent (symbols r).toBase M)
    (hdepth : DepthLE (symbols r).toBase M (r + 1)) :
    (protocol π r hD participants hparticipants values hvalues).env M :=
  ⟨env_of_budget (symbols (r + 1)) (B := r + 1) (fun _ => Nat.le_refl _) M hE hC hdepth,
    hT, hκ⟩

end ModalDistribution.LowerBound.HBB4.OwnVoteRecovery
