import ModalDistribution.LowerBound.ZeroBudgetCompletion

/-!
# A preferred initial value with numbered recovery ballots

Ballot zero accepts only value zero. Positive ballots use a unique owner and
the highest accepted ballot reported by a quorum of promises.
-/

namespace ModalDistribution.LowerBound.Asymmetric

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open scoped Formula PreHistory

inductive EventSymbol where
  | propose | unusedEcho | unusedVote (n : Nat)
  | prepare (n : Nat) | promise (n : Nat) | request (n : Nat) | accept (n : Nat)
  | deliver
  deriving DecidableEq

inductive PredSymbol where
  | live | correlation
  deriving DecidableEq

def signature : Signature := ⟨EventSymbol,PredSymbol,Fin 2⟩

def symbols : ThyHBB4.ProtocolSignature signature where
  liveSymb := .live
  correlationSymb := .correlation
  proposeSymb := .propose
  echoSymb := .unusedEcho
  voteSymb := .unusedVote
  deliverSymb := .deliver

abbrev Acceptor := Fin 3
abbrev Value := Fin 2
abbrev Event := signature.EventType
abbrev World := _root_.World Acceptor Event
abbrev History := _root_.History Acceptor Event
abbrev Past := PreHistory Acceptor Event

def tri : Tri Acceptor := ⟨0,1,2,by decide,by decide⟩

def owner (n : Nat) : Acceptor := ⟨(n-1)%3,Nat.mod_lt _ (by decide)⟩

def IsEvent (w : World) (e : EventSymbol) (vs : List Value) : Prop :=
  w.event = .some ⟨e,vs⟩

def Observes (h : Past) (e : EventSymbol) (vs : List Value) : Prop :=
  ∃ t ∈ h, IsEvent t e vs

def Own (w : World) (t : World) : Prop := t ≪ w ∧ t.place = w.place

def Report (Q : Set Acceptor) (f : Acceptor → World) (t : World) : Prop :=
  ∃ q ∈ Q, t ≪ f q ∧ t.place = q

def PromiseRule (w : World) (n : Nat) : Prop :=
  0 < n ∧ Observes w.time (.prepare n) [] ∧
  (∀ t, Own w t → ∀ m, IsEvent t (.promise m) [] → m < n) ∧
  ∀ t, Own w t → ∀ m v, IsEvent t (.accept m) [v] → m < n

def RequestRule (w : World) (n : Nat) (v : Value) : Prop :=
  0 < n ∧ w.place = owner n ∧
  (∀ t, Own w t → ∀ u, ¬ IsEvent t (.request n) [u]) ∧
  ∃ Q ∈ tri.sys.quorums, ∃ f : Acceptor → World,
    (∀ q ∈ Q, f q ≪ w ∧ (f q).place = q ∧ IsEvent (f q) (.promise n) []) ∧
    ((∃ t k, Report Q f t ∧ IsEvent t (.accept k) [v] ∧
      ∀ u m x, Report Q f u → IsEvent u (.accept m) [x] → m ≤ k) ∨
     ((∀ t k u, Report Q f t → ¬ IsEvent t (.accept k) [u]) ∧
       Observes w.time .propose [v]))

def AcceptRule (w : World) (n : Nat) (v : Value) : Prop :=
  if n = 0 then
    v = 0 ∧ Observes w.time .propose [0] ∧
    (∀ t, Own w t → ∀ m, IsEvent t (.promise m) [] → m = 0) ∧
    ∀ t, Own w t → ∀ m u, IsEvent t (.accept m) [u] → m = 0
  else
    Observes w.time (.request n) [v] ∧
    (∀ t, Own w t → ∀ m, IsEvent t (.promise m) [] → m ≤ n) ∧
    ∀ t, Own w t → ∀ m u, IsEvent t (.accept m) [u] → m ≤ n

def DeliverRule (w : World) (v : Value) : Prop :=
  ∃ n Q, Q ∈ tri.sys.quorums ∧ ∀ q ∈ Q,
    ∃ t ∈ w.time, t.place = q ∧ IsEvent t (.accept n) [v]

def Local (w : World) : Prop :=
  w.event = † ∨
  (∃ v, IsEvent w .propose [v]) ∨
  (∃ n, IsEvent w (.prepare n) [] ∧ 0 < n ∧ w.place = owner n) ∨
  (∃ n, IsEvent w (.promise n) [] ∧ PromiseRule w n) ∨
  (∃ n v, IsEvent w (.request n) [v] ∧ RequestRule w n v) ∨
  (∃ n v, IsEvent w (.accept n) [v] ∧ AcceptRule w n v) ∨
  ∃ l v, IsEvent w .deliver [l,v] ∧ DeliverRule w v

def Execution (H : History) : Prop := ∀ t ∈ H.val, Local t

def Chosen (H : History) (n : Nat) (v : Value) : Prop :=
  ∃ Q ∈ tri.sys.quorums, ∀ q ∈ Q,
    ∃ t ∈ H.val, t.place = q ∧ IsEvent t (.accept n) [v]

theorem promise_rule {H : History} (hex : Execution H) {t : World} (ht : t ∈ H.val)
    {n : Nat} (he : IsEvent t (.promise n) []) : PromiseRule t n := by
  have hev : t.event = .some ⟨.promise n,[]⟩ := he
  simp only [World.event] at hev
  have h := hex t ht
  simp [Local,IsEvent,hev] at h
  obtain ⟨m,hm,hr⟩ := h
  cases EventSymbol.promise.inj hm
  exact hr

theorem request_rule {H : History} (hex : Execution H) {t : World} (ht : t ∈ H.val)
    {n : Nat} {v : Value} (he : IsEvent t (.request n) [v]) : RequestRule t n v := by
  have hev : t.event = .some ⟨.request n,[v]⟩ := he
  simp only [World.event] at hev
  have h := hex t ht
  simp [Local,IsEvent,hev] at h
  obtain ⟨m,u,⟨hm,rfl⟩,hr⟩ := h
  cases EventSymbol.request.inj hm
  exact hr

theorem accept_rule {H : History} (hex : Execution H) {t : World} (ht : t ∈ H.val)
    {n : Nat} {v : Value} (he : IsEvent t (.accept n) [v]) : AcceptRule t n v := by
  have hev : t.event = .some ⟨.accept n,[v]⟩ := he
  simp only [World.event] at hev
  have h := hex t ht
  simp [Local,IsEvent,hev] at h
  obtain ⟨m,u,⟨hm,rfl⟩,hr⟩ := h
  cases EventSymbol.accept.inj hm
  exact hr

theorem value_eq {t : World} {e : EventSymbol} {u v : Value}
    (hu : IsEvent t e [u]) (hv : IsEvent t e [v]) : u = v := by
  have ha := congrArg Signature.Event.args (MaybeEvent.some.inj (hu.symm.trans hv))
  exact List.cons.inj ha |>.1

theorem request_unique {H : History} (hex : Execution H)
    (hseq : ∀ p, isSequential (Event := Event) p H.val)
    {t s : World} (ht : t ∈ H.val) (hs : s ∈ H.val) {n : Nat} {u v : Value}
    (hu : IsEvent t (.request n) [u]) (hv : IsEvent s (.request n) [v]) : u = v := by
  have hr := request_rule hex ht hu
  have hs' := request_rule hex hs hv
  rcases hseq (owner n) t s ht hs hr.2.1 hs'.2.1 with hts | hst | rfl
  · exact (hs'.2.2.1 t ⟨hts,hr.2.1.trans hs'.2.1.symm⟩ u hu).elim
  · exact (hr.2.2.1 s ⟨hst,hs'.2.1.trans hr.2.1.symm⟩ v hv).elim
  · exact value_eq hu hv

theorem ballot_unique {H : History} (hex : Execution H)
    (hseq : ∀ p, isSequential (Event := Event) p H.val)
    {t s : World} (ht : t ∈ H.val) (hs : s ∈ H.val) {n : Nat} {u v : Value}
    (hu : IsEvent t (.accept n) [u]) (hv : IsEvent s (.accept n) [v]) : u = v := by
  have hr := accept_rule hex ht hu
  have hs' := accept_rule hex hs hv
  by_cases hn : n = 0
  · simp only [AcceptRule,if_pos hn] at hr hs'
    exact hr.1.trans hs'.1.symm
  · simp only [AcceptRule,if_neg hn] at hr hs'
    obtain ⟨a,ha,hea⟩ := hr.1
    obtain ⟨b,hb,heb⟩ := hs'.1
    exact request_unique hex hseq (H.time_subset ht a ha) (H.time_subset hs b hb) hea heb

theorem accepted_before_promise {H : History} (hex : Execution H)
    (hseq : ∀ p, isSequential (Event := Event) p H.val)
    {t s : World} (ht : t ∈ H.val) (hs : s ∈ H.val)
    {m n : Nat} {u : Value} (hmn : m < n) (hp : t.place = s.place)
    (ha : IsEvent t (.accept m) [u]) (hpr : IsEvent s (.promise n) []) : t ≪ s := by
  rcases hseq s.place t s ht hs hp rfl with hts | hst | heq
  · exact hts
  · have hr := accept_rule hex ht ha
    by_cases hm : m = 0
    · simp only [AcceptRule,if_pos hm] at hr
      have hz := hr.2.2.1 s ⟨hst,hp.symm⟩ n hpr
      omega
    · simp only [AcceptRule,if_neg hm] at hr
      have hle := hr.2.1 s ⟨hst,hp.symm⟩ n hpr
      omega
  · subst s
    have hh := ha.symm.trans hpr
    cases MaybeEvent.some.inj hh

theorem request_preserves_chosen (H : History) (hex : Execution H)
    (hseq : ∀ p, isSequential (Event := Event) p H.val) :
    ∀ n, ∀ w ∈ H.val, ∀ v, IsEvent w (.request n) [v] →
      ∀ m u, m < n → Chosen H m u → v = u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hw v hev m u hmn ⟨C,hC,hchosen⟩
    obtain ⟨_,_,_,Q,hQ,f,hprom,hreport⟩ := request_rule hex hw hev
    obtain ⟨q,hqC,hqQ⟩ := tri.sys.pairwiseInter hC hQ
    obtain ⟨a,ha,haq,hea⟩ := hchosen q hqC
    have hp := hprom q hqQ
    have hpf : f q ∈ H.val := H.time_subset hw _ hp.1
    have hap : a ≪ f q := accepted_before_promise hex hseq ha hpf hmn
      (haq.trans hp.2.1.symm) hea hp.2.2
    have hRa : Report Q f a := ⟨q,hqQ,hap,haq⟩
    rcases hreport with ⟨t,k,ht,het,hmax⟩ | ⟨hnone,_⟩
    · have hmk := hmax a m u hRa hea
      obtain ⟨r,hr,htr,htrp⟩ := ht
      have hpr := hprom r hr
      have hprH : f r ∈ H.val := H.time_subset hw _ hpr.1
      have hkn := (promise_rule hex hprH hpr.2.2).2.2.2 t
        ⟨htr,htrp.trans hpr.2.1.symm⟩ k v het
      have htH := H.time_subset hprH t htr
      by_cases hkm : k = m
      · subst k
        exact ballot_unique hex hseq htH ha het hea
      · have hmk' : m < k := by omega
        have hkpos : k ≠ 0 := by omega
        have hacc := accept_rule hex htH het
        simp only [AcceptRule,if_neg hkpos] at hacc
        obtain ⟨s,hs,hes⟩ := hacc.1
        exact ih k hkn s (H.time_subset htH s hs) v hes m u hmk' ⟨C,hC,hchosen⟩
    · exact (hnone a m u hRa hea).elim

/-- Any two chosen ballots agree, including the distinguished initial ballot. -/
theorem chosen_agree (H : History) (hex : Execution H)
    (hseq : ∀ p, isSequential (Event := Event) p H.val)
    {m n : Nat} {u v : Value} (hu : Chosen H m u) (hv : Chosen H n v) : u = v := by
  have pick : ∀ {n v}, Chosen H n v → ∃ t ∈ H.val, IsEvent t (.accept n) [v] := by
    intro n v ⟨Q,hQ,hall⟩
    obtain ⟨q,hq,_⟩ := tri.sys.pairwiseInter hQ hQ
    obtain ⟨t,ht,_,he⟩ := hall q hq
    exact ⟨t,ht,he⟩
  obtain ⟨a,ha,hea⟩ := pick hu
  obtain ⟨b,hb,heb⟩ := pick hv
  by_cases hmn : m = n
  · subst m
    exact ballot_unique hex hseq ha hb hea heb
  · by_cases hlt : m < n
    · have hn : n ≠ 0 := by omega
      have hr := accept_rule hex hb heb
      simp only [AcceptRule,if_neg hn] at hr
      obtain ⟨t,ht,het⟩ := hr.1
      exact (request_preserves_chosen H hex hseq n t (H.time_subset hb t ht) v het m u hlt hu).symm
    · have hm : m ≠ 0 := by omega
      have hr := accept_rule hex ha hea
      simp only [AcceptRule,if_neg hm] at hr
      obtain ⟨t,ht,het⟩ := hr.1
      exact request_preserves_chosen H hex hseq m t (H.time_subset ha t ht) u het n v (by omega) hv

/-- info: 'ModalDistribution.LowerBound.Asymmetric.chosen_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chosen_agree

theorem accept_proposal (H : History) (hex : Execution H) :
    ∀ n, ∀ t ∈ H.val, ∀ v, IsEvent t (.accept n) [v] → Observes t.time .propose [v] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht v hev
    have ha := accept_rule hex ht hev
    by_cases hn : n = 0
    · simp only [AcceptRule,if_pos hn] at ha
      exact ha.1 ▸ ha.2.1
    · simp only [AcceptRule,if_neg hn] at ha
      obtain ⟨r,hr,her⟩ := ha.1
      have hrH := H.time_subset ht r hr
      obtain ⟨_,_,_,Q,hQ,f,hprom,hrep⟩ := request_rule hex hrH her
      rcases hrep with ⟨a,k,⟨q,hq,haf,haq⟩,hea,_⟩ | ⟨_,hp⟩
      · have hf := hprom q hq
        have hfH := H.time_subset hrH (f q) hf.1
        have hkn := (promise_rule hex hfH hf.2.2).2.2.2 a
          ⟨haf,haq.trans hf.2.1.symm⟩ k v hea
        have haH := H.time_subset hfH a haf
        obtain ⟨p,hp,hep⟩ := ih k hkn a haH v hea
        have hpr := accessible_trans (H := H) (PreHistory.happensBeforeEq_of_mem hrH)
          (accessible_trans (H := H) (PreHistory.happensBeforeEq_of_mem hfH) hp haf) hf.1
        exact ⟨p,accessible_trans (H := H) (PreHistory.happensBeforeEq_of_mem ht) hpr hr,hep⟩
      · obtain ⟨p,hp,hep⟩ := hp
        exact ⟨p,accessible_trans (H := H) (PreHistory.happensBeforeEq_of_mem ht) hp hr,hep⟩

theorem deliver_rule {H : History} (hex : Execution H) {t : World} (ht : t ∈ H.val)
    {l v : Value} (he : IsEvent t .deliver [l,v]) : DeliverRule t v := by
  have hev : t.event = .some ⟨.deliver,[l,v]⟩ := he
  simp only [World.event] at hev
  have h := hex t ht
  simp [Local,IsEvent,hev] at h
  obtain ⟨a,u,⟨rfl,rfl⟩,hr⟩ := h
  exact hr

theorem delivery_chosen {H : History} (hex : Execution H) {t : World} (ht : t ∈ H.val)
    {l v : Value} (he : IsEvent t .deliver [l,v]) : ∃ n, Chosen H n v := by
  obtain ⟨n,Q,hQ,hall⟩ := deliver_rule hex ht he
  refine ⟨n,Q,hQ,fun q hq => ?_⟩
  obtain ⟨a,ha,haq,hea⟩ := hall q hq
  exact ⟨a,H.time_subset ht a ha,haq,hea⟩

theorem delivery_proposal {H : History} (hex : Execution H) {t : World} (ht : t ∈ H.val)
    {l v : Value} (he : IsEvent t .deliver [l,v]) : Observes t.time .propose [v] := by
  obtain ⟨n,Q,hQ,hall⟩ := deliver_rule hex ht he
  obtain ⟨q,hq,_⟩ := tri.sys.pairwiseInter hQ hQ
  obtain ⟨a,ha,_,hea⟩ := hall q hq
  obtain ⟨p,hp,hep⟩ := accept_proposal H hex n a (H.time_subset ht a ha) v hea
  exact ⟨p,accessible_trans (H := H) (PreHistory.happensBeforeEq_of_mem ht) hp ha,hep⟩

def Env (M : Model signature Acceptor) : Prop :=
  M.learner = (fun _ => tri.sys) ∧ corrOf symbols M = κTop ∧
    ∀ p, isSequential (Event := Event) p M.history.val

def HasLiveQuorum (M : Model signature Acceptor) : Prop :=
  ∃ Q ∈ tri.sys.quorums, ∀ p ∈ Q, IsLive symbols M p M.history.val

def LiveObservedProposal (M : Model signature Acceptor) : Prop :=
  ∃ t ∈ M.history.val, IsLive symbols M t.place t.time ∧
    ∃ v, Observes t.time .propose [v]

def HasDelivery (M : Model signature Acceptor) : Prop :=
  ∃ t ∈ M.history.val, ∃ l v, IsEvent t .deliver [l,v]

def Term (M : Model signature Acceptor) : Prop :=
  HasLiveQuorum M → (LiveObservedProposal M ∨ HasDelivery M) →
    ∃ v, ∀ p, IsLive symbols M p M.history.val → ∀ l,
      OccursAt M p (symbols.deliver l v)

def Fair (M : Model signature Acceptor) : Prop :=
  (M ⊨ᵀ ThyLive symbols.liveSymb) ∧ Term M

def model (H : History) (Live : Set Acceptor) : Model signature Acceptor :=
  tri.model symbols H Live

theorem model_correlation (H : History) (Live : Set Acceptor) :
    corrOf symbols (model H Live) = κTop := tri.model_corr H Live

theorem model_live (H : History) (Live : Set Acceptor) (w : World) :
    (⟪w⟫ ⊨[model H Live] symbols.live) ↔ w.place ∈ Live := by
  constructor
  · rintro (⟨_,hp⟩ | ⟨a,b,he⟩)
    · exact hp
    · have ha := congrArg Signature.AtomicPred.args he
      simp at ha
  · exact fun hp => Or.inl ⟨rfl,hp⟩

def batch (H : History) (ps : List Acceptor) (e : MaybeEvent Event) : History :=
  ⟨.mk (ps.map (fun p => (p,e,H.val)) ++ H.val.toList),by
    apply hered_of_closed
    · intro t ht u hu
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
        exact List.mem_append.mpr (Or.inr (mem_toList.mpr hu))
      · exact List.mem_append.mpr (Or.inr (mem_toList.mpr
          (H.time_subset (mem_toList.mp ht) u hu)))
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
        exact H.hered
      · exact H.time_hered (mem_toList.mp ht)⟩

theorem mem_batch {H : History} {ps : List Acceptor} {e : MaybeEvent Event} {t : World} :
    t ∈ (batch H ps e).val ↔ (∃ p ∈ ps, t = (p,e,H.val)) ∨ t ∈ H.val := by
  change t ∈ ps.map _ ++ H.val.toList ↔ _
  simp only [List.mem_append,List.mem_map,mem_toList]
  constructor
  · rintro (⟨p,hp,he⟩ | ht)
    · exact Or.inl ⟨p,hp,he.symm⟩
    · exact Or.inr ht
  · rintro (⟨p,hp,he⟩ | ht)
    · exact Or.inl ⟨p,hp,he.symm⟩
    · exact Or.inr ht

theorem batch_subset (H : History) (ps : List Acceptor) (e : MaybeEvent Event) :
    H.val ⊆ (batch H ps e).val := fun _ ht => mem_batch.mpr (Or.inr ht)

theorem batch_mem {H : History} {ps : List Acceptor} {e : MaybeEvent Event}
    {p : Acceptor} (hp : p ∈ ps) : (p,e,H.val) ∈ (batch H ps e).val :=
  mem_batch.mpr (Or.inl ⟨p,hp,rfl⟩)

theorem union_batch_sequential {A H : History} {ps : List Acceptor} {e : MaybeEvent Event}
    (hvisible : ∀ t ∈ A.val, t.place ∈ ps → t ∈ H.val) {q : Acceptor}
    (hseq : isSequential (Event := Event) q (unionHist A H).val) :
    isSequential (Event := Event) q (unionHist A (batch H ps e)).val := by
  have split : ∀ t ∈ (unionHist A (batch H ps e)).val,
      (∃ p ∈ ps, t = (p,e,H.val)) ∨ t ∈ (unionHist A H).val := by
    intro t ht
    rcases mem_unionHist.mp ht with ht | ht
    · exact Or.inr (mem_unionHist.mpr (Or.inl ht))
    · rcases mem_batch.mp ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (mem_unionHist.mpr (Or.inr ht))
  have visible : ∀ t ∈ (unionHist A H).val, t.place ∈ ps → t ∈ H.val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hvisible t ht hp
    · exact ht
  intro t u ht hu htp hup
  rcases split t ht with ⟨p,hp,rfl⟩ | ht
  · rcases split u hu with ⟨r,hr,rfl⟩ | hu
    · exact Or.inr (Or.inr (by
        have he : p = r := htp.trans hup.symm
        rw [he]))
    · exact Or.inr (Or.inl (visible u hu ((hup.trans htp.symm) ▸ hp)))
  · rcases split u hu with ⟨r,hr,rfl⟩ | hu
    · exact Or.inl (visible t ht ((htp.trans hup.symm) ▸ hr))
    · exact hseq t u ht hu htp hup

structure Good (A : History) (Live : Set Acceptor) (Vis : Set World) (H : History) : Prop where
  execution : Execution (unionHist A H)
  oldLive : ∀ t ∈ A.val, t.place ∈ Live → t ∈ H.val
  oldVisible : ∀ t ∈ H.val, t ∈ A.val → t ∈ Vis
  sequential : ∀ p, isSequential (Event := Event) p (unionHist A H).val
  newOnly : ∀ t ∈ H.val, t ∉ A.val → t.place ∈ Live ∧
    ∀ v, ¬ IsEvent t .propose [v]

theorem good_batch {A H : History} {Live : Set Acceptor} {Vis : Set World}
    (hg : Good A Live Vis H) (ps : List Acceptor) (e : MaybeEvent Event)
    (hps : ∀ p ∈ ps, p ∈ Live) (hloc : ∀ p ∈ ps, Local (p,e,H.val))
    (hprop : ∀ v, e ≠ .some ⟨.propose,[v]⟩) : Good A Live Vis (batch H ps e) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases mem_unionHist.mp ht with ht | ht
    · exact hg.execution t (mem_unionHist.mpr (Or.inl ht))
    · rcases mem_batch.mp ht with ⟨p,hp,rfl⟩ | ht
      · exact hloc p hp
      · exact hg.execution t (mem_unionHist.mpr (Or.inr ht))
  · exact fun t ht hp => batch_subset H ps e t (hg.oldLive t ht hp)
  · intro t ht htold
    rcases mem_batch.mp ht with ⟨p,hp,rfl⟩ | ht
    · exact (PreHistory.accessible_irrefl _ (hg.oldLive _ htold (hps p hp))).elim
    · exact hg.oldVisible t ht htold
  · intro q
    exact union_batch_sequential
      (fun t ht hp => hg.oldLive t ht (hps t.place hp)) (hg.sequential q)
  · intro t ht htold
    rcases mem_batch.mp ht with ⟨p,hp,rfl⟩ | ht
    · exact ⟨hps p hp,hprop⟩
    · exact hg.newOnly t ht htold

def rank (t : World) : Nat :=
  match t.event with
  | .some ⟨.prepare n,_⟩ | .some ⟨.promise n,_⟩ | .some ⟨.request n,_⟩ |
    .some ⟨.accept n,_⟩ | .some ⟨.unusedVote n,_⟩ => n
  | _ => 0

def bound (H : History) : Nat := H.val.toList.foldr (fun t n => max (rank t) n) 0

theorem rank_le_bound {H : History} {t : World} (ht : t ∈ H.val) : rank t ≤ bound H := by
  have go : ∀ (xs : List World), t ∈ xs → rank t ≤ xs.foldr (fun w n => max (rank w) n) 0 := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact go H.val.toList (mem_toList.mpr ht)

def fresh (H : History) (p : Acceptor) : Nat := 3*(bound H+1)+p.val+1

theorem fresh_gt (H : History) (p : Acceptor) : bound H < fresh H p := by
  simp only [fresh]
  omega

theorem fresh_owner (H : History) (p : Acceptor) : owner (fresh H p) = p := by
  apply Fin.ext
  change (fresh H p-1)%3 = p.val
  have he : fresh H p-1 = 3*(bound H+1)+p.val := by simp only [fresh]; omega
  rw [he,Nat.add_mod,Nat.mul_mod]
  simp [Nat.mod_eq_of_lt p.isLt]

theorem rank_accept {t : World} {n : Nat} {v : Value} (he : IsEvent t (.accept n) [v]) : rank t = n := by
  unfold rank
  rw [show t.event = .some ⟨.accept n,[v]⟩ from he]

theorem rank_promise {t : World} {n : Nat} (he : IsEvent t (.promise n) []) : rank t = n := by
  unfold rank
  rw [show t.event = .some ⟨.promise n,[]⟩ from he]

theorem rank_request {t : World} {n : Nat} {v : Value} (he : IsEvent t (.request n) [v]) : rank t = n := by
  unfold rank
  rw [show t.event = .some ⟨.request n,[v]⟩ from he]

theorem recover {A H : History} {Live : Set Acceptor} {Vis : Set World}
    (hg : Good A Live Vis H) (ps : List Acceptor) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hQ : Live ∈ tri.sys.quorums) {v₀ : Value} (hprop : Observes H.val .propose [v₀]) :
    ∃ K, Good A Live Vis K ∧ H.val ⊆ K.val ∧
      ∃ v, ∀ p ∈ Live, ∀ l : Value, ∃ t ∈ K.val, t.place = p ∧ IsEvent t .deliver [l,v] := by
  classical
  obtain ⟨p,hp,_⟩ := tri.sys.pairwiseInter hQ hQ
  let n := fresh H p
  have hn : bound H < n := fresh_gt H p
  have hnpos : 0 < n := by omega
  have hnowner : p = owner n := (fresh_owner H p).symm
  let J := batch H [p] (.some ⟨.prepare n,[]⟩)
  have hJ : Good A Live Vis J := good_batch hg [p] _ (by
    intro q hq; exact List.mem_singleton.mp hq ▸ hp) (by
    intro q hq
    have hqp := List.mem_singleton.mp hq
    subst q
    exact Or.inr (Or.inr (Or.inl ⟨n,rfl,hnpos,hnowner⟩))) (by intros; intro he; cases he)
  have no_new_accept : ∀ {t : World} {m : Nat} {v : Value}, t ∈ J.val →
      IsEvent t (.accept m) [v] → t ∈ H.val := by
    intro t m v ht he
    rcases mem_batch.mp ht with ⟨q,hq,rfl⟩ | ht
    · cases he
    · exact ht
  have no_new_promise : ∀ {t : World} {m : Nat}, t ∈ J.val →
      IsEvent t (.promise m) [] → t ∈ H.val := by
    intro t m ht he
    rcases mem_batch.mp ht with ⟨q,hq,rfl⟩ | ht
    · cases he
    · exact ht
  let K := batch J ps (.some ⟨.promise n,[]⟩)
  have hK : Good A Live Vis K := good_batch hJ ps _ (by
    intro q hq; exact (hps q).mp hq) (by
    intro q hq
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨n,rfl,hnpos,?_,?_,?_⟩)))
    · exact ⟨(p,.some ⟨.prepare n,[]⟩,H.val),batch_mem (List.mem_singleton_self _),rfl⟩
    · intro t ht m he
      have hb := rank_le_bound (no_new_promise ht.1 he)
      rw [rank_promise he] at hb
      omega
    · intro t ht m v he
      have hb := rank_le_bound (no_new_accept ht.1 he)
      rw [rank_accept he] at hb
      omega) (by intros; intro he; cases he)
  let f : Acceptor → World := fun q => (q,.some ⟨.promise n,[]⟩,J.val)
  have hprom : ∀ q ∈ Live, f q ∈ K.val ∧ (f q).place = q ∧ IsEvent (f q) (.promise n) [] :=
    fun q hq => ⟨batch_mem ((hps q).mpr hq),rfl,rfl⟩
  have hreport : ∃ v, ((∃ t k, Report Live f t ∧ IsEvent t (.accept k) [v] ∧
      ∀ u m x, Report Live f u → IsEvent u (.accept m) [x] → m ≤ k) ∨
      ((∀ t k u, Report Live f t → ¬ IsEvent t (.accept k) [u]) ∧
        Observes K.val .propose [v])) := by
    let accepted := fun k => ∃ t ∈ J.val, t.place ∈ Live ∧ ∃ v, IsEvent t (.accept k) [v]
    by_cases hex : ∃ k, accepted k
    · obtain ⟨k,hk,hmax⟩ := FiniteSaturation.bounded_max accepted id hex (bound H) (by
        intro k ⟨t,ht,_,v,he⟩
        have hh := rank_le_bound (no_new_accept ht he)
        rwa [rank_accept he] at hh)
      obtain ⟨t,ht,htp,v,het⟩ := hk
      refine ⟨v,Or.inl ⟨t,k,⟨t.place,htp,ht,rfl⟩,het,?_⟩⟩
      intro u m x ⟨q,hq,hu,huq⟩ he
      exact hmax m ⟨u,hu,huq ▸ hq,x,he⟩
    · refine ⟨v₀,Or.inr ⟨?_,?_⟩⟩
      · intro t k u ⟨q,hq,ht,htq⟩ he
        exact hex ⟨k,t,ht,htq ▸ hq,u,he⟩
      · obtain ⟨t,ht,het⟩ := hprop
        exact ⟨t,batch_subset J ps _ t (batch_subset H [p] _ t ht),het⟩
  obtain ⟨v,hrep⟩ := hreport
  let R := batch K [p] (.some ⟨.request n,[v]⟩)
  have hR : Good A Live Vis R := good_batch hK [p] _ (by
    intro q hq; exact List.mem_singleton.mp hq ▸ hp) (by
    intro q hq
    have hqp := List.mem_singleton.mp hq
    subst q
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨n,v,rfl,hnpos,hnowner,?_,Live,hQ,f,?_,hrep⟩))))
    · intro t ht u he
      have htH : t ∈ H.val := by
        rcases mem_batch.mp ht.1 with ⟨r,hr,rfl⟩ | ht
        · cases he
        · rcases mem_batch.mp ht with ⟨r,hr,rfl⟩ | ht
          · cases he
          · exact ht
      have hb := rank_le_bound htH
      rw [rank_request he] at hb
      omega
    · intro q hq
      exact hprom q hq) (by intros; intro he; cases he)
  have rank_bound : ∀ t ∈ R.val, rank t ≤ n := by
    intro t ht
    rcases mem_batch.mp ht with ⟨q,hq,rfl⟩ | ht
    · exact Nat.le_refl _
    · rcases mem_batch.mp ht with ⟨q,hq,rfl⟩ | ht
      · exact Nat.le_refl _
      · rcases mem_batch.mp ht with ⟨q,hq,rfl⟩ | ht
        · exact Nat.le_refl _
        · exact Nat.le_trans (rank_le_bound ht) (by omega)
  let B := batch R ps (.some ⟨.accept n,[v]⟩)
  have hB : Good A Live Vis B := good_batch hR ps _ (by
    intro q hq; exact (hps q).mp hq) (by
    intro q hq
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl,?_⟩)))))
    simp only [AcceptRule,if_neg (show n ≠ 0 by omega)]
    refine ⟨⟨(p,.some ⟨.request n,[v]⟩,K.val),batch_mem (List.mem_singleton_self _),rfl⟩,?_,?_⟩
    · intro t ht m he
      have hh := rank_bound t ht.1
      rwa [rank_promise he] at hh
    · intro t ht m u he
      have hh := rank_bound t ht.1
      rwa [rank_accept he] at hh) (by intros; intro he; cases he)
  have hcert : ∀ q ∈ Live, ∃ t ∈ B.val, t.place = q ∧ IsEvent t (.accept n) [v] :=
    fun q hq => ⟨(q,.some ⟨.accept n,[v]⟩,R.val),batch_mem ((hps q).mpr hq),rfl,rfl⟩
  let D₀ := batch B ps (.some ⟨.deliver,[(0 : Value),v]⟩)
  have hD₀ : Good A Live Vis D₀ := good_batch hB ps _ (by
    intro q hq; exact (hps q).mp hq) (by
    intro q hq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0,v,rfl,n,Live,hQ,hcert⟩))))))
    (by intros; intro he; cases he)
  let D₁ := batch D₀ ps (.some ⟨.deliver,[(1 : Value),v]⟩)
  have hD₁ : Good A Live Vis D₁ := good_batch hD₀ ps _ (by
    intro q hq; exact (hps q).mp hq) (by
    intro q hq
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1,v,rfl,n,Live,hQ,?_⟩)))))
    intro q hq
    obtain ⟨t,ht,htq,het⟩ := hcert q hq
    exact ⟨t,batch_subset B ps _ t ht,htq,het⟩) (by intros; intro he; cases he)
  have hsub : H.val ⊆ D₁.val := fun t ht =>
    batch_subset D₀ ps _ t (batch_subset B ps _ t (batch_subset R ps _ t
      (batch_subset K [p] _ t (batch_subset J ps _ t (batch_subset H [p] _ t ht)))))
  refine ⟨D₁,hD₁,hsub,v,?_⟩
  intro q hq l
  have hlbound := l.isLt
  have hl : l = 0 ∨ l = 1 := by
    by_cases h : l.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  rcases hl with rfl | rfl
  · exact ⟨(q,.some ⟨.deliver,[(0 : Value),v]⟩,B.val),batch_subset D₀ ps _ _
      (batch_mem ((hps q).mpr hq)),rfl,rfl⟩
  · exact ⟨(q,.some ⟨.deliver,[(1 : Value),v]⟩,D₀.val),batch_mem ((hps q).mpr hq),rfl,rfl⟩

theorem good_twice {A H : History} {Live : Set Acceptor} {Vis : Set World}
    (hg : Good A Live Vis H) (ps : List Acceptor) (hps : ∀ p, p ∈ ps ↔ p ∈ Live) :
    Good A Live Vis (ObservationClosure.twice H ps) := by
  have h₁ := good_batch hg ps † (fun p hp => (hps p).mp hp)
    (fun _ _ => Or.inl rfl) (by intros; intro he; cases he)
  exact good_batch h₁ ps † (fun p hp => (hps p).mp hp)
    (fun _ _ => Or.inl rfl) (by intros; intro he; cases he)

theorem fair_close {A H : History} {Live : Set Acceptor} {Vis : Set World}
    (hg : Good A Live Vis H) (ps : List Acceptor) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hprogress : (∃ v, ∀ p ∈ Live, ∀ l : Value, ∃ t ∈ H.val,
        t.place = p ∧ IsEvent t .deliver [l,v]) ∨
      (¬ Live ∈ tri.sys.quorums) ∨ (∀ v, ¬ Observes H.val .propose [v])) :
    Fair (model (unionHist A (ObservationClosure.twice H ps)) Live) := by
  let K := ObservationClosure.twice H ps
  let M := model (unionHist A K) Live
  have hK : Good A Live Vis K := good_twice hg ps hps
  have visible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ K.val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hK.oldLive t ht hp
    · exact ht
  have hthy : M ⊨ᵀ ThyLive symbols.liveSymb := by
    apply HiddenObservation.thyLive
      (fun t ht => mem_unionHist.mpr (Or.inr ht))
      (fun w => (model_live _ _ w).trans (hps w.place).symm)
    · intro t ht hp
      exact visible t ht ((hps t.place).mp hp)
    · intro p _; exact hK.sequential p
  refine ⟨hthy,?_⟩
  intro ⟨Q,hQ,hlive⟩ htrig
  have hLive : Live ∈ tri.sys.quorums := tri.sys.upwardClosed hQ (by
    intro q hq; exact (model_live _ _ (finalWorld M q)).mp (hlive q hq))
  rcases hprogress with ⟨v,hdel⟩ | hnoQ | hnoprop
  · refine ⟨v,?_⟩
    intro p hp l
    obtain ⟨t,ht,htp,he⟩ := hdel p ((model_live _ _ (finalWorld M p)).mp hp) l
    have htM : t ∈ M.history.val := mem_unionHist.mpr
      (Or.inr (ObservationClosure.subset_twice H ps t ht))
    exact ⟨t,htM,htp,ofEvent_iff.mpr ⟨he,htM⟩⟩
  · exact (hnoQ hLive).elim
  · exfalso
    have proposal_of_accept : ∀ {t : World} {n : Nat} {v : Value}, t ∈ K.val →
        IsEvent t (.accept n) [v] → False := by
      intro t n v ht he
      obtain ⟨p,hp,hep⟩ := accept_proposal (unionHist A K) hK.execution n t
        (mem_unionHist.mpr (Or.inr ht)) v he
      exact hnoprop v ⟨p,ObservationClosure.twice_atom_original
        (K.time_subset ht p hp) hep,hep⟩
    rcases htrig with ⟨t,ht,hl,v,p,hp,hep⟩ | ⟨t,ht,l,v,he⟩
    · have htK := visible t ht ((model_live _ _ t).mp hl)
      exact hnoprop v ⟨p,ObservationClosure.twice_atom_original
        (K.time_subset htK p hp) hep,hep⟩
    · obtain ⟨n,C,hC,hcert⟩ := deliver_rule hK.execution ht he
      obtain ⟨q,hqC,hqL⟩ := tri.sys.pairwiseInter hC hLive
      obtain ⟨a,ha,haq,hea⟩ := hcert q hqC
      have haM := (unionHist A K).time_subset ht a ha
      exact proposal_of_accept (visible a haM (haq ▸ hqL)) hea

theorem hiding_extension (M₀ : Model signature Acceptor)
    (hex : Execution M₀.history) (he : Env M₀)
    (Live : Set Acceptor) (Vis : Set World)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M' : Model signature Acceptor, Execution M'.history ∧ Fair M' ∧ Env M' ∧
      M'.learner = M₀.learner ∧ corrOf symbols M' = corrOf symbols M₀ ∧
      (∀ p h, IsLive symbols M' p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M₀.history.val →
        w.place ∈ Live ∧
        (∀ v : Value, ¬ IsEvent w .propose [v]) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis := by
  classical
  let ps := (List.finRange 3).filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hp => ⟨List.mem_ofFn.mpr ⟨p,rfl⟩,hp⟩⟩
  let W := filterHist M₀.history Vis hdown
  have hW : ∀ t, t ∈ W.val ↔ t ∈ M₀.history.val ∧ t ∈ Vis := fun _ => mem_filterHist
  have hgood : Good M₀.history Live Vis W := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro t ht
      rcases mem_unionHist.mp ht with ht | ht
      · exact hex t ht
      · exact hex t ((hW t).mp ht).1
    · intro t ht hp
      exact (hW t).mpr ⟨ht,hvis t ht hp⟩
    · intro t ht _
      exact ((hW t).mp ht).2
    · intro p
      exact isSequential_of_events_in (fun t ht _ => by
        rcases mem_unionHist.mp ht with ht | ht
        · exact ht
        · exact ((hW t).mp ht).1) (he.2.2 p)
    · intro t ht hn
      exact (hn ((hW t).mp ht).1).elim
  have completed : ∃ H, Good M₀.history Live Vis H ∧
      Fair (model (unionHist M₀.history (ObservationClosure.twice H ps)) Live) := by
    by_cases hQ : Live ∈ tri.sys.quorums
    · by_cases hp : ∃ v, Observes W.val .propose [v]
      · obtain ⟨v,hv⟩ := hp
        obtain ⟨H,hH,_,u,hu⟩ := recover hgood ps hps hQ hv
        exact ⟨H,hH,fair_close hH ps hps (Or.inl ⟨u,hu⟩)⟩
      · exact ⟨W,hgood,fair_close hgood ps hps (Or.inr (Or.inr
          (fun v hv => hp ⟨v,hv⟩)))⟩
    · exact ⟨W,hgood,fair_close hgood ps hps (Or.inr (Or.inl hQ))⟩
  obtain ⟨H,hH,hfair⟩ := completed
  let K := ObservationClosure.twice H ps
  have hK : Good M₀.history Live Vis K := good_twice hH ps hps
  refine ⟨model (unionHist M₀.history K) Live,hK.execution,hfair,
    ⟨rfl,model_correlation _ _,hK.sequential⟩,he.1.symm,
    (model_correlation _ _).trans he.2.1.symm,
    fun p h => model_live _ _ (p,†,h),fun t ht => mem_unionHist.mpr (Or.inl ht),?_⟩
  intro w hw hold
  have hwK := (mem_unionHist.mp hw).resolve_left hold
  refine ⟨(hK.newOnly w hwK hold).1,(hK.newOnly w hwK hold).2,?_⟩
  intro u hu huold
  exact hK.oldVisible u (K.time_subset hwK u hu) huold

def protocol : Protocol signature Acceptor symbols where
  executions := fun M => Execution M.history
  env := Env
  fair := Fair
  fair_sequential := by
    intro M hf p hp
    exact thyLive_liveSeq hf.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) hp
  fair_observes := by
    intro M hf p hp w hw E hE hlw
    have ha := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (.event E)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have hpre : ⟪finalWorld M p⟫ ⊨[M] ⤒ᶠ (♢ᶠ↓[[]] (symbols.live ∧ᶠ Formula.ofEvent E)) := by
      apply (Sat.atEnd ..).mpr
      exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w hlw (ofEvent_iff.mpr ⟨hE,hw⟩)⟩
    obtain ⟨e,he,hep,ho⟩ := (Sat.sometime ..).mp (ha hpre hp)
    exact ⟨e,he,hep,observedAt_iff.mpr ho⟩
  local_closure := by
    intro M h t ht
    cases he : t.event with
    | none => exact Or.inl he
    | some E =>
      obtain ⟨N,hN,_,_,htN⟩ := h t ht E he
      exact hN t htN
  propose_free := by
    intro M N hM _ _ w v he hiff t ht
    rcases (hiff t).mp ht with ht | rfl
    · exact hM t ht
    · exact Or.inr (Or.inl ⟨v,he⟩)
  fair_completion := by
    intro M hex he Live _
    obtain ⟨N,hN,hf,heN,hT,hκ,hlive,hsub,hnew⟩ :=
      hiding_extension M hex he Live Set.univ (by intros; trivial) (by intros; trivial)
    exact ⟨N,hN,hf,heN,hT,hκ,hlive,hsub,fun w hw hn =>
      ⟨(hnew w hw hn).1,(hnew w hw hn).2.1⟩⟩

theorem protocol_agreement : protocol.Agreement := by
  intro M hex he a b v u _ hv hu
  obtain ⟨d,hd,hed⟩ := hv
  obtain ⟨e,he',hee⟩ := hu
  obtain ⟨n,hn⟩ := delivery_chosen hex hd (ofEvent_iff.mp hed).1
  obtain ⟨m,hm⟩ := delivery_chosen hex he' (ofEvent_iff.mp hee).1
  exact chosen_agree M.history hex he.2.2 hn hm

theorem protocol_correct : protocol.Correct := by
  refine ⟨protocol_agreement,?_,?_⟩
  · intro M hex he hf l v hQ hU ⟨t,ht,hl,ho⟩ p hp
    have hQ' : HasLiveQuorum M := by
      obtain ⟨Q,hQ,hall⟩ := hQ
      exact ⟨Q,by simpa only [he.1] using hQ,hall⟩
    have hprop : LiveObservedProposal M := by
      obtain ⟨s,hs,hes⟩ := ho
      exact ⟨t,ht,hl,v,s,hs,(ofEvent_iff.mp hes).1⟩
    obtain ⟨u,hu⟩ := hf.2 hQ' (Or.inl hprop)
    have hdel := hu p hp l
    obtain ⟨d,hd,hdp,hed⟩ := hu p hp l
    obtain ⟨s,hs,hes⟩ := delivery_proposal hex hd (ofEvent_iff.mp hed).1
    obtain ⟨r,hr,her⟩ := ho
    obtain ⟨value,_,honly⟩ := hU
    have hu' := honly u ⟨s,M.history.time_subset hd s hs,ofEvent_iff.mpr
      ⟨hes,M.history.time_subset hd s hs⟩⟩
    have hv' := honly v ⟨r,M.history.time_subset ht r hr,her⟩
    have huv : u = v := hu'.trans hv'.symm
    simpa only [huv] using hdel
  · intro M hex he hf a b v _ hQ hD p hp
    have hQ' : HasLiveQuorum M := by
      obtain ⟨Q,hQ,hall⟩ := hQ
      exact ⟨Q,by simpa only [he.1] using hQ,hall⟩
    have hD' : HasDelivery M := by
      obtain ⟨t,ht,het⟩ := hD
      exact ⟨t,ht,a,v,(ofEvent_iff.mp het).1⟩
    obtain ⟨u,hu⟩ := hf.2 hQ' (Or.inr hD')
    have hdel := hu p hp b
    have huocc : Occurs M (symbols.deliver b u) := by
      obtain ⟨t,ht,_,het⟩ := hdel
      exact ⟨t,ht,het⟩
    have hvu := protocol_agreement M hex he a b v u
      (fun q => correlated_of_top he.2.1 _ a b) hD huocc
    simpa only [hvu] using hdel

theorem protocol_hiding : protocol.HidingCompletion := by
  intro M hex he Live Vis _ hdown hvis
  obtain ⟨N,hN,hf,heN,hT,hκ,hlive,hsub,hnew⟩ :=
    hiding_extension M hex he Live Vis hdown hvis
  exact ⟨N,hN,hf,heN,hT,hκ,hlive,hsub,fun w hw hn =>
    ⟨(hnew w hw hn).1,(hnew w hw hn).2.2⟩⟩

/-- The environment does not impose an extra honesty restriction beyond
`EnvOK` on the constant-correlation three-acceptor topology. -/
theorem env_of_standard {M : Model signature Acceptor}
    (hT : M.learner = fun _ => tri.sys) (hκ : corrOf symbols M = κTop)
    (hE : EnvOK symbols M) : Env M := by
  refine ⟨hT,hκ,?_⟩
  let w := finalWorld M (0 : Acceptor)
  have hseq := (sat_diamond_pair_iff M w (0 : Value) (0 : Value) Formula.seq).mp
    (hE (PreHistory.happensBeforeEq_refl _)
      (correlated_of_top hκ w (0 : Value) (0 : Value)))
  have h01 : (fun p : Acceptor => p = 0 ∨ p = 1) ∈ (M.learner (0 : Value)).quorums := by
    rw [hT]
    exact Or.inl ⟨Or.inl rfl,Or.inr rfl⟩
  have h02 : (fun p : Acceptor => p = 0 ∨ p = 2) ∈ (M.learner (0 : Value)).quorums := by
    rw [hT]
    exact Or.inr (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩)
  have h12 : (fun p : Acceptor => p = 1 ∨ p = 2) ∈ (M.learner (0 : Value)).quorums := by
    rw [hT]
    exact Or.inr (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩)
  have s0 : isSequential (Event := Event) (0 : Acceptor) M.history.val := by
    obtain ⟨q,hq,hs⟩ := hseq _ h01 _ h02
    rcases hq.1 with rfl | rfl
    · exact hs
    · rcases hq.2 with he | he <;> cases he
  have s1 : isSequential (Event := Event) (1 : Acceptor) M.history.val := by
    obtain ⟨q,hq,hs⟩ := hseq _ h01 _ h12
    rcases hq.1 with rfl | rfl
    · rcases hq.2 with he | he <;> cases he
    · exact hs
  have s2 : isSequential (Event := Event) (2 : Acceptor) M.history.val := by
    obtain ⟨q,hq,hs⟩ := hseq _ h02 _ h12
    rcases hq.1 with rfl | rfl
    · rcases hq.2 with he | he <;> cases he
    · exact hs
  intro p
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
    by_cases h0 : p.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : p.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by have := p.isLt; omega)))
  rcases hp with rfl | rfl | rfl
  · exact s0
  · exact s1
  · exact s2

namespace Witness

def Q : Set Acceptor := fun p => p = 0 ∨ p = 2

def proposal : World := (0,.some ⟨.propose,[(0 : Value)]⟩,.mk [])

def proposed : History := singleHist 0 (.some ⟨.propose,[(0 : Value)]⟩)

def accepted : History := batch proposed [0,2] (.some ⟨.accept 0,[(0 : Value)]⟩)

def acceptance (p : Acceptor) : World := (p,.some ⟨.accept 0,[(0 : Value)]⟩,proposed.val)

def delivery : World := (2,.some ⟨.deliver,[(0 : Value),(0 : Value)]⟩,accepted.val)

def history : History := append accepted 2 (.some ⟨.deliver,[(0 : Value),(0 : Value)]⟩)

theorem proposal_mem : proposal ∈ proposed.val := mem_singleHist.mpr rfl

theorem accept_mem {p : Acceptor} (hp : p ∈ Q) : acceptance p ∈ accepted.val := by
  apply batch_mem
  rcases hp with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem Q_quorum : Q ∈ tri.sys.quorums :=
  Or.inr (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩)

theorem prefix_rules : Execution history := by
  intro t ht
  rcases mem_append.mp ht with rfl | ht
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨0,0,rfl,0,Q,Q_quorum,?_⟩)))))
    intro q hq
    exact ⟨acceptance q,accept_mem hq,rfl,rfl⟩
  · rcases mem_batch.mp ht with ⟨p,hp,rfl⟩ | ht
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,0,rfl,?_⟩)))))
      simp only [AcceptRule]
      refine ⟨trivial,⟨proposal,proposal_mem,rfl⟩,?_,?_⟩
      · intro t ht n he
        have htp := mem_singleHist.mp ht.1
        subst t
        cases he
      · intro t ht n u he
        have htp := mem_singleHist.mp ht.1
        subst t
        cases he
    · have htp := mem_singleHist.mp ht
      subst t
      exact Or.inr (Or.inl ⟨0,rfl⟩)

theorem prefix_sequential : ∀ p, isSequential (Event := Event) p history.val := by
  intro p
  apply HBB4.Stable.Construction.append_sequential_iff.mpr
  intro t u ht hu htp hup
  rcases mem_batch.mp ht with ⟨q,hq,rfl⟩ | ht
  · rcases mem_batch.mp hu with ⟨r,hr,rfl⟩ | hu
    · exact Or.inr (Or.inr (by
        have he : q = r := htp.trans hup.symm
        rw [he]))
    · exact Or.inr (Or.inl hu)
  · rcases mem_batch.mp hu with ⟨r,hr,rfl⟩ | hu
    · exact Or.inl ht
    · have ht' := mem_singleHist.mp ht
      have hu' := mem_singleHist.mp hu
      exact Or.inr (Or.inr (ht'.trans hu'.symm))

theorem delivery_mem : delivery ∈ history.val := append_mem _ _ _

theorem delivery_depth : worldDepth delivery = 3 := rfl

theorem delivery_uses : UsesOnly Q delivery := by
  refine ⟨Or.inr rfl,?_⟩
  intro t ht
  rcases mem_batch.mp ht with ⟨p,hp,rfl⟩ | ht
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    · have hp' := List.mem_singleton.mp hp
      exact Or.inr hp'
  · have ht' := mem_singleHist.mp ht
    subst t
    exact Or.inl rfl

theorem delivery_honest : HonestCone delivery := by
  intro p
  apply isSequential_of_events_in _ (prefix_sequential p)
  intro t ht _
  rcases mem_cone.mp ht with rfl | ht
  · exact delivery_mem
  · exact history.time_subset delivery_mem t ht

theorem delivery_after : AfterProposal symbols delivery := by
  intro t ht htp
  refine ⟨proposal,?_,(0 : Value),rfl⟩
  rcases mem_cone.mp ht with rfl | ht
  · exact batch_subset proposed [0,2] _ _ proposal_mem
  · rcases mem_batch.mp ht with ⟨p,hp,rfl⟩ | ht
    · exact proposal_mem
    · have ht' := mem_singleHist.mp ht
      subst t
      cases htp

theorem prefix_proposal {t : World} (ht : t ∈ history.val) {v : Value}
    (he : IsEvent t .propose [v]) : v = 0 := by
  rcases mem_append.mp ht with rfl | ht
  · cases he
  · rcases mem_batch.mp ht with ⟨p,hp,rfl⟩ | ht
    · cases he
    · have ht' := mem_singleHist.mp ht
      subst t
      exact value_eq he rfl

end Witness

/-- A fair zero-budget execution with a live quorum and a unique live-observed
proposal, containing an honest quorum-only delivery at depth three. -/
theorem fair_depth_three :
    ∃ M ∈ protocol.executions, protocol.env M ∧ protocol.fair M ∧
      (∃ Q ∈ (M.learner (0 : Value)).quorums,
        ∀ p ∈ Q, IsLive symbols M p M.history.val) ∧
      UniqueOccurrence M symbols.propose ∧
      (∃ e ∈ M.history.val, IsLive symbols M e.place e.time ∧
        ObservedAt M e (symbols.propose (0 : Value))) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] symbols.deliver (0 : Value) (0 : Value)) ∧
        IsLive symbols M d.place d.time ∧ UsesOnly Witness.Q d ∧ HonestCone d ∧
        AfterProposal symbols d ∧ worldDepth d = 3 := by
  let M₀ := model Witness.history ∅
  have he : protocol.env M₀ := ⟨rfl,model_correlation _ _,Witness.prefix_sequential⟩
  obtain ⟨M,hM,hf,heM,hT,hκ,hlive,hsub,hnew⟩ := protocol.fair_completion
    M₀ Witness.prefix_rules he Witness.Q (fun p _ => Witness.prefix_sequential p)
  have hpH : Witness.proposal ∈ Witness.history.val := append_subset _ _ _ _
    (batch_subset _ _ _ _ Witness.proposal_mem)
  have hpM := hsub _ hpH
  have hdM := hsub _ Witness.delivery_mem
  have haH : Witness.acceptance 0 ∈ Witness.history.val := append_subset _ _ _ _
    (Witness.accept_mem (Or.inl rfl))
  have haM := hsub _ haH
  refine ⟨M,hM,heM,hf,⟨Witness.Q,?_,fun p hp => (hlive p _).mpr hp⟩,
    ⟨(0 : Value),⟨Witness.proposal,hpM,ofEvent_iff.mpr ⟨rfl,hpM⟩⟩,?_⟩,
    ⟨Witness.acceptance 0,haM,(hlive 0 _).mpr (Or.inl rfl),
      ⟨Witness.proposal,Witness.proposal_mem,ofEvent_iff.mpr ⟨rfl,hpM⟩⟩⟩,
    Witness.delivery,hdM,ofEvent_iff.mpr ⟨rfl,hdM⟩,
    (hlive 2 _).mpr (Or.inr rfl),Witness.delivery_uses,Witness.delivery_honest,
    Witness.delivery_after,Witness.delivery_depth⟩
  · rw [hT]
    exact Witness.Q_quorum
  · intro v ⟨t,ht,het⟩
    have htH : t ∈ Witness.history.val := by
      apply Classical.byContradiction
      intro hn
      exact (hnew t ht hn).2 v (ofEvent_iff.mp het).1
    exact Witness.prefix_proposal htH (ofEvent_iff.mp het).1

/-- The second value needs a positive recovery ballot, whose prepare, promise,
request, acceptance, and delivery give five strictly ordered causal events. -/
theorem nonpreferred_delivery_depth {H : History} (hex : Execution H)
    {d : World} (hd : d ∈ H.val) {l : Value}
    (hdel : IsEvent d .deliver [l,1]) : 5 ≤ worldDepth d := by
  obtain ⟨n,Q,hQ,hcert⟩ := deliver_rule hex hd hdel
  obtain ⟨q,hq,_⟩ := tri.sys.pairwiseInter hQ hQ
  obtain ⟨a,ha,_,hea⟩ := hcert q hq
  have haH := H.time_subset hd a ha
  have hr := accept_rule hex haH hea
  have hn : n ≠ 0 := by
    intro hn
    simp only [AcceptRule,if_pos hn] at hr
    exact (by decide : (1 : Value) ≠ 0) hr.1
  simp only [AcceptRule,if_neg hn] at hr
  obtain ⟨r,hr,her⟩ := hr.1
  have hrH := H.time_subset haH r hr
  obtain ⟨_,_,_,R,hR,f,hprom,_⟩ := request_rule hex hrH her
  obtain ⟨p,hp,_⟩ := tri.sys.pairwiseInter hR hR
  have hf := hprom p hp
  have hfH := H.time_subset hrH (f p) hf.1
  obtain ⟨s,hs,_⟩ := (promise_rule hex hfH hf.2.2).2.1
  have hsdepth := worldDepth_pos s
  have hsf := worldDepth_lt_of_accessible hs
  have hfr := worldDepth_lt_of_accessible hf.1
  have hra := worldDepth_lt_of_accessible hr
  have had := worldDepth_lt_of_accessible ha
  omega

/-- info: 'ModalDistribution.LowerBound.Asymmetric.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

/-- info: 'ModalDistribution.LowerBound.Asymmetric.protocol_hiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_hiding

/-- info: 'ModalDistribution.LowerBound.Asymmetric.fair_depth_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_depth_three

/-- info: 'ModalDistribution.LowerBound.Asymmetric.nonpreferred_delivery_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonpreferred_delivery_depth

end ModalDistribution.LowerBound.Asymmetric
