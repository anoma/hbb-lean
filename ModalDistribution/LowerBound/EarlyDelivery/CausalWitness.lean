import ModalDistribution.LowerBound.EarlyDelivery.CausalActions
import ModalDistribution.LowerBound.EarlyDelivery.CausalProtocol
import ModalDistribution.LowerBound.FiniteHistories.LayeredHistory
import ModalDistribution.LowerBound.FiniteHistories.GlobalCausalEnvironment

/-! # A depth-`B + 3` witness for the globally causal compiler -/

namespace ModalDistribution.LowerBound.Causal.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable (ps : List P) (q₀ : P) (l v : V) (B : Nat)

def actors (k : Nat) : List P := if k = 0 then [q₀] else ps

def label : Nat → MaybeEvent (signature V).EventType
  | 0 => .some ⟨.propose,[v]⟩
  | 1 => .some ⟨.echo,[v]⟩
  | k+2 => .some ⟨(auxiliary B).voteSymb k,[l,v]⟩

def time := Layers.time (actors ps q₀) (label l v B)
def event := Layers.event (actors ps q₀) (label l v B)
def history : History P (signature V).EventType :=
  ⟨time ps q₀ l v B (B+3),Layers.hered _ _ _⟩

omit [Nonempty P] in
theorem label_echo {k : Nat} {u : V}
    (he : label l v B k = .some ⟨.echo,[u]⟩) : k = 1 ∧ u = v := by
  match k with
  | 0 => cases he
  | 1 => exact ⟨rfl,by simp [label] at he; exact he.symm⟩
  | k+2 =>
    by_cases hk : k = B <;> simp [label,auxiliary,symbols,hk] at he

omit [Nonempty P] in
theorem label_vote {k n : Nat} {a u : V}
    (he : label l v B k = .some ⟨(auxiliary B).voteSymb n,[a,u]⟩) :
    k = n+2 ∧ a = l ∧ u = v := by
  match k with
  | 0 =>
    by_cases hn : n = B <;> simp [label,auxiliary,symbols,hn] at he
  | 1 =>
    by_cases hn : n = B <;> simp [label,auxiliary,symbols,hn] at he
  | k+2 =>
    have hh := MaybeEvent.some.inj he
    have hk := auxiliary_vote_injective B (congrArg Signature.Event.sym hh)
    have ha := congrArg Signature.Event.args hh
    simp only [List.cons.injEq,and_true] at ha
    exact ⟨by omega,ha.1.symm,ha.2.symm⟩

omit [Nonempty P] in
theorem label_proposal {k : Nat} {u : V}
    (he : label l v B k = .some ⟨.propose,[u]⟩) : k = 0 ∧ u = v := by
  match k with
  | 0 => exact ⟨rfl,by simp [label] at he; exact he.symm⟩
  | 1 => cases he
  | k+2 =>
    by_cases hk : k = B <;> simp [label,auxiliary,symbols,hk] at he

omit [Nonempty P] in
theorem label_delivery {k : Nat} {a u : V}
    (he : label l v B k = .some ⟨.deliverSlow,[a,u]⟩) : u = v := by
  have hh : label l v B k = .some ⟨(auxiliary B).voteSymb B,[a,u]⟩ := by
    simpa [auxiliary] using he
  exact (label_vote l v B hh).2.2

theorem prefix_rules (C : Context V P) {Q : Set P}
    (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (hQ : Q ∈ (C.T l).quorums) :
    ∀ w ∈ (history ps q₀ l v B).val, C.Allowed B w := by
  have certificate (k j : Nat) (p : P) (hj : 0 < j) (hjk : j < k) :
      HasCert C.T l (event ps q₀ l v B k p)
        (match label l v B j with | .some E => E | .none => ⟨.echo,[v]⟩) := by
    refine ⟨Q,hQ,fun q hq => ?_⟩
    refine ⟨event ps q₀ l v B j q,Layers.event_mem _ _ hjk ?_,rfl,?_⟩
    · change q ∈ actors ps q₀ j
      rw [actors,if_neg (by omega)]
      exact (hps q).mpr hq
    · cases j with
      | zero => omega
      | succ j => cases j <;> rfl
  intro w hw E hE
  obtain ⟨k,hk,p,hp,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
  have heq : E = match label l v B k with | .some E => E | .none => ⟨.echo,[v]⟩ := by
    cases k with
    | zero => exact (MaybeEvent.some.inj hE).symm
    | succ k => cases k <;> exact (MaybeEvent.some.inj hE).symm
  have priorEcho {u : V} (h : ∃ t ∈ time ps q₀ l v B k,
      t.place = p ∧ t.event = .some ⟨.echo,[u]⟩) : u = v := by
    obtain ⟨t,ht,_,he⟩ := h
    obtain ⟨j,_,q,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    exact (label_echo l v B he).2
  have priorVote {a u : V} {n : Nat} (h : ∃ t ∈ time ps q₀ l v B k,
      t.place = p ∧ t.event = .some ⟨(auxiliary B).voteSymb n,[a,u]⟩) : u = v := by
    obtain ⟨t,ht,_,he⟩ := h
    obtain ⟨j,_,q,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    exact (label_vote l v B he).2.2
  refine ⟨?_,Or.inl ⟨?_,?_⟩⟩
  · subst E
    cases k with
    | zero => exact Or.inl ⟨v,rfl⟩
    | succ k =>
      cases k with
      | zero => exact Or.inr (Or.inl ⟨v,rfl⟩)
      | succ k => exact Or.inr (Or.inr ⟨k,by omega,l,v,rfl⟩)
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro u he
      obtain ⟨rfl,rfl⟩ := label_echo l v B he
      exact ⟨event ps q₀ l u B 0 q₀,Layers.event_mem _ _ (by omega)
        (by simp [actors]),rfl⟩
    · intro a u he
      obtain ⟨rfl,rfl,rfl⟩ := label_vote l v B he
      exact Or.inl (certificate 2 1 p (by omega) (by omega))
    · intro a u n he
      obtain ⟨rfl,rfl,rfl⟩ := label_vote l v B he
      exact certificate (n+1+2) (n+2) p (by omega) (by omega)
    · intro a u he
      cases k with
      | zero => cases he
      | succ k =>
        cases k with
        | zero => cases he
        | succ k =>
          exact (auxiliary_vote_ne_slow B k (congrArg Signature.Event.sym (MaybeEvent.some.inj he))).elim
    · intro a u he
      cases k with
      | zero => cases he
      | succ k =>
        cases k with
        | zero => cases he
        | succ k =>
          change label l v B (k+2) = .some ⟨.deliverFast,[a,u]⟩ at he
          by_cases hkn : k = B <;> simp [label,auxiliary,symbols,hkn] at he
    · intro u z he hz
      exact (label_echo l v B he).2.trans (priorEcho hz).symm
    · intro a b u z n he hz _ hne
      exact (hne ((priorVote hz).trans (label_vote l v B he).2.2.symm)).elim
  · intro a u he
    have hu := label_delivery l v B (hE.trans (congrArg MaybeEvent.some he))
    intro b z _ t ht het
    obtain ⟨j,_,q,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    exact hu.trans (label_delivery l v B het).symm

omit [Nonempty P] in
theorem prefix_proposal {t : World P (signature V).EventType}
    (ht : t ∈ (history ps q₀ l v B).val) {u : V}
    (he : t.event = .some ⟨.propose,[u]⟩) : u = v := by
  obtain ⟨k,_,p,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
  exact (label_proposal l v B he).2

omit [Nonempty P] in
theorem prefix_unique : Context.UniqueProposals (history ps q₀ l v B) := by
  intro t ht s hs u z hu hz
  exact (prefix_proposal ps q₀ l v B ht hu).trans (prefix_proposal ps q₀ l v B hs hz).symm

theorem prefix_environment (C : Context V P)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (hExists : ∃ M₀ : Model (signature V) P,
      M₀.learner = C.T ∧ corrOf (symbols B).toBase M₀ = C.κ ∧ EnvOK (symbols B).toBase M₀) :
    C.Environment B (C.run B (fun _ => False) (history ps q₀ l v B)) := by
  have hκ : corrOf (symbols B).toBase (C.run B (fun _ => False) (history ps q₀ l v B)) = C.κ :=
    EnvironmentOperations.model_correlation _ _ _ _ _
  refine ⟨rfl,hκ,?_,.unique (prefix_unique ps q₀ l v B)⟩
  exact GlobalCausalEnvironment.envOK_of_globally_causal hCM hExists _ rfl hκ
    (Layers.sequential _ _ _)

variable {Q : Set P}

omit [Nonempty P] in
theorem actors_nonempty (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (hq₀ : q₀ ∈ Q)
    (k : Nat) : ∃ p, p ∈ actors ps q₀ k := by
  by_cases hk : k = 0
  · exact ⟨q₀,by simp [actors,hk]⟩
  · exact ⟨q₀,by simpa [actors,hk] using (hps q₀).mpr hq₀⟩

omit [Nonempty P] in
theorem actors_mem (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (hq₀ : q₀ ∈ Q)
    {k : Nat} {p : P} (hp : p ∈ actors ps q₀ k) : p ∈ Q := by
  by_cases hk : k = 0
  · simp only [actors,if_pos hk,List.mem_singleton] at hp
    exact hp ▸ hq₀
  · exact (hps p).mp (by simpa only [actors,if_neg hk] using hp)

omit [Nonempty P] in
theorem delivery_mem (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (q₁ : P) (hq₁ : q₁ ∈ Q) :
    event ps q₀ l v B (B+2) q₁ ∈ (history ps q₀ l v B).val := by
  apply Layers.event_mem
  · omega
  · change q₁ ∈ actors ps q₀ (B+2)
    simpa [actors] using (hps q₁).mpr hq₁

omit [Nonempty P] in
theorem delivery_atom (q₁ : P) :
    (event ps q₀ l v B (B+2) q₁).event = .some ⟨.deliverSlow,[l,v]⟩ := by
  simp [event,Layers.event,label,auxiliary]

omit [Nonempty P] in
theorem delivery_depth (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (hq₀ : q₀ ∈ Q)
    (q₁ : P) : worldDepth (event ps q₀ l v B (B+2) q₁) = B+3 := by
  exact Layers.height_time _ _ (actors_nonempty ps q₀ hps hq₀) (B+2)

omit [Nonempty P] in
theorem delivery_uses (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (hq₀ : q₀ ∈ Q)
    (q₁ : P) (hq₁ : q₁ ∈ Q) :
    UsesOnly Q (event ps q₀ l v B (B+2) q₁) := by
  refine ⟨hq₁,?_⟩
  intro t ht
  obtain ⟨k,_,p,hp,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
  exact actors_mem ps q₀ hps hq₀ hp

omit [Nonempty P] in
theorem delivery_honest (hps : ∀ p, p ∈ ps ↔ p ∈ Q) (q₁ : P) (hq₁ : q₁ ∈ Q) :
    HonestCone (event ps q₀ l v B (B+2) q₁) := by
  let H := history ps q₀ l v B
  have hd := delivery_mem ps q₀ l v B hps q₁ hq₁
  intro p
  apply isSequential_of_events_in _ (Layers.sequential (actors ps q₀) (label l v B) (B+3) p)
  intro t ht _
  rcases mem_cone.mp ht with rfl | ht
  · exact hd
  · exact H.time_subset hd t ht

omit [Nonempty P] in
theorem delivery_after (q₁ : P) (hne : q₀ ≠ q₁) :
    AfterProposal (symbols B).toBase (event ps q₀ l v B (B+2) q₁) := by
  intro t ht htp
  refine ⟨event ps q₀ l v B 0 q₀,?_,v,rfl⟩
  rcases mem_cone.mp ht with rfl | ht
  · exact Layers.event_mem _ _ (by omega) (by simp [actors])
  · obtain ⟨k,hk,p,hp,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    by_cases hk0 : k = 0
    · subst k
      have hp0 : p = q₀ := by simpa [actors] using hp
      exact (hne (hp0.symm.trans htp)).elim
    · exact Layers.event_mem _ _ (by omega) (by simp [actors])

def HappyCase (B : Nat) (M : Model (signature V) P) (l v : V) : Prop :=
  (∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, IsLive (symbols B).toBase M p M.history.val) ∧
    UniqueOccurrence M (symbols B).propose ∧
    ∃ e ∈ M.history.val, IsLive (symbols B).toBase M e.place e.time ∧
      ObservedAt M e ((symbols B).propose v)

/-- Every nonsingleton quorum of every admitted globally causal topology has a
fair honest quorum-only witness of exact depth `B + 3`, for every value. -/
theorem fair_exact (C : Context V P) (B : Nat)
    (hCM : CausallyMonotone (symbols B).toBase C.κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (hExists : ∃ M₀ : Model (signature V) P,
      M₀.learner = C.T ∧ corrOf (symbols B).toBase M₀ = C.κ ∧ EnvOK (symbols B).toBase M₀)
    (l v : V) (Q : Set P) (hQ : Q ∈ (C.T l).quorums)
    (q₀ q₁ : P) (hq₀ : q₀ ∈ Q) (hq₁ : q₁ ∈ Q) (hne : q₀ ≠ q₁) :
    ∃ M ∈ (protocol C B hCM participants hparticipants values hvalues).executions,
      (protocol C B hCM participants hparticipants values hvalues).env M ∧
      (protocol C B hCM participants hparticipants values hvalues).fair M ∧
      HappyCase B M l v ∧
      (∀ p h, IsLive (symbols B).toBase M p h ↔ p ∈ Q) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols B).deliverSlow l v) ∧
        IsLive (symbols B).toBase M d.place d.time ∧ UsesOnly Q d ∧ HonestCone d ∧
        AfterProposal (symbols B).toBase d ∧ worldDepth d = B+3 := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Q))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Q := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hp => ⟨hparticipants p,hp⟩⟩
  let H := history ps q₀ l v B
  let M₀ := C.run B (fun _ => False) H
  let Proto := protocol C B hCM participants hparticipants values hvalues
  have hb : M₀ ∈ Proto.executions := prefix_rules ps q₀ l v B C hps hQ
  have he : Proto.env M₀ := prefix_environment ps q₀ l v B C hCM hExists
  obtain ⟨M,hM,hfair,henv,hT,hκ,hlive,hsub,hnew⟩ := Proto.fair_completion M₀ hb he Q
    (fun p _ => Layers.sequential (actors ps q₀) (label l v B) (B+3) p)
  let d := event ps q₀ l v B (B+2) q₁
  let s := event ps q₀ l v B 0 q₀
  let e := event ps q₀ l v B 1 q₀
  have hdH : d ∈ H.val := delivery_mem ps q₀ l v B hps q₁ hq₁
  have hsH : s ∈ H.val := Layers.event_mem _ _ (by omega) (by simp [actors])
  have heH : e ∈ H.val := Layers.event_mem _ _ (by omega)
    (by simpa [actors] using (hps q₀).mpr hq₀)
  have hdM := hsub d hdH
  have hsM := hsub s hsH
  have heM := hsub e heH
  have hHappy : HappyCase B M l v := by
    refine ⟨⟨Q,?_,fun q hq => (hlive q _).mpr hq⟩,
      ⟨v,⟨s,hsM,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩,?_⟩,
      ⟨e,heM,(hlive q₀ _).mpr hq₀,
        ⟨s,Layers.event_mem _ _ (by omega) (by simp [actors]),
          ofEvent_iff.mpr ⟨rfl,hsM⟩⟩⟩⟩
    · rw [hT]
      exact hQ
    · intro u ⟨t,ht,het⟩
      have htH : t ∈ H.val := by
        apply Classical.byContradiction
        intro hn
        exact (hnew t ht hn).2 u (ofEvent_iff.mp het).1
      exact prefix_proposal ps q₀ l v B htH (ofEvent_iff.mp het).1
  refine ⟨M,hM,henv,hfair,hHappy,hlive,d,hdM,
    ofEvent_iff.mpr ⟨delivery_atom ps q₀ l v B q₁,hdM⟩,
    (hlive q₁ _).mpr hq₁,delivery_uses ps q₀ l v B hps hq₀ q₁ hq₁,
    delivery_honest ps q₀ l v B hps q₁ hq₁,delivery_after ps q₀ l v B q₁ hne,
    delivery_depth ps q₀ l v B hps hq₀ q₁⟩

/-- info: 'ModalDistribution.LowerBound.Causal.Witness.fair_exact' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_exact

end ModalDistribution.LowerBound.Causal.Witness
