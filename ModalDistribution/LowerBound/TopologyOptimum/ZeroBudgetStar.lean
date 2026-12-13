import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepth
import ModalDistribution.LowerBound.HBB4Analysis.LocalThreeAcceptors
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryCompletion

/-! # Exact depth two on compulsory-signer topologies

The depth lower bound follows from AfterProposal alone. For the upper bound,
the specified deliverer and the proposal author are distinct. Either one may be
the compulsory signer. This covers every designated deliverer of every
nonsingleton quorum, simultaneously for all values and learners. -/

namespace ModalDistribution.LowerBound.TopologyDepth

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

omit [Nonempty P] in
/-- A strict proposal predecessor of the deliverer is at depth at least one. -/
theorem after_lower {S : Signature} {sym : ThyHBB4.ProtocolSignature S}
    {d : World P S.EventType} (h : AfterProposal sym d) : 2 ≤ worldDepth d := by
  obtain ⟨s,hs,_⟩ := h d (mem_cone.mpr (Or.inl rfl)) rfl
  have hlt := worldDepth_lt_of_accessible hs
  have hpos := worldDepth_pos s
  omega

/-- If two correlated quorums meet only at the compulsory signer, the standard
environment itself forces that participant to be sequential. -/
theorem env_equiv (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    {a b : V} {U W : Set P} (hU : U ∈ (T a).quorums) (hW : W ∈ (T b).quorums)
    (only : ∀ p, p ∈ U → p ∈ W → p = hub) (corr : ∀ p h, κ p h a b)
    {M : Model (signature V) P} (hT : M.learner = T) (hκ : corrOf (σ V) M = κ) :
    Env T κ hub M ↔ EnvOK (σ V) M := by
  constructor
  · intro he w hw l k _
    apply (sat_diamond_pair_iff (M := M) (w := w) (l := l) (l' := k) (φ := Formula.seq)).mpr
    intro Q hQ R hR
    exact ⟨hub,⟨every l Q (hT ▸ hQ),every k R (hT ▸ hR)⟩,
      Params.isSequential_mono (PreHistory.subset_of_happensBeforeEq
        (fun _ h => History.subset_of_happensBefore h) hw) he.2.2⟩
  · intro he
    let w := finalWorld M hub
    have hc : Correlated M (σ V).correlationSymb w a b := by
      change corrOf (σ V) M w.place w.time a b
      rw [hκ]; exact corr _ _
    obtain ⟨q,hq,hs⟩ := (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
      (φ := Formula.seq)).mp (he (PreHistory.happensBeforeEq_refl _) hc) U (hT ▸ hU) W (hT ▸ hW)
    exact ⟨hT,hκ,only _ hq.1 hq.2 ▸ hs⟩

/-- A good execution fixes the live set and actual authors, and has a unique
proposal tuple. It excludes the HBB4 all-sequential-echo prerequisite at every
possible view of the final history. -/
def GoodExecution (Proto : Protocol (signature V) P (σ V)) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (Q : Set P) (p q : P) (l v : V) (n : Nat) : Prop :=
  ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ M.learner = T ∧ corrOf (σ V) M = κ ∧
    (∀ k h, IsLive (σ V) M k h ↔ k ∈ Q) ∧ PaddedEcho.HappyCase M l v ∧
    (∃ s ∈ M.history.val, s.place = p ∧ s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ t ∈ M.history.val, ∀ u, t.event = .some ⟨.propose,[u]⟩ → t = s) ∧
    (∀ (w : World P (Event V)), w.time ⪯ M.history.val → ∀ u, ¬ (⟪w⟫ ⊨[M] (symbols 0).seqEchoes u)) ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (σ V).deliver l v) ∧ d.place = q ∧ UsesOnly Q d ∧
      HonestCone d ∧ AfterProposal (σ V) d ∧ worldDepth d = n

theorem at_least_two {Proto : Protocol (signature V) P (σ V)} {T κ Q p q l v n}
    (h : GoodExecution Proto T κ Q p q l v n) : 2 ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,d,_,_,_,_,_,h,hdepth⟩ := h
  exact hdepth ▸ after_lower h

theorem good_at_depth (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (l v : V) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) (role : p = hub ∨ q = hub) (n : Nat) (hn : 2 ≤ n) :
    GoodExecution (protocol T κ hub ps allP vs allV) T κ Q p q l v n := by
  let S := singleHist p (.some (⟨.propose,[v]⟩ : Event V))
  let s : World P (Event V) := (p,.some ⟨.propose,[v]⟩,.mk [])
  let K := PaddedEcho.Completion.pad (n-2) S q
  let H := append K q (.some ⟨.deliverSlow,[l,v]⟩)
  let d : World P (Event V) := (q,.some ⟨.deliverSlow,[l,v]⟩,K.val)
  have hs : s ∈ S.val := mem_singleHist.mpr rfl
  have hsK : s ∈ K.val := PaddedEcho.Completion.pad_subset _ S q s hs
  have hd : d ∈ H.val := append_mem _ _ _
  have seq (k : P) : isSequential k H.val := by
    apply append_sequential_iff.mpr
    apply PaddedEcho.Witness.pad_sequential
    intro x y hx hy _ _
    exact Or.inr (Or.inr ((mem_singleHist.mp hx).trans (mem_singleHist.mp hy).symm))
  have hr : Rules hub H := by
    intro t ht E hE
    rcases mem_append.mp ht with rfl | ht
    · apply Or.inr
      refine ⟨l,v,rfl,?_⟩
      rcases role with h | h
      · exact Or.inr ⟨fun hh => hpq (h.trans hh.symm),s,hsK,h,Or.inl ⟨rfl,fun u hu => nomatch hu⟩⟩
      · refine Or.inl ⟨h,⟨s,hsK,rfl⟩,?_⟩
        rintro u ⟨t₀,ht₀,htok⟩
        obtain ⟨E,hE⟩ := token_atom htok
        have hS : t₀ ∈ S.val := PaddedEcho.Witness.pad_atom ht₀ hE
        have ht' : t₀ = s := mem_singleHist.mp hS
        subst t₀
        exact (hpq (htok.1.trans h.symm)).elim
    · have hS : t ∈ S.val := PaddedEcho.Witness.pad_atom ht hE
      obtain rfl : t = s := mem_singleHist.mp hS
      exact Or.inl ⟨v,rfl⟩
  let M₀ := PaddedEcho.run T κ ∅ H
  let Proto := protocol T κ hub ps allP vs allV
  have he : Proto.env M₀ := ⟨rfl,PaddedEcho.run_corr _ _ _ _,seq hub⟩
  obtain ⟨M,hM,hf,heM,hT,hκ,hL,hsub,hnew⟩ :=
    Proto.fair_completion M₀ hr he Q (fun k _ => seq k)
  have hsM := hsub s (append_subset _ _ _ s hsK)
  have hdM := hsub d hd
  have uniq {w : World P (Event V)} (hw : w ∈ M.history.val) {u : V}
      (hu : w.event = .some ⟨.propose,[u]⟩) : w = s ∧ u = v := by
    by_cases old : w ∈ H.val
    · rcases mem_append.mp old with rfl | h
      · cases hu
      · have hS : w ∈ S.val := PaddedEcho.Witness.pad_atom h hu
        obtain rfl : w = s := mem_singleHist.mp hS
        exact ⟨rfl,by
          have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hu)).symm
          simp at hs; exact hs⟩
    · exact ((hnew w hw old).2 u hu).elim
  have shape : ∀ i t, t ∈ (PaddedEcho.Completion.pad i S q).val →
      t = s ∨ (t.place = q ∧ s ≪ t) := by
    intro i
    induction i with
    | zero => intro t ht; exact Or.inl (mem_singleHist.mp ht)
    | succ i ih =>
      intro t ht
      rcases mem_append.mp ht with rfl | ht
      · exact Or.inr ⟨rfl,PaddedEcho.Completion.pad_subset i S q s hs⟩
      · exact ih t ht
  have depth : worldDepth d = n := by
    change PreHistory.height (PaddedEcho.Completion.pad (n-2) S q).val = n
    rw [PaddedEcho.Witness.height_pad]
    have : PreHistory.height S.val = 2 := rfl
    omega
  have liveq : IsLive (σ V) M q d.time := (hL q _).mpr hq
  refine ⟨M,hM,heM,hf,hT,hκ.trans he.2.1,hL,?_,⟨s,hsM,rfl,rfl,
    fun w hw u hu => (uniq hw hu).1⟩,?_,d,hdM,ofEvent_iff.mpr ⟨rfl,hdM⟩,rfl,
    ⟨hq,fun t ht => (shape _ t ht).elim (fun eq => eq ▸ hp) (fun h => h.1 ▸ hq)⟩,?_,?_,depth⟩
  · refine ⟨⟨Q,hT ▸ hQ,fun k hk => (hL k _).mpr hk⟩,
      ⟨v,⟨s,hsM,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩,?_⟩,d,hdM,liveq,s,hsK,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩
    rintro u ⟨w,hw,hu⟩
    exact (uniq hw (ofEvent_iff.mp hu).1).2
  · intro w hw u hh
    have hsHub := Params.isSequential_mono (PreHistory.subset_of_happensBeforeEq
      (fun _ h => History.subset_of_happensBefore h) hw) heM.2.2
    obtain ⟨x,hx,_,hxE⟩ := (HBB4.seqEchoes_iff hw u).mp hh hub hsHub
    have hxM := PreHistory.subset_of_happensBeforeEq (fun _ h => History.subset_of_happensBefore h) hw x hx
    rcases hM x hxM _ hxE with ⟨_,h⟩ | ⟨_,_,h,_⟩ <;> cases hxE.symm.trans h
  · intro k
    apply isSequential_of_events_in (H' := H.val) _ (seq k)
    intro t ht _
    rcases mem_cone.mp ht with rfl | ht
    · exact hd
    · exact H.time_subset hd t ht
  · intro t ht htp
    rcases mem_cone.mp ht with rfl | ht
    · exact ⟨s,hsK,v,rfl⟩
    · rcases shape _ t ht with rfl | h
      · exact (hpq htp).elim
      · exact ⟨s,h.2,v,rfl⟩

theorem good_two (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (l v : V) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) (role : p = hub ∨ q = hub) :
    GoodExecution (protocol T κ hub ps allP vs allV) T κ Q p q l v 2 :=
  good_at_depth T κ hub ps allP vs allV l v Q hQ p q hp hq hpq role 2 (Nat.le_refl _)

/-- For each quorum containing the compulsory signer and a second participant,
every specified deliverer has an optimal execution. -/
theorem quorum_at_depth (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (l v : V) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (q k : P) (hq : q ∈ Q) (hk : k ∈ Q) (hne : k ≠ q) (n : Nat) (hn : 2 ≤ n) :
    ∃ p ∈ Q, p ≠ q ∧ GoodExecution (protocol T κ hub ps allP vs allV) T κ Q p q l v n := by
  by_cases h : q = hub
  · exact ⟨k,hk,hne,good_at_depth T κ hub ps allP vs allV l v Q hQ k q hk hq hne (Or.inr h) n hn⟩
  · have hh := every l Q hQ
    exact ⟨hub,hh,Ne.symm h,good_at_depth T κ hub ps allP vs allV l v Q hQ hub q hh hq (Ne.symm h) (Or.inl rfl) n hn⟩

theorem quorum_optimum (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (l v : V) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (q k : P) (hq : q ∈ Q) (hk : k ∈ Q) (hne : k ≠ q) :
    ∃ p ∈ Q, p ≠ q ∧ GoodExecution (protocol T κ hub ps allP vs allV) T κ Q p q l v 2 :=
  quorum_at_depth T κ hub every ps allP vs allV l v Q hQ q k hq hk hne 2 (Nat.le_refl _)

namespace Star

abbrev Participant := Fin 3
abbrev Value := Fin 2

/-- Minimal quorums are precisely {0,1} and {0,2}, for both learners. -/
def T : Topology (signature Value) Participant := fun _ => {
  quorums := fun Q => 0 ∈ Q ∧ (1 ∈ Q ∨ 2 ∈ Q)
  nonempty := ⟨Set.univ,trivial,Or.inl trivial⟩
  upwardClosed := fun {_ _} h hs => ⟨hs h.1,h.2.elim (fun x => Or.inl (hs x)) (fun x => Or.inr (hs x))⟩
  pairwiseInter := fun {_ _} h k => ⟨0,h.1,k.1⟩ }

def left : Set Participant := fun p => p = 0 ∨ p = 1
def right : Set Participant := fun p => p = 0 ∨ p = 2

theorem environment {κ : Correlation (signature Value) Participant} (refl : ∀ p h, κ p h (0 : Value) (0 : Value))
    {M : Model (signature Value) Participant} (hT : M.learner = T) (hκ : corrOf (σ Value) M = κ) :
    Env T κ 0 M ↔ EnvOK (σ Value) M := by
  apply env_equiv T κ 0 (fun _ _ h => h.1) (a := 0) (b := 0) (U := left) (W := right)
    ⟨Or.inl rfl,Or.inl (Or.inr rfl)⟩ ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩ _ refl hT hκ
  intro p h g
  rcases h with h | h
  · exact h
  · rcases g with g | g
    · exact g
    · exact (by decide : (1 : Participant) ≠ 2) (h.symm.trans g) |>.elim

abbrev ps : List Participant := List.finRange 3
abbrev vs : List Value := List.finRange 2
theorem allP (p : Participant) : p ∈ ps := List.mem_ofFn.mpr ⟨p,rfl⟩
theorem allV (v : Value) : v ∈ vs := List.mem_ofFn.mpr ⟨v,rfl⟩

abbrev broadcast (κ : Correlation (signature Value) Participant) := protocol T κ 0 ps allP vs allV

theorem correct (κ : Correlation (signature Value) Participant) : (broadcast κ).Correct :=
  TopologyDepth.correct T κ 0 (fun _ _ h => h.1) ps allP vs allV

theorem hidingCompletion (κ : Correlation (signature Value) Participant) : (broadcast κ).HidingCompletion :=
  TopologyDepth.hidingCompletion T κ 0 ps allP vs allV

theorem at_depth (κ : Correlation (signature Value) Participant) (a v : Value) (Q : Set Participant)
    (hQ : Q ∈ (T a).quorums)
    (q : Participant) (hq : q ∈ Q) (n : Nat) (hn : 2 ≤ n) :
    ∃ p ∈ Q, p ≠ q ∧ GoodExecution (broadcast κ) T κ Q p q a v n := by
  have h0 := hQ.1
  have h := hQ.2
  by_cases hh : q = 0
  · rcases h with h | h
    · exact quorum_at_depth T κ 0 (fun _ _ h => h.1) ps allP vs allV a v Q hQ q 1 hq h
        (hh ▸ (by decide : (1 : Participant) ≠ 0)) n hn
    · exact quorum_at_depth T κ 0 (fun _ _ h => h.1) ps allP vs allV a v Q hQ q 2 hq h
        (hh ▸ (by decide : (2 : Participant) ≠ 0)) n hn
  · exact quorum_at_depth T κ 0 (fun _ _ h => h.1) ps allP vs allV a v Q hQ q 0 hq h0 (Ne.symm hh) n hn

theorem exact (κ : Correlation (signature Value) Participant) (a v : Value) (Q : Set Participant)
    (hQ : Q ∈ (T a).quorums)
    (q : Participant) (hq : q ∈ Q) :
    ∃ p ∈ Q, p ≠ q ∧ GoodExecution (broadcast κ) T κ Q p q a v 2 :=
  at_depth κ a v Q hQ q hq 2 (Nat.le_refl _)

theorem zero {M : Model (signature Value) Participant} (he : (broadcast κTop).env M) : DepthLE (σ Value) M 0 :=
  fun l => Nat.le_of_eq (HBB4.Local.ThreeAcceptors.maxDepth_zero he.2.1 l)

/-- Total correlation before the first proposal enters the strict past,
diagonal correlation thereafter. -/
def beforeProposal (h : PreHistory Participant (Event Value)) : Prop :=
  ¬ ∃ v, PaddedEcho.Proposed h v

def changing : Correlation (signature Value) Participant := fun _ h a b => a = b ∨ beforeProposal h

theorem changing_corr {M : Model (signature Value) Participant}
    (hk : corrOf (σ Value) M = changing) (w : World Participant (Event Value)) (a b : Value) :
    Correlated M (σ Value).correlationSymb w a b ↔ a = b ∨ beforeProposal w.time := by
  change corrOf (σ Value) M w.place w.time a b ↔ _
  rw [hk]; rfl

theorem changing_coherent {M : Model (signature Value) Participant}
    (hk : corrOf (σ Value) M = changing) : Coherent (σ Value) M := by
  have mono {w : World Participant (Event Value)} (hw : w.time ⪯ M.history.val) {a b : Value}
      (hc : Correlated M (σ Value).correlationSymb w a b) {t} (ht : t ≪ w) :
      Correlated M (σ Value).correlationSymb t a b := by
    apply (changing_corr hk t a b).mpr
    rcases (changing_corr hk w a b).mp hc with hab | hv
    · exact Or.inl hab
    · right
      rintro ⟨v,s,hs,hE⟩
      exact hv ⟨v,s,accessible_trans hw hs ht,hE⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro w _ a b h
    exact (changing_corr hk w b a).mpr (((changing_corr hk w a b).mp h).imp Eq.symm id)
  · intro w _ a b c h g
    rcases (changing_corr hk w a b).mp h with rfl | hv
    · exact g
    · exact (changing_corr hk w a c).mpr (Or.inr hv)
  · intro w hw a b h u hu _; exact mono hw h hu
  · intro w hw a b h u hu; exact mono hw h hu

theorem changing_bound {M : Model (signature Value) Participant}
    (hk : corrOf (σ Value) M = changing) : DepthLE (σ Value) M 1 := by
  classical
  intro l
  obtain ⟨ws,_,_,distinct⟩ := ThyHBB4.maxDepth_attained M (Correlated M (σ Value).correlationSymb) l
  apply Classical.byContradiction
  intro hn
  let n := ThyHBB4.maxDepth M (Correlated M (σ Value).correlationSymb) l
  let i : Fin (n+1) := ⟨0, by omega⟩
  let j : Fin (n+1) := ⟨1, by dsimp [n]; omega⟩
  let k : Fin (n+1) := ⟨2, by dsimp [n]; omega⟩
  have eqrow {s t : Fin (n+1)} (h : beforeProposal (ws s).time ↔ beforeProposal (ws t).time) :
      ThyHBB4.correlationRow (Correlated M (σ Value).correlationSymb) l (ws s) =
      ThyHBB4.correlationRow (Correlated M (σ Value).correlationSymb) l (ws t) := by
    funext a
    exact propext (((changing_corr hk _ l a).trans (or_congr Iff.rfl h)).trans (changing_corr hk _ l a).symm)
  have two (A B C : Prop) : (A ↔ B) ∨ (A ↔ C) ∨ (B ↔ C) := by
    by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp [ha,hb,hc]
  rcases two (beforeProposal (ws i).time) (beforeProposal (ws j).time) (beforeProposal (ws k).time) with h | h | h
  · exact distinct i j (by change 0 < 1; decide) (eqrow h)
  · exact distinct i k (by change 0 < 2; decide) (eqrow h)
  · exact distinct j k (by change 1 < 2; decide) (eqrow h)

theorem changing_tick : HBB4.Local.Hiding.TickInvariant changing := by
  intro p H ps
  have e : beforeProposal (ObservationClosure.layer H ps).val ↔ beforeProposal H.val := by
    constructor
    · intro h ⟨v,w,hw,hE⟩
      exact h ⟨v,w,ObservationClosure.subset_layer H ps w hw,hE⟩
    · intro h ⟨v,w,hw,hE⟩
      rcases ObservationClosure.mem_layer.mp hw with ⟨p,_,rfl⟩ | hw
      · cases hE
      · exact h ⟨v,w,hw,hE⟩
  funext a b
  exact propext (or_congr Iff.rfl e)

theorem changing_stable : HBB4.FrozenRecovery.Concrete.EnvStable T changing 0 := by
  intro M hM Live H keep
  let N := PaddedEcho.run T changing Live H
  have hk := PaddedEcho.run_corr T changing Live H
  have seq := ((environment (fun _ _ => Or.inl rfl) hM.2.1 hM.2.2).mpr hM.1.1.correlationSeq).2.2
  have e : EnvOK (σ Value) N := (environment (fun _ _ => Or.inl rfl) rfl hk).mp ⟨rfl,hk,keep _ seq⟩
  exact HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) N e (changing_coherent hk) (changing_bound hk)

/-- Every good witness under the changing correlation realizes one row change:
the sole proposal is made before any proposal, and is in the final strict past. -/
theorem changing_exact {M : Model (signature Value) Participant}
    (hk : corrOf (σ Value) M = changing) {s : World Participant (Event Value)}
    (hs : s ∈ M.history.val) {v : Value} (hE : s.event = .some ⟨.propose,[v]⟩)
    (only : ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) (a : Value) :
    ThyHBB4.maxDepth M (Correlated M (σ Value).correlationSymb) a = 1 := by
  classical
  let b : Value := if a = 0 then 1 else 0
  have hab : a ≠ b := by
    by_cases h : a = 0 <;> simp [b,h]
  have before : beforeProposal s.time := by
    rintro ⟨u,t,ht,hu⟩
    have eq := only t (M.history.time_subset hs t ht) u hu
    exact (Nat.lt_irrefl _) (eq ▸ worldDepth_lt_of_accessible ht)
  let f := finalWorld M (0 : Participant)
  have hNE : ThyHBB4.correlationRow (Correlated M (σ Value).correlationSymb) a s ≠
      ThyHBB4.correlationRow (Correlated M (σ Value).correlationSymb) a f := by
    intro h
    have hcorr : Correlated M (σ Value).correlationSymb f a b :=
      Eq.mp (congrFun h b) ((changing_corr hk s a b).mpr (Or.inr before))
    exact ((changing_corr hk f a b).mp hcorr).elim hab (fun h => h ⟨v,s,hs,hE⟩)
  apply Nat.le_antisymm (changing_bound hk a)
  apply ThyHBB4.le_maxDepth
  let path (i : Fin 2) := if i = 0 then s else f
  refine ⟨path,?_,?_,?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [path,hi]
    · exact M.time_le_of_mem hs
    · exact PreHistory.happensBeforeEq_refl _
  · intro i j h
    have hi : i = 0 := by apply Fin.ext; change i.val = 0; omega
    have hj : j ≠ 0 := by intro e; subst j; omega
    simpa [path,hi,hj] using (show s ≪ f from hs)
  · intro i j h
    have hi : i = 0 := by apply Fin.ext; change i.val = 0; omega
    have hj : j ≠ 0 := by intro e; subst j; omega
    simpa [path,hi,hj] using hNE

end Star
end ModalDistribution.LowerBound.TopologyDepth
