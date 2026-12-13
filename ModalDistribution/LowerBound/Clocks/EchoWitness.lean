import ModalDistribution.LowerBound.Clocks.EchoProtocol

/-! # Exact-depth witnesses for padded echo protocols -/
namespace ModalDistribution.LowerBound.PaddedEcho.Witness
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def proposal (p : P) (v : V) : World P (signature V).EventType :=
  (p,.some ⟨.propose,[v]⟩,.mk [])

def echoWorld (p q : P) (v : V) : World P (signature V).EventType :=
  (q,.some ⟨.echo,[v]⟩,(singleHist p (.some ⟨.propose,[v]⟩)).val)

def echoes (p q : P) (v : V) : History P (signature V).EventType :=
  unionHist (append (singleHist p (.some ⟨.propose,[v]⟩)) p (.some ⟨.echo,[v]⟩))
    (append (singleHist p (.some ⟨.propose,[v]⟩)) q (.some ⟨.echo,[v]⟩))

def runHistory (p q : P) (v l : V) (N : Nat) : History P (signature V).EventType :=
  append (Completion.pad (N-3) (echoes p q v) q) q (.some ⟨.deliverSlow,[l,v]⟩)

def delivery (p q : P) (v l : V) (N : Nat) : World P (signature V).EventType :=
  (q,.some ⟨.deliverSlow,[l,v]⟩,(Completion.pad (N-3) (echoes p q v) q).val)

omit [Nonempty P] in
 theorem mem_echoes {p q : P} {v : V} {t : World P (signature V).EventType} :
    t ∈ (echoes p q v).val ↔ t = echoWorld p p v ∨ t = echoWorld p q v ∨ t = proposal p v := by
  simp only [echoes,mem_unionHist,mem_append,mem_singleHist,echoWorld,proposal]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)

omit [Nonempty P] in
 theorem height_append (H : History P (signature V).EventType) (p : P)
    (e : MaybeEvent (signature V).EventType) :
    PreHistory.height (append H p e).val = PreHistory.height H.val + 1 := by
  apply Nat.le_antisymm
  · apply PreHistory.height_mk_le
    intro t ht
    change t ∈ (p,e,H.val) :: H.val.toList at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (PreHistory.height_lt_of_happensBefore
        (History.happensBefore_of_mem (mem_toList.mp ht)))
  · exact Nat.succ_le_of_lt (PreHistory.height_lt_of_happensBefore
      (History.happensBefore_of_mem (append_mem H p e)))

omit [Nonempty P] in
 theorem height_pad (n : Nat) (H : History P (signature V).EventType) (p : P) :
    PreHistory.height (Completion.pad n H p).val = PreHistory.height H.val + n := by
  induction n with
  | zero => exact (Nat.add_zero _).symm
  | succ n ih => rw [Completion.pad,height_append,ih]; omega

omit [Nonempty P] in
 theorem height_echoes (p q : P) (v : V) : PreHistory.height (echoes p q v).val = 3 := by
  apply Nat.le_antisymm
  · apply PreHistory.height_mk_le
    intro t ht
    have ht' : t ∈ (echoes p q v).val := ht
    rcases mem_echoes.mp ht' with rfl | rfl | rfl
    · change 2 ≤ 2; omega
    · change 2 ≤ 2; omega
    · change 1 ≤ 2; omega
  · have h := PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem
      ((mem_echoes (q := q)).mpr (Or.inl (rfl : echoWorld p p v = echoWorld p p v))))
    change 2 < PreHistory.height (echoes p q v).val at h
    omega

omit [Nonempty P] in
 theorem delivery_depth (p q : P) (v l : V) (N : Nat) (hN : 3 ≤ N) :
    worldDepth (delivery p q v l N) = N := by
  change PreHistory.height (Completion.pad (N-3) (echoes p q v) q).val = N
  rw [height_pad,height_echoes]
  omega

omit [Nonempty P] in
 theorem echoes_sequential (p q : P) (hpq : p ≠ q) (v : V) (r : P) :
    isSequential (Event := (signature V).EventType) r (echoes p q v).val := by
  intro s t hs ht hsp htp
  have same : s.place = t.place := hsp.trans htp.symm
  rcases mem_echoes.mp hs with rfl | rfl | rfl <;>
    rcases mem_echoes.mp ht with rfl | rfl | rfl
  · exact Or.inr (Or.inr rfl)
  · exact (hpq same).elim
  · exact Or.inr (Or.inl (mem_singleHist.mpr rfl))
  · exact (hpq same.symm).elim
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (mem_singleHist.mpr rfl))
  · exact Or.inl (mem_singleHist.mpr rfl)
  · exact Or.inl (mem_singleHist.mpr rfl)
  · exact Or.inr (Or.inr rfl)

omit [Nonempty P] in
 theorem pad_sequential (n : Nat) {H : History P (signature V).EventType} {p r : P}
    (hs : isSequential (Event := (signature V).EventType) r H.val) :
    isSequential (Event := (signature V).EventType) r (Completion.pad n H p).val := by
  induction n with
  | zero => exact hs
  | succ n ih => exact append_sequential_iff.mpr ih

omit [Nonempty P] in
 theorem prefix_sequential (p q : P) (hpq : p ≠ q) (v l : V) (N : Nat) (r : P) :
    isSequential (Event := (signature V).EventType) r (runHistory p q v l N).val :=
  append_sequential_iff.mpr (pad_sequential (N-3) (echoes_sequential p q hpq v r))

omit [Nonempty P] in
 theorem pad_atom {n : Nat} {H : History P (signature V).EventType} {p : P}
    {t : World P (signature V).EventType} {E : (signature V).EventType}
    (ht : t ∈ (Completion.pad n H p).val) (he : t.event = .some E) : t ∈ H.val := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rcases mem_append.mp ht with rfl | ht
    · cases he
    · exact ih ht

omit [Nonempty P] in
 theorem prefix_rules (T : Topology (signature V) P) (p q : P) (v l : V) (N : Nat)
    (hN : 3 ≤ N) (hQ : (fun r => r = p ∨ r = q) ∈ (T l).quorums) :
    Rules T N (runHistory p q v l N) := by
  intro t ht E he
  rcases mem_append.mp ht with rfl | ht
  · right; right
    refine ⟨l,v,rfl,?_,Nat.le_of_eq (delivery_depth p q v l N hN).symm⟩
    refine ⟨fun r => r = p ∨ r = q,hQ,?_⟩
    intro r hr
    have hmem : echoWorld p r v ∈ (echoes p q v).val := by
      rcases hr with rfl | rfl
      · exact mem_echoes.mpr (Or.inl rfl)
      · exact mem_echoes.mpr (Or.inr (Or.inl rfl))
    exact ⟨echoWorld p r v,Completion.pad_subset (N-3) (echoes p q v) q _ hmem,rfl,rfl⟩
  · have ht' := pad_atom ht he
    rcases mem_echoes.mp ht' with rfl | rfl | rfl
    · right; left
      refine ⟨v,rfl,⟨proposal p v,mem_singleHist.mpr rfl,rfl⟩,?_⟩
      intro s hs _ u hu
      have hs' : s = proposal p v := mem_singleHist.mp hs
      subst s
      cases hu
    · right; left
      refine ⟨v,rfl,⟨proposal p v,mem_singleHist.mpr rfl,rfl⟩,?_⟩
      intro s hs _ u hu
      have hs' : s = proposal p v := mem_singleHist.mp hs
      subst s
      cases hu
    · exact Or.inl ⟨v,rfl⟩

omit [Nonempty P] in
 theorem prefix_uses (p q : P) (v l : V) (N : Nat) :
    UsesOnly (fun r => r = p ∨ r = q) (delivery p q v l N) := by
  refine ⟨Or.inr rfl,?_⟩
  intro t ht
  have go : ∀ n, ∀ t ∈ (Completion.pad n (echoes p q v) q).val, t.place = p ∨ t.place = q := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rcases mem_echoes.mp ht with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    | succ n ih =>
      intro t ht
      rcases mem_append.mp ht with rfl | ht
      · exact Or.inr rfl
      · exact ih t ht
  exact go (N-3) t ht

omit [Nonempty P] in
 theorem prefix_after (p q : P) (hpq : p ≠ q) (v l : V) (N : Nat) :
    AfterProposal symbols (delivery p q v l N) := by
  intro t ht htp
  have hsH : proposal p v ∈ (echoes p q v).val := mem_echoes.mpr (Or.inr (Or.inr rfl))
  have go : ∀ n, ∀ t ∈ (Completion.pad n (echoes p q v) q).val,
      t.place = q → proposal p v ≪ t := by
    intro n
    induction n with
    | zero =>
      intro t ht htp
      rcases mem_echoes.mp ht with rfl | rfl | rfl
      · exact (hpq htp).elim
      · exact mem_singleHist.mpr rfl
      · exact (hpq htp).elim
    | succ n ih =>
      intro t ht htp
      rcases mem_append.mp ht with rfl | ht
      · exact Completion.pad_subset n (echoes p q v) q _ hsH
      · exact ih t ht htp
  refine ⟨proposal p v,?_,v,rfl⟩
  rcases mem_cone.mp ht with rfl | ht
  · exact Completion.pad_subset (N-3) (echoes p q v) q _ hsH
  · exact go (N-3) t ht htp

omit [Nonempty P] in
theorem prefix_proposal {p q : P} {v l : V} {N : Nat}
    {t : World P (signature V).EventType} (ht : t ∈ (runHistory p q v l N).val)
    {u : V} (he : t.event = .some ⟨.propose,[u]⟩) : u = v := by
  rcases mem_append.mp ht with rfl | ht
  · cases he
  · rcases mem_echoes.mp (pad_atom ht he) with rfl | rfl | rfl
    · cases he
    · cases he
    · have h := congrArg Signature.Event.args (MaybeEvent.some.inj he)
      simp at h; exact h.symm

/-- A fair, honest, quorum-only exact-depth execution for either proposed value. -/
theorem fair_exact (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hN : 3 ≤ N) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (hempty : EnvOK symbols (run T κ (∅ : Set P) emptyHist))
    (p q : P) (hpq : p ≠ q) (v l : V)
    (hQ : (fun r => r = p ∨ r = q) ∈ (T l).quorums) :
    ∃ M ∈ (PaddedEcho.protocol T κ N hstable participants hparticipants values hvalues).executions,
      (PaddedEcho.protocol T κ N hstable participants hparticipants values hvalues).env M ∧
      (PaddedEcho.protocol T κ N hstable participants hparticipants values hvalues).fair M ∧ HappyCase M l v ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] symbols.deliver l v) ∧
        UsesOnly (fun r => r = p ∨ r = q) d ∧ HonestCone d ∧
        AfterProposal symbols d ∧ worldDepth d = N := by
  let H := runHistory p q v l N
  let M₀ := run T κ (∅ : Set P) H
  let Proto := PaddedEcho.protocol T κ N hstable participants hparticipants values hvalues
  have hr : M₀ ∈ Proto.executions := prefix_rules T p q v l N hN hQ
  have hseq : ∀ r, isSequential (Event := (signature V).EventType) r H.val :=
    prefix_sequential p q hpq v l N
  have he : Proto.env M₀ := by
    refine ⟨rfl,run_corr T κ ∅ H,?_⟩
    apply hstable (run T κ (∅ : Set P) emptyHist) rfl (run_corr T κ ∅ emptyHist) hempty H hr
    intro r
    exact ⟨fun _ s _ hs _ _ => (mem_emptyHist s hs).elim,fun _ => hseq r⟩
  let Live : Set P := fun r => r = p ∨ r = q
  obtain ⟨M,hrM,hfM,heM,hT,hκ,hlive,hsub,hnew⟩ := Proto.fair_completion M₀ hr he Live
    (fun r _ => hseq r)
  let d := delivery p q v l N
  have hd₀ : d ∈ H.val := append_mem _ _ _
  have hd : d ∈ M.history.val := hsub d hd₀
  have hsH : proposal p v ∈ H.val := append_subset _ _ _ _
    (Completion.pad_subset (N-3) (echoes p q v) q _ (mem_echoes.mpr (Or.inr (Or.inr rfl))))
  have hsM : proposal p v ∈ M.history.val := hsub _ hsH
  have hHappy : HappyCase M l v := by
    refine ⟨⟨Live,?_,fun r hr => (hlive r _).mpr hr⟩,⟨v,⟨proposal p v,hsM,
      ofEvent_iff.mpr ⟨rfl,hsM⟩⟩,?_⟩,?_⟩
    · rw [hT]
      exact hQ
    · intro u hu
      obtain ⟨t,ht,hte⟩ := hu
      have ht₀ : t ∈ H.val := by
        apply Classical.byContradiction
        intro hn
        exact (hnew t ht hn).2 u (ofEvent_iff.mp hte).1
      exact prefix_proposal ht₀ (ofEvent_iff.mp hte).1
    · let e := echoWorld p p v
      have heH : e ∈ H.val := append_subset _ _ _ _
        (Completion.pad_subset (N-3) (echoes p q v) q _ (mem_echoes.mpr (Or.inl rfl)))
      have heM := hsub _ heH
      exact ⟨e,heM,(hlive p _).mpr (Or.inl rfl),
        ⟨proposal p v,mem_singleHist.mpr rfl,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩⟩
  refine ⟨M,hrM,heM,hfM,hHappy,d,hd,ofEvent_iff.mpr ⟨rfl,hd⟩,
    prefix_uses p q v l N,?_,prefix_after p q hpq v l N,delivery_depth p q v l N hN⟩
  intro r
  apply isSequential_of_events_in (H' := H.val) ?_ (hseq r)
  intro t ht _
  rcases mem_cone.mp ht with rfl | ht
  · exact hd₀
  · exact H.time_subset hd₀ t ht

end ModalDistribution.LowerBound.PaddedEcho.Witness
