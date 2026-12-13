import ModalDistribution.Examples.ThyHBB4C.Semantics
import ModalDistribution.Examples.ThyHBB4C.VM

/-! A finite completed execution of `ThyHBB4C` (CM and VM) with a live participant,
a slow delivery and a fast delivery. -/
namespace ModalDistribution.Examples.ThyHBB4C.FiniteModel
open ModalDistribution.Logic PreHistory History World
open scoped Formula

private inductive Symbol where
  | propose | echo | vote (rank : Nat) | deliverSlow | deliverFast
  deriving DecidableEq
@[implicit_reducible] private def signature : Signature := ⟨Symbol, Unit, Unit⟩
private def atom (s : Symbol) (args : List Unit) : signature.EventType := ⟨s, args⟩
private def label : Nat → MaybeEvent signature.EventType
  | 0 => .some (atom .propose [()])
  | 1 => .some (atom .echo [()])
  | 2 => .some (atom (.vote 0) [(), ()])
  | 3 => .some (atom .deliverSlow [(), ()])
  | 4 => .some (atom .deliverFast [(), ()])
  | _ => †
private def entries : Nat → List (World Unit signature.EventType)
  | 0 => []
  | n + 1 => ((), label n, .mk (entries n)) :: entries n
private def time (n : Nat) : PreHistory Unit signature.EventType := .mk (entries n)
private def event (n : Nat) : World Unit signature.EventType := ((), label n, time n)

@[local simp] private theorem mem_mk (t : World Unit signature.EventType) (xs) :
    t ∈ PreHistory.mk xs ↔ t ∈ xs := Iff.rfl
private theorem mem_time (t : World Unit signature.EventType) (n : Nat) :
    t ∈ time n ↔ ∃ i, i < n ∧ t = event i := by
  induction n with
  | zero => simp [time, entries]
  | succ n ih =>
    have he : t ∈ time (n + 1) ↔ t = event n ∨ t ∈ time n := by
      change t ∈ event n :: entries n ↔ _
      exact List.mem_cons
    rw [he]
    rw [ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = n
      · subst i; exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem time_subset {i n : Nat} (h : i ≤ n) : time i ⊆ time n := by
  intro t ht
  obtain ⟨j, hj, rfl⟩ := (mem_time t i).mp ht
  exact (mem_time _ n).mpr ⟨j, by omega, rfl⟩

private theorem hered (n : Nat) : isHereditarilyTransitive (time n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [isHereditarilyTransitive_unfold]
    constructor
    · rintro h ⟨p, e, ht⟩
      obtain ⟨i, hi, he⟩ := (mem_time (p, e, h) n).mp ht
      have hh : h = time i := congrArg World.time he
      rw [hh]
      exact time_subset (by omega)
    · rintro h ⟨p, e, ht⟩
      obtain ⟨i, hi, he⟩ := (mem_time (p, e, h) n).mp ht
      have hh : h = time i := congrArg World.time he
      rw [hh]
      exact ih i hi

private theorem sequential (n : Nat) : isSequential () (time n) := by
  intro a b ha hb _ _
  obtain ⟨i, hi, rfl⟩ := (mem_time a n).mp ha
  obtain ⟨j, hj, rfl⟩ := (mem_time b n).mp hb
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact Or.inl ((mem_time _ j).mpr ⟨i, h, rfl⟩)
  · subst j; exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl ((mem_time _ i).mpr ⟨j, h, rfl⟩))

private def model : Model signature Unit where
  history := ⟨time 8, hered 8⟩
  predInterp := fun _ _ => Set.univ
  learner := fun _ => {
    quorums := {O | () ∈ O}
    nonempty := ⟨Set.univ, trivial⟩
    upwardClosed := fun {_ _} hO hsub => hsub hO
    pairwiseInter := fun {_ _} hO hO' => ⟨(), hO, hO'⟩ }

@[local simp] private theorem unit_exists (Q : Unit → Prop) :
    (∃ u, Q u) ↔ Q () := ⟨fun ⟨u, h⟩ => by cases u; exact h, fun h => ⟨(), h⟩⟩

private theorem check (Q : Unit → Prop) (ls : List signature.Value) (acc : Set Unit) :
    Sat.check model Q ls acc ↔ (() ∈ acc ∧ Q ()) := by
  induction ls generalizing acc with
  | nil => simp [Sat.check]
  | cons l ls ih =>
    simp only [Sat.check, ih]
    constructor
    · intro h
      exact ⟨(h Set.univ trivial).1.1, (h Set.univ trivial).2⟩
    · rintro ⟨ha, hq⟩ O ho
      exact ⟨⟨ha, ho⟩, hq⟩

private theorem diamondPast (w : World Unit signature.EventType)
    (ls : List signature.Value) (φ : Formula signature) :
    (⟪w⟫ ⊨[model] ♢ᶠ↓[ls] φ) ↔ ∃ t ∈ w.time, ⟪t⟫ ⊨[model] φ := by
  simp only [Formula.diamondPast, Sat, check, Set.mem_univ, true_and]

private theorem boxPast (w : World Unit signature.EventType)
    (ls : List signature.Value) (φ : Formula signature) :
    (⟪w⟫ ⊨[model] □ᶠ↓[ls] φ) ↔ ∃ t ∈ w.time, ⟪t⟫ ⊨[model] φ := by
  classical
  simp only [Formula.boxPast, Formula.box, Formula.not, Sat, check,
    Set.mem_univ, true_and]
  simp

private theorem event_actual (i : Nat) (hi : i < 8) (E : signature.EventType) :
    (⟪event i⟫ ⊨[model] Formula.ofEvent E) ↔ label i = .some E := by
  rw [Sat.ofEvent]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    have hm : event i ∈ model.history.val := (mem_time _ 8).mpr ⟨i, hi, rfl⟩
    simpa only [event, h, World.place, World.event, World.time] using hm

private theorem atom_early {t : World Unit signature.EventType} {E : signature.EventType}
    (ht : t ∈ time 8) (hE : ⟪t⟫ ⊨[model] Formula.ofEvent E) : t ∈ time 6 := by
  obtain ⟨i, hi, rfl⟩ := (mem_time _ _).mp ht
  have he := (event_actual i hi E).mp hE
  have hi6 : i < 6 := by
    by_cases hh : i < 6
    · exact hh
    have hn : label i = † := by
      have hi : i = (i - 6) + 6 := by omega
      rw [hi]
      rfl
    rw [hn] at he
    contradiction
  exact (mem_time _ 6).mpr ⟨i, hi6, rfl⟩

private theorem allowed_early {φ : Formula signature} (hφ : KnowledgeBody φ)
    (h : ∃ t ∈ time 8, ⟪t⟫ ⊨[model] φ) :
    ∃ t ∈ time 7, ⟪t⟫ ⊨[model] φ := by
  obtain ⟨t, ht, hs⟩ := h
  cases hφ with
  | event E => exact ⟨t, time_subset (show 6 ≤ 7 by omega) t (atom_early ht hs), hs⟩
  | known E =>
    obtain ⟨u, hu, hus⟩ := (diamondPast t [] _).mp hs
    have hu8 := History.subset_of_happensBefore (H := model.history) ⟨t.place, t.event, ht⟩ u hu
    refine ⟨event 6, (mem_time _ 7).mpr ⟨6, by omega, rfl⟩, ?_⟩
    exact (diamondPast (event 6) [] _).mpr ⟨u, atom_early hu8 hus, hus⟩
  | quorum l E =>
    obtain ⟨u, hu, hus⟩ := (boxPast t [l] _).mp hs
    have hu8 := History.subset_of_happensBefore (H := model.history) ⟨t.place, t.event, ht⟩ u hu
    refine ⟨event 6, (mem_time _ 7).mpr ⟨6, by omega, rfl⟩, ?_⟩
    exact (boxPast (event 6) [l] _).mpr ⟨u, atom_early hu8 hus, hus⟩

private theorem live_theory : Theory.Valid (M := model) (ThyLive ()) := by
  classical
  intro ax hax w hw
  rcases hax with rfl | rfl | ⟨ls, φ, ha, rfl⟩ | ⟨ls, φ, ha, rfl⟩
  · simp [liveAlwaysAxiom, Formula.iff, Formula.and, Formula.not,
      Formula.predicate0, Sat, model, Set.mem_univ]
  · change True → isSequential w.place w.time
    intro _
    have hp : w.place = () := Subsingleton.elim _ _
    rw [hp]
    rcases hw with hw | hw
    · exact History.sequentiality_of_predecessor (H := model.history) hw (sequential 8)
    · rw [hw]; exact sequential 8
  · change (⟪finalWorld model w.place⟫ ⊨[model] ♢ᶠ↓[ls] (Formula.predicate0 () ∧ᶠ φ)) → _
    intro h _
    obtain ⟨t, ht, hs⟩ := (diamondPast (finalWorld model w.place) ls _).mp h
    obtain ⟨u, hu, hus⟩ := allowed_early ha ⟨t, ht, (Sat.and ..).mp hs |>.2⟩
    apply (Sat.sometime model w _).mpr
    refine ⟨event 7, (mem_time _ 8).mpr ⟨7, by omega, rfl⟩, Subsingleton.elim _ _, ?_⟩
    exact (diamondPast (event 7) ls φ).mpr ⟨u, hu, hus⟩
  · change (⟪finalWorld model w.place⟫ ⊨[model] □ᶠ↓[ls] (Formula.predicate0 () ∧ᶠ φ)) → _
    intro h _
    obtain ⟨t, ht, hs⟩ := (boxPast (finalWorld model w.place) ls _).mp h
    obtain ⟨u, hu, hus⟩ := allowed_early ha ⟨t, ht, (Sat.and ..).mp hs |>.2⟩
    apply (Sat.sometime model w _).mpr
    refine ⟨event 7, (mem_time _ 8).mpr ⟨7, by omega, rfl⟩, Subsingleton.elim _ _, ?_⟩
    exact (boxPast (event 7) ls φ).mpr ⟨u, hu, hus⟩

private def symbols : ProtocolSignature signature where
  liveSymb := ()
  correlationSymb := ()
  proposeSymb := .propose
  echoSymb := .echo
  voteSymb := Symbol.vote
  deliverSlowSymb := .deliverSlow
  deliverFastSymb := .deliverFast
  depthBound := fun _ => 0

private theorem corr (w : World Unit signature.EventType) (a b : signature.Value) :
    Correlated model symbols.correlationSymb w a b := Set.mem_univ _

private theorem depth (a : signature.Value) : maxDepth model (Correlated model symbols.correlationSymb) a = 0 := by
  apply maxDepth_eq_zero_of_constant
  intro w u
  funext b
  exact propext ⟨fun _ => corr u a b, fun _ => corr w a b⟩

private theorem event_index {w : World Unit signature.EventType} {E : signature.EventType}
    (h : ⟪w⟫ ⊨[model] Formula.ofEvent E) :
    ∃ i, i < 8 ∧ w = event i ∧ label i = .some E := by
  obtain ⟨he, hm⟩ := (Sat.ofEvent model w E).mp h
  have hw : w ∈ time 8 := by
    rcases w with ⟨p, e, H⟩
    change e = .some E at he
    subst e
    exact hm
  obtain ⟨i, hi, rfl⟩ := (mem_time _ 8).mp hw
  exact ⟨i, hi, rfl, he⟩

private theorem echo_world {w : World Unit signature.EventType} {v : signature.Value}
    (h : ⟪w⟫ ⊨[model] symbols.echo v) : w = event 1 := by
  cases v
  obtain ⟨i, hi, rfl, he⟩ := event_index h
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [symbols, label, atom] at he ⊢

private theorem deliver_world {w : World Unit signature.EventType} {l v : signature.Value}
    (h : ⟪w⟫ ⊨[model] symbols.deliverSlow l v) : w = event 3 := by
  cases l; cases v
  obtain ⟨i, hi, rfl, he⟩ := event_index h
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [symbols, label, atom] at he ⊢

private theorem vote_world {w : World Unit signature.EventType} {l v : signature.Value} {n : Nat}
    (h : ⟪w⟫ ⊨[model] symbols.vote l v n) : w = event 2 ∧ n = 0 := by
  cases l; cases v
  obtain ⟨i, hi, rfl, he⟩ := event_index h
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [symbols, label, atom] at he ⊢
  all_goals injection he with hn; subst n; simp

private theorem propose_actual : ⟪event 0⟫ ⊨[model] symbols.propose () :=
  (event_actual 0 (by omega) _).mpr rfl
private theorem echo_actual : ⟪event 1⟫ ⊨[model] symbols.echo () :=
  (event_actual 1 (by omega) _).mpr rfl
private theorem deliver_actual : ⟪event 3⟫ ⊨[model] symbols.deliverSlow () () :=
  (event_actual 3 (by omega) _).mpr rfl
private theorem deliverFast_actual : ⟪event 4⟫ ⊨[model] symbols.deliverFast () () :=
  (event_actual 4 (by omega) _).mpr rfl
private theorem deliverFast_world {w : World Unit signature.EventType} {l v : signature.Value}
    (h : ⟪w⟫ ⊨[model] symbols.deliverFast l v) : w = event 4 := by
  cases l; cases v
  obtain ⟨i, hi, rfl, he⟩ := event_index h
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [symbols, label, atom] at he ⊢
private theorem vote_actual : ⟪event 2⟫ ⊨[model] symbols.vote () () 0 :=
  (event_actual 2 (by omega) _).mpr rfl

private theorem sometime_actual (w : World Unit signature.EventType)
    (i : Nat) (hi : i < 8) {φ : Formula signature} (h : ⟪event i⟫ ⊨[model] φ) :
    ⟪w⟫ ⊨[model] ↕ᶠ φ :=
  (Sat.sometime model w φ).mpr
    ⟨event i, (mem_time _ 8).mpr ⟨i, hi, rfl⟩, Subsingleton.elim _ _, h⟩

private theorem cert_at (k : Nat) (hk : 2 < k) :
    ⟪event k⟫ ⊨[model] symbols.voteCertificate () () 0 := by
  apply (boxPast (event k) [()] _).mpr
  exact ⟨event 2, (mem_time _ k).mpr ⟨2, hk, rfl⟩, vote_actual⟩

private theorem protocol : ProtocolCM model symbols := by
  refine {
    thyLive := live_theory
    depthBound_dominates := fun a => by rw [depth]; exact Nat.zero_le _
    echo? := ?_
    vote0? := ?_
    voteN? := ?_
    deliverSlow? := ?_
    deliverFast? := by
      intro w _ l v hv
      cases v
      rw [deliverFast_world hv]
      apply sequentialEchoes_iff.mpr
      intro q _
      exact ⟨event 1, (mem_time _ 4).mpr ⟨1, by omega, rfl⟩, Subsingleton.elim _ _, echo_actual⟩
    echoNE := ?_
    voteNE := ?_
    correlationSeq := ?_
    correlationSymm := ?_
    correlationTrans := ?_
    correlationPast := by
      intro w _ a b _ u _ _
      exact corr u a b
    causalMonotone := by
      intro w _ a b _ u _
      exact corr u a b
    echo! := ?_
    vote0E! := ?_
    vote0V! := ?_
    voteN! := ?_
    deliverSlow! := ?_
    deliverFast! := by
      intro w _ l v _
      cases l; cases v
      exact sometime_actual w 4 (by omega) deliverFast_actual }
  · intro w _ v hv
    cases v
    rw [echo_world hv]
    exact (diamondPast (event 1) [] _).mpr
      ⟨event 0, (mem_time _ 1).mpr ⟨0, by omega, rfl⟩, propose_actual⟩
  · intro w _ l v hv
    cases l; cases v
    left
    rw [(vote_world hv).1]
    exact (boxPast (event 2) [()] _).mpr
      ⟨event 1, (mem_time _ 2).mpr ⟨1, by omega, rfl⟩, echo_actual⟩
  · intro w _ l v n hv
    exact absurd (vote_world hv).2 (by omega)
  · intro w _ l v hv
    cases l; cases v
    rw [deliver_world hv]
    exact cert_at 3 (by omega)
  · intro w _ v u _ _
    cases v; cases u; rfl
  · intro w _ l b v u n _ _ _ hne
    exact False.elim (hne (by cases u; cases v; rfl))
  · intro w hw a b _
    change Sat.check model (fun p => isSequential p w.time) [a, b] Set.univ
    apply (check _ _ _).mpr
    refine ⟨trivial, ?_⟩
    rcases hw with hw | hw
    · exact History.sequentiality_of_predecessor (H := model.history) hw (sequential 8)
    · rw [hw]; exact sequential 8
  · intro w _ a b _
    exact corr w b a
  · intro w _ a b c _ _
    exact corr w a c
  · intro w _ v _
    exact ⟨(), sometime_actual w 1 (by omega) echo_actual⟩
  · intro w _ l v _ _ _
    cases l; cases v
    exact sometime_actual w 2 (by omega) vote_actual
  · intro w _ l s v _ _ _ _
    cases l; cases v
    exact sometime_actual w 2 (by omega) vote_actual
  · intro w _ l v n hn _ _ _
    exact absurd hn (by simp [symbols])
  · intro w _ l v _
    cases l; cases v
    exact sometime_actual w 3 (by omega) deliver_actual

/-- Both capped theories admit a common finite model with both liveness antecedents.
The participant, learner, and value sorts here are singletons. -/
theorem finite_protocol_nonvacuous :
    ∃ (S : Signature) (M : Model S Unit) (σ : ProtocolSignature S) (l v : S.Value),
      ProtocolCM M σ ∧ ProtocolVM M σ ∧
      (⊨[M] □ᶠ[[l]] σ.live) ∧
      (⊨[M] ∃!ᶠ u ↦ ♢ᶠ↓[[]] (σ.propose u)) ∧
      (⊨[M] ♢ᶠ↓[[]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) ∧
      (⊨[M] □ᶠ[] (σ.correlation l l)) ∧
      (⊨[M] ♢ᶠ↓[[]] (σ.deliverSlow l v)) ∧
      (∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] σ.live) ∧
        (⟪e⟫ ⊨[M] ♢ᶠ↓[[]] (σ.propose v))) ∧
      (∃ e ∈ M.history.val, ⟪e⟫ ⊨[M] σ.deliverSlow l v) ∧
      (⊨[M] σ.seqQuorum l) ∧
      (∃ e ∈ M.history.val, ⟪e⟫ ⊨[M] σ.deliverFast l v) := by
  have hknown : ⟪event 1⟫ ⊨[model] ♢ᶠ↓[[]] (symbols.propose ()) :=
    (diamondPast (event 1) [] _).mpr
      ⟨event 0, (mem_time _ 1).mpr ⟨0, by omega, rfl⟩, propose_actual⟩
  have hlive : ∀ w : World Unit signature.EventType, ⟪w⟫ ⊨[model] symbols.live :=
    fun _ => Set.mem_univ _
  refine ⟨signature, model, symbols, (), (), protocol, protocol.toVM, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro p
    apply (sat_box_singleton_exists model ⟨p, †, model.history.val⟩ () symbols.live).mpr
    exact ⟨Set.univ, trivial, fun q _ => hlive _⟩
  · intro p
    apply Sat.and_intro
    · change ∀ u v : signature.Value, _
      intro u v _ _
      cases u; cases v
      rfl
    · apply Sat.exists_intro
      refine ⟨(), ?_⟩
      exact (diamondPast ⟨p, †, model.history.val⟩ [] _).mpr
        ⟨event 0, (mem_time _ 8).mpr ⟨0, by omega, rfl⟩, propose_actual⟩
  · intro p
    apply (diamondPast ⟨p, †, model.history.val⟩ [] _).mpr
    exact ⟨event 1, (mem_time _ 8).mpr ⟨1, by omega, rfl⟩,
      Sat.and_intro model (event 1) (hlive _) hknown⟩
  · intro p
    apply (Sat.boxEmpty model ⟨p, †, model.history.val⟩ (symbols.correlation () ())).mpr
    intro q
    exact corr _ () ()
  · intro p
    exact (diamondPast ⟨p, †, model.history.val⟩ [] _).mpr
      ⟨event 3, (mem_time _ 8).mpr ⟨3, by omega, rfl⟩, deliver_actual⟩
  · exact ⟨event 1, (mem_time _ 8).mpr ⟨1, by omega, rfl⟩, hlive _, hknown⟩
  · exact ⟨event 3, (mem_time _ 8).mpr ⟨3, by omega, rfl⟩, deliver_actual⟩
  · intro p
    apply Sat.imp_intro
    intro _
    apply (sat_box_singleton_exists model ⟨p, †, model.history.val⟩ () Formula.seq).mpr
    refine ⟨Set.univ, trivial, fun q _ => ?_⟩
    apply (Sat.seq model _).mpr
    cases q
    exact sequential 8
  · exact ⟨event 4, (mem_time _ 8).mpr ⟨4, by omega, rfl⟩, deliverFast_actual⟩

end ModalDistribution.Examples.ThyHBB4C.FiniteModel
