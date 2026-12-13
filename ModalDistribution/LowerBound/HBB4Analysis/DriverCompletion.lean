import ModalDistribution.LowerBound.HBB4Analysis.CompletionAnalysis
import ModalDistribution.LowerBound.HBB4Analysis.OwnCompatibility

/-!
# The driver's historical obligations obstruct fair completion

At two fuses the proposed driver has only rank zero. A permitted prefix has a
live-eligible fuse observe an echo certificate for one value before voting for
another. The historical echo branch obliges the first value forever, while the
rank cap prevents the higher vote required by `VoteNE`. Consequently no
`Protocol` can realize these local rules, admit the standard environment, and
retain the stated historical voting obligations.
-/

namespace ModalDistribution.LowerBound.HBB4.DriverCandidate

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

open CompletionCounterexample (signature params model)

def symbols : ThyHBB4C.ProtocolSignature signature :=
  CompletionCounterexample.symbolsAtBudget (fun _ => 0)

inductive Form : MaybeEvent signature.EventType → Prop
  | null : Form †
  | propose (v : Fin 4) : Form (.some ⟨symbols.proposeSymb, [v]⟩)
  | echo (v : Fin 4) : Form (.some ⟨symbols.echoSymb, [v]⟩)
  | vote (n : Nat) (l v : Fin 4) : Form (.some ⟨symbols.voteSymb n, [l, v]⟩)
  | deliver (l v : Fin 4) : Form (.some ⟨symbols.deliverSlowSymb, [l, v]⟩)

/-- The exact backward permissions of the two-fuse, one-rank driver. -/
structure Executions (M : Model signature (Fin 3)) : Prop where
  backward : BackwardRules M symbols
  form : ∀ w ∈ M.history.val, Form w.event
  cap : ∀ {w : World (Fin 3) signature.EventType} {l v : Fin 4} {n : Nat},
    (⟪w⟫ ⊨[M] symbols.vote l v n) → n = 0
  voter : ∀ {w : World (Fin 3) signature.EventType} {l v : Fin 4} {n : Nat},
    (⟪w⟫ ⊨[M] symbols.vote l v n) → w.place ∈ params.base l
  follows : ∀ {w : World (Fin 3) signature.EventType}, w ∈ M.history.val →
    ∀ i, params.isFuse i → ∀ n v, w.place = params.f 0 →
      (⟪w⟫ ⊨[M] symbols.vote (params.g i) v n) →
      ∃ e ∈ w.time, e.place = params.f i ∧ e.event = .some ⟨symbols.voteSymb n, [params.g i, v]⟩

def Environment (M : Model signature (Fin 3)) : Prop :=
  Env CompletionCounterexample.symbols M ∧ M.learner = params.T ∧
    corrOf symbols.toBase M = params.κ

def Follower (t : World (Fin 3) signature.EventType)
    (l v : Fin 4) : Prop :=
  ∀ i, params.isFuse i → l = params.g i → t.place = params.f 0 →
    ∃ e ∈ t.time, e.place = params.f i ∧ e.event = .some ⟨symbols.voteSymb 0, [params.g i, v]⟩

/-- A necessary clause of the driver's stated fairness: at every historical
live tuple, echo evidence together with `UoO`, the exact own-vote licence, and
the follower permission obliges a rank-zero vote. The driver's additional
disjunct cannot weaken this clause. -/
def HistoricalZero (M : Model signature (Fin 3)) : Prop :=
  ∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] symbols.live) → ∀ l v,
    t.place ∈ params.base l → OwnCompatibility.AdmissibleAt M symbols t l v 0 →
    Follower t l v → UncontestedOrOutranked M symbols t l v →
    (⟪t⟫ ⊨[M] symbols.echoCertificate l v) → OccursAt M t.place (symbols.vote l v 0)

theorem prefix_executions : Executions model := by
  refine ⟨CompletionCounterexample.driver_prefix_backward, ?_, ?_, ?_, ?_⟩
  · exact CompletionCounterexample.driver_prefix_events Form Form.null Form.propose Form.echo
      (Form.vote 0)
  · intro w l v n hV
    exact (CompletionCounterexample.driver_prefix_voters hV).1
  · intro w l v n hV
    exact (CompletionCounterexample.driver_prefix_voters hV).2.1
  · intro w _ i hi n v hp hV
    have hn := (CompletionCounterexample.driver_prefix_voters hV).2.2
    exact (hn hp).elim

theorem prefix_environment : Environment model := by
  obtain ⟨he, hT, hκ, _⟩ := CompletionCounterexample.driver_prefix_environment
  exact ⟨he, hT, hκ⟩

/-- The driver candidate as stated cannot supply an abstract `Protocol`.
The contradiction already follows from its historical echo branch; no claim
about SAT search completeness or any bound on future execution size is used. -/
theorem no_protocol
    (Proto : Protocol signature (Fin 3) symbols.toBase)
    (hexecutions : ∀ M, M ∈ Proto.executions ↔ Executions M)
    (hcover : ∀ M, Environment M → Proto.env M)
    (hprogress : ∀ M, Proto.fair M → HistoricalZero M) : False := by
  let Live : Set (Fin 3) := fun p => p = 2
  obtain ⟨N, hN, hf, _, hT, hκ, hlive, hsub, _⟩ := Proto.fair_completion
    model ((hexecutions model).mpr prefix_executions) (hcover model prefix_environment) Live (by
      intro p hp
      have hp2 : p = 2 := hp
      rw [hp2]
      exact CompletionCounterexample.driver_prefix_environment.2.2.2)
  have hNrules := (hexecutions N).mp hN
  obtain ⟨t, ht, ht2, htrigger⟩ := CompletionCounterexample.driver_prefix_trigger
  obtain ⟨hc, huoo, hnone⟩ := htrigger N hT hsub
  have htLive : ⟪t⟫ ⊨[N] symbols.live := by
    have hl : IsLive symbols.toBase N (2 : Fin 3) t.time := (hlive 2 t.time).mpr rfl
    rw [ht2]; exact hl
  have hvoter : t.place ∈ params.base (0 : Fin 4) := by
    rw [ht2]
    exact params.mem_Q.mpr ⟨2, by simp [Params.isFuse, CompletionCounterexample.params], rfl⟩
  have hlic : OwnCompatibility.AdmissibleAt N symbols t 0 1 0 := by
    intro b u hpast _ _
    exact (hnone b u 0 hpast).elim
  have hfol : Follower t 0 1 := by
    intro i hi hl hhub
    have hbad : (2 : Fin 3) = 0 := ht2.symm.trans hhub
    exact (by decide : (2 : Fin 3) ≠ 0) hbad |>.elim
  have hforced := hprogress N hf t (hsub t ht) htLive 0 1 hvoter hlic hfol huoo hc
  have hseq := Proto.fair_sequential N hf (2 : Fin 3)
    ((hlive 2 N.history.val).mpr rfl)
  apply CompletionCounterexample.driver_no_rank_zero_extension hNrules.backward
    (hκ.trans prefix_environment.2.2) hsub hseq hNrules.cap
  rw [ht2] at hforced; exact hforced

end ModalDistribution.LowerBound.HBB4.DriverCandidate
