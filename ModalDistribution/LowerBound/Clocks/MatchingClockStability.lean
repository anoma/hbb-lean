import ModalDistribution.LowerBound.Clocks.LocalMatchingClock
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryDeliveryInvariant

/-! # The matching clock satisfies generic last-tuple scheduling stability

A null observation records the entire old history as its time. Heredity of the
clock predicate consequently prevents a null layer from reactivating it. In
the other direction, any existing evidence for the gate survives the layer.
Thus this obstruction applies even on the exact generic scheduling domain
of the original local protocol.
-/

namespace ModalDistribution.LowerBound

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open scoped Formula PreHistory

namespace HidingClock

variable {S : Signature} {P : Type}

theorem k_layer_iff (σ : ThyHBB4.ProtocolSignature S) (N : Nat) (L : S.Value) (x z : P)
    (H : History P S.EventType) (ps : List P) :
    K σ N L x z (ObservationClosure.layer H ps).val ↔ K σ N L x z H.val := by
  constructor
  · intro hk
    cases ps with
    | nil =>
      have same : (ObservationClosure.layer H []).val = H.val := by
        cases H with | mk h hh => cases h; rfl
      rwa [same] at hk
    | cons p ps =>
      exact k_desc hk (ObservationClosure.tick_mem (show p ∈ p :: ps from List.mem_cons_self))
  · intro hk
    apply (K_iff ..).mpr
    refine ⟨?_,?_⟩
    · rcases ((K_iff ..).mp hk).1 with hs | ⟨⟨d,hd,hn,v,he⟩,⟨t,ht,hz⟩⟩
      · exact Or.inl (ObservationClosure.sequential_layer_iff.mpr hs)
      · exact Or.inr ⟨⟨d,ObservationClosure.subset_layer H ps d hd,hn,v,he⟩,
          ⟨t,ObservationClosure.subset_layer H ps t ht,hz⟩⟩
    · intro t ht
      rcases ObservationClosure.mem_layer.mp ht with ⟨p,_,rfl⟩ | hold
      · exact hk
      · exact k_desc hk hold

end HidingClock

namespace HBB4.Local.MatchingClock

open BudgetDepth.Rounds (symbols)
open HidingClockExclusion.Finite (Sig T Q κ)

theorem tickInvariant (N : Nat) : Local.Hiding.TickInvariant (κ N) := by
  intro p H ps
  funext a b
  apply propext
  unfold κ HidingClock.correlation
  rw [propext (HidingClock.k_layer_iff _ N _ _ _ H ps)]

theorem genericEnvStable (B : Nat) (hB : 1 ≤ B) : Local.Hiding.EnvStable T (κ (B+4)) B :=
  fun _ he ht hk Live H hb keep => Clock.Construction.preserve_environment B hB he ht hk Live H hb keep

/-- The depth exclusion holds even for a candidate that promises only the
specified single-value, single-quorum witness at the accelerated depth. -/
theorem no_goodCase (B : Nat) (hB : 1 ≤ B) (Proto : Protocol Sig (Fin 4) (symbols B).toBase)
    (hide : Proto.HidingCompletion)
    (env : ∀ M, Proto.env M ↔
      Env (symbols B) M ∧
      M.learner = T ∧ corrOf (symbols B).toBase M = κ (B+4))
    (q : Fin 4) (v : Fin 2) :
    ¬ FrozenRecovery.Concrete.GoodCase (r := B-1) Proto T (κ (B+4)) Q q (0 : Fin 2) v := by
  rintro ⟨M,hM,_,_,hT,hκ,_,_,_,d,hd,hv,_,hq,hh,ha,dep⟩
  have lb := lower_bound B hB Proto hide (by
    intro M hT hκ hok hco hdep
    have e := env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) M hok hco hdep
    exact (env M).mpr ⟨e,hT,hκ⟩)
    (fun M e => ((env M).mp e).1.1.correlationSeq) hM hT hκ hd hv hq hh ha
  omega

/-- Matching attainment in the very same good-case predicate: precisely the
two-person quorum is live, the proposal tuple is unique and the designated
second actor delivers at depth `B+4`, for either proposed value. -/
theorem protocol_goodCase (B : Nat) (hB : 1 ≤ B) (v : Fin 2) :
    FrozenRecovery.Concrete.GoodCase (r := B) (protocol B hB) T (κ (B+4)) Q 1 0 v := by
  have hb := Clock.Witness.backward B v
  have henv := Clock.environment hB hb rfl (Clock.Construction.model_correlation B _ _)
    ⟨(0 : Fin 4),Or.inl rfl,Clock.Witness.sequential B v 0⟩
  exact FrozenRecovery.Concrete.Witness.fair_exact_of_prefix Clock.Witness.voters
    (0 : Fin 4) (1 : Fin 4) (0 : Fin 2) v B (protocol B hB) hb
    ⟨henv,rfl,Clock.Construction.model_correlation B _ _⟩ Clock.Witness.voters_Q Clock.Witness.quorum
    (Or.inl rfl) (Or.inr rfl) (by decide)

/-- The matching clock lies outside the specific slow-delivery recoding class
at every positive budget. Otherwise generic recovery would give precisely the
quorum-only witness excluded by hiding. -/
theorem not_deliveryInvariant (B : Nat) (hB : 1 ≤ B) :
    ¬ FrozenRecovery.Concrete.DeliveryInvariant.Invariant (κ (B+4)) := by
  cases B with
  | zero => omega
  | succ r =>
    intro hinv
    have hseed : ∃ M, FrozenRecovery.Concrete.Environment T (κ ((r+1)+4)) r M := by
      obtain ⟨M,_,he,_⟩ := fair_exact (r+1) hB 0
      exact ⟨M,he⟩
    have allFin (k : Nat) (i : Fin k) : i ∈ List.finRange k :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨proto,_,hide,env,_,good⟩ := FrozenRecovery.Concrete.DeliveryInvariant.goodCaseProtocol
      T (κ ((r+1)+4)) r hinv (genericEnvStable (r+1) hB) (tickInvariant _)
      (List.finRange 4) (allFin 4) (List.finRange 2) (allFin 2) hseed
    have hQ : Q ∈ (T (0 : Fin 2)).quorums :=
      (PaddedEcho.Clock.principal 0 Q).mpr (fun _ h => h)
    exact no_goodCase (r+1) hB proto hide env 1 0
      (good (0 : Fin 2) (0 : Fin 2) Q hQ (0 : Fin 4) (1 : Fin 4) (Or.inl rfl) (Or.inr rfl) (by decide))

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.not_deliveryInvariant'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_deliveryInvariant

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.tickInvariant'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tickInvariant

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.genericEnvStable'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms genericEnvStable

end HBB4.Local.MatchingClock
end ModalDistribution.LowerBound
