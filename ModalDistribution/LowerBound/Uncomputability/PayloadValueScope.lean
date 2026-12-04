import ModalDistribution.LowerBound.Uncomputability.PayloadValueEvidence

/-! # The three-payload clock is outside the exposure-table class

The two histories expose exactly participant three. Adding its third distinct
initial proposal changes the optional correlation clique, without changing the
sequentiality of any participant. Both histories are standard-environment
histories, because participants zero, one and two remain sequential.
-/

namespace ModalDistribution.LowerBound.PayloadHistoryClock.Values.Scope

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

def proposal : W := (2,.some ⟨.propose,[(0 : V)]⟩,.mk [])
def seed : H := singleHist 2 (.some ⟨.propose,[(0 : V)]⟩)
def receipt : W := (2,.some ⟨.echo,[(0 : V)]⟩,seed.val)
def chain : H := append seed 2 (.some ⟨.echo,[(0 : V)]⟩)
def padTwo : H := unionHist
  (singleHist (E := Sig.EventType) (3 : P) (.some ⟨.propose,[(0 : V)]⟩))
  (singleHist (E := Sig.EventType) (3 : P) (.some ⟨.propose,[(1 : V)]⟩))
def small : H := unionHist chain padTwo
def large : H := unionHist chain triplePad

theorem padTwo_place (w : W) (hw : w ∈ padTwo.val) : w.place = 3 := by
  rcases mem_unionHist.mp hw with h | h <;> exact mem_singleHist.mp h ▸ rfl

theorem small_inputs : Inputs (Pair 0 1) small.val := by
  intro w hw v hE
  rcases mem_unionHist.mp hw with h | h
  · rcases mem_append.mp h with rfl | h
    · cases hE
    · obtain rfl := mem_singleHist.mp h
      have eq : (0 : V) = v := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj hE)
        simp at hs
        exact hs
      exact Or.inl eq.symm
  · rcases mem_unionHist.mp h with h | h
    · obtain rfl := mem_singleHist.mp h
      have eq : (0 : V) = v := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj hE)
        simp at hs
        exact hs
      exact Or.inl eq.symm
    · obtain rfl := mem_singleHist.mp h
      have eq : (1 : V) = v := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj hE)
        simp at hs
        exact hs
      exact Or.inr eq.symm

theorem small_trigger : Trigger small.val := by
  refine ⟨receipt,mem_unionHist.mpr (Or.inl (append_mem _ _ _)),?_,
    proposal,mem_singleHist.mpr rfl,rfl,?_⟩ <;> intro impossible <;> cases impossible

theorem small_clock_false : ¬ K Three small.val :=
  fun hk => k_no_trigger (no_three_on_pair small_inputs) hk small_trigger

theorem large_clock : K Three large.val := by
  have empty : K Three (emptyHist : H).val := by
    apply k_of_no_trigger Three emptyHist.hered
    rintro ⟨w,hw,_⟩
    exact mem_emptyHist w hw
  have first : K Three seed.val := by
    apply k_of_no_trigger Three seed.hered
    rintro ⟨w,hw,_,u,hu,_⟩
    obtain rfl := mem_singleHist.mp hw
    exact List.not_mem_nil hu
  apply k_of_evidence Three
  · exact three_mono (fun w hw => mem_unionHist.mpr (Or.inr hw)) triplePad_evidence
  · intro w hw
    rcases mem_unionHist.mp hw with h | h
    · rcases mem_append.mp h with rfl | h
      · exact first
      · obtain rfl := mem_singleHist.mp h
        exact empty
    · rcases mem_unionHist.mp h with h | h
      · obtain rfl := mem_singleHist.mp h
        exact empty
      · rcases mem_unionHist.mp h with h | h <;> obtain rfl := mem_singleHist.mp h <;> exact empty

theorem chain_sequential (p : P) : isSequential p chain.val := by
  apply append_sequential_iff.mpr
  intro s t hs ht _ _
  obtain rfl := mem_singleHist.mp hs
  obtain rfl := mem_singleHist.mp ht
  exact Or.inr (Or.inr rfl)

theorem small_sequential {p : P} (ne : p ≠ 3) : isSequential p small.val := by
  apply isSequential_of_events_in (H' := chain.val) _ (chain_sequential p)
  intro w hw hp
  rcases mem_unionHist.mp hw with h | h
  · exact h
  · exact (ne (hp.symm.trans (padTwo_place w h))).elim

theorem large_sequential {p : P} (ne : p ≠ 3) : isSequential p large.val := by
  apply isSequential_of_events_in (H' := chain.val) _ (chain_sequential p)
  intro w hw hp
  rcases mem_unionHist.mp hw with h | h
  · exact h
  · exact (ne (hp.symm.trans (triplePad_place w h))).elim

theorem fork_nonsequential (h : Past)
    (left : (3,.some ⟨.propose,[(0 : V)]⟩,.mk []) ∈ h)
    (right : (3,.some ⟨.propose,[(1 : V)]⟩,.mk []) ∈ h) : ¬ isSequential (3 : P) h := by
  intro seq
  rcases seq _ _ left right rfl rfl with before | after | same
  · exact List.not_mem_nil before
  · exact List.not_mem_nil after
  · have eq := congrArg Signature.Event.args (MaybeEvent.some.inj (congrArg World.event same))
    exact (by decide : (0 : V) ≠ 1) (List.cons.inj eq).1

theorem small_nonsequential : ¬ isSequential (3 : P) small.val := by
  apply fork_nonsequential
  · exact mem_unionHist.mpr (Or.inr (mem_unionHist.mpr (Or.inl (mem_singleHist.mpr rfl))))
  · exact mem_unionHist.mpr (Or.inr (mem_unionHist.mpr (Or.inr (mem_singleHist.mpr rfl))))

theorem large_nonsequential : ¬ isSequential (3 : P) large.val := by
  apply fork_nonsequential
  · exact mem_unionHist.mpr (Or.inr (mem_unionHist.mpr (Or.inl (mem_singleHist.mpr rfl))))
  · exact mem_unionHist.mpr (Or.inr (mem_unionHist.mpr
      (Or.inr (mem_unionHist.mpr (Or.inl (mem_singleHist.mpr rfl))))))

theorem same_sequential (p : P) : isSequential p small.val ↔ isSequential p large.val := by
  by_cases eq : p = 3
  · subst p
    exact ⟨fun h => (small_nonsequential h).elim,fun h => (large_nonsequential h).elim⟩
  · exact ⟨fun _ => large_sequential eq,fun _ => small_sequential eq⟩

theorem small_standard : standard Three (PaddedEcho.run T (κ Three) ∅ small) :=
  environment_of_allowed Three rfl (PaddedEcho.run_corr ..)
    ⟨small_sequential (by decide),small_sequential (by decide),small_sequential (by decide)⟩

theorem large_standard : standard Three (PaddedEcho.run T (κ Three) ∅ large) :=
  environment_of_allowed Three rfl (PaddedEcho.run_corr ..)
    ⟨large_sequential (by decide),large_sequential (by decide),large_sequential (by decide)⟩

theorem not_exposure : ¬ HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased (κ Three) := by
  intro exposure
  have eq := exposure (0 : P) small.val large.val same_sequential
  have hc : κ Three (0 : P) large.val (0 : V) (1 : V) :=
    Or.inr ⟨by change (0 : Nat) < 3; omega,by change (1 : Nat) < 3; omega,large_clock⟩
  have hs : κ Three (0 : P) small.val (0 : V) (1 : V) := eq ▸ hc
  rcases hs with same | ⟨_,_,hk⟩
  · exact (by decide : (0 : V) ≠ 1) same
  · exact small_clock_false hk

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.Scope.not_exposure' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_exposure

end ModalDistribution.LowerBound.PayloadHistoryClock.Values.Scope
