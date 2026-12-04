import ModalDistribution.LowerBound.Uncomputability.PayloadHistoryClock

/-! # Three proposal payloads as finite-history evidence

Learner names and their topology remain the fixed six-element type. Restricting
the proposal payload domain will be expressed separately, so no learner is
removed when a two-payload instance is compared with the full instance.
-/

namespace ModalDistribution.LowerBound.PayloadHistoryClock.Values

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

def Proposed (h : Past) (v : V) : Prop :=
  ∃ w ∈ h, w.event = .some ⟨.propose,[v]⟩

def Three (h : Past) : Prop :=
  ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Proposed h a ∧ Proposed h b ∧ Proposed h c

theorem three_mono {h k : Past} (sub : h ⊆ k) : Three h → Three k := by
  rintro ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩
  obtain ⟨wa,ha,ea⟩ := ha
  obtain ⟨wb,hb,eb⟩ := hb
  obtain ⟨wc,hc,ec⟩ := hc
  exact ⟨a,b,c,ab,ac,bc,⟨wa,sub wa ha,ea⟩,⟨wb,sub wb hb,eb⟩,⟨wc,sub wc hc,ec⟩⟩

abbrev recode := HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode (V := V)

theorem recode_proposal (e : MaybeEvent Sig.EventType) (v : V) :
    recode e = .some ⟨.propose,[v]⟩ ↔ e = .some ⟨.propose,[v]⟩ := by
  constructor
  · intro h
    apply HBB4.FrozenRecovery.Concrete.DeliveryInvariant.recode_injective
    exact h
  · intro h
    rw [h]
    rfl

theorem proposed_recode (h : Past) (v : V) :
    Proposed (HistoryRelabel.history recode h) v ↔ Proposed h v := by
  constructor
  · rintro ⟨w,hw,hE⟩
    obtain ⟨w₀,hw₀,rfl⟩ := (HistoryRelabel.mem_iff recode h w).mp hw
    exact ⟨w₀,hw₀,(recode_proposal w₀.event v).mp hE⟩
  · rintro ⟨w,hw,hE⟩
    exact ⟨HistoryRelabel.world recode w,HistoryRelabel.mem_map recode hw,
      (recode_proposal w.event v).mpr hE⟩

theorem three_recode (h : Past) : Three (HistoryRelabel.history recode h) ↔ Three h := by
  simp only [Three,proposed_recode]

theorem deliveryInvariant : HBB4.FrozenRecovery.Concrete.DeliveryInvariant.Invariant (κ Three) :=
  invariant Three three_recode

theorem tickInvariant : HBB4.Local.Hiding.TickInvariant (κ Three) :=
  PayloadHistoryClock.tickInvariant Three (fun sub => three_mono sub)

def Inputs (A : Set V) (h : Past) : Prop :=
  ∀ w ∈ h, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ A

def Pair (a b : V) : Set V := fun v => v = a ∨ v = b

theorem no_three_on_pair {h : Past} {a b : V} (inputs : Inputs (Pair a b) h) : ¬ Three h := by
  rintro ⟨x,y,z,xy,xz,yz,hx,hy,hz⟩
  obtain ⟨wx,hx,ex⟩ := hx
  obtain ⟨wy,hy,ey⟩ := hy
  obtain ⟨wz,hz,ez⟩ := hz
  have x := inputs wx hx x ex
  have y := inputs wy hy y ey
  have z := inputs wz hz z ez
  change (_ = a ∨ _ = b) at x y z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> simp_all

theorem inputs_of_no_new {A : Set V} {h k : Past} (inputs : Inputs A h)
    (new : ∀ w ∈ k, w ∉ h → ∀ v, w.event ≠ .some ⟨.propose,[v]⟩) : Inputs A k := by
  intro w hw v hE
  by_cases old : w ∈ h
  · exact inputs w old v hE
  · exact (new w hw old v hE).elim

def triplePad : H :=
  unionHist (singleHist (E := Sig.EventType) (3 : P) (.some ⟨.propose,[(0 : V)]⟩))
    (unionHist (singleHist (E := Sig.EventType) (3 : P) (.some ⟨.propose,[(1 : V)]⟩))
      (singleHist (E := Sig.EventType) (3 : P) (.some ⟨.propose,[(2 : V)]⟩)))

theorem triplePad_place (w : W) (hw : w ∈ triplePad.val) : w.place = 3 := by
  rcases mem_unionHist.mp hw with hw | hw
  · exact mem_singleHist.mp hw ▸ rfl
  · rcases mem_unionHist.mp hw with hw | hw <;> exact mem_singleHist.mp hw ▸ rfl

theorem triplePad_evidence : Three triplePad.val := by
  refine ⟨0,1,2,by decide,by decide,by decide,?_,?_,?_⟩
  · exact ⟨(3,.some ⟨.propose,[(0 : V)]⟩,.mk []),
      mem_unionHist.mpr (Or.inl (mem_singleHist.mpr rfl)),rfl⟩
  · exact ⟨(3,.some ⟨.propose,[(1 : V)]⟩,.mk []),
      mem_unionHist.mpr (Or.inr (mem_unionHist.mpr (Or.inl (mem_singleHist.mpr rfl)))),rfl⟩
  · exact ⟨(3,.some ⟨.propose,[(2 : V)]⟩,.mk []),
      mem_unionHist.mpr (Or.inr (mem_unionHist.mpr (Or.inr (mem_singleHist.mpr rfl)))),rfl⟩

theorem add_proposal (Proto : Protocol Sig P σ) (E : Past → Prop) (L : Set P)
    (H : H) (exec : PaddedEcho.run T (κ E) L H ∈ Proto.executions) (p : P) (v : V) :
    PaddedEcho.run T (κ E) L
      (unionHist H (singleHist p (.some ⟨.propose,[v]⟩))) ∈ Proto.executions := by
  apply Proto.propose_free (PaddedEcho.run T (κ E) L H)
    (PaddedEcho.run T (κ E) L (unionHist H (singleHist p (.some ⟨.propose,[v]⟩))))
    exec rfl rfl (p,.some ⟨.propose,[v]⟩,.mk []) v rfl
  intro w
  exact mem_unionHist.trans (or_congr Iff.rfl mem_singleHist)

theorem triplePad_extend (Proto : Protocol Sig P σ) (E : Past → Prop)
    (H : H) (L : Set P) (exec : PaddedEcho.run T (κ E) L H ∈ Proto.executions) :
    PaddedEcho.run T (κ E) L (unionHist H triplePad) ∈ Proto.executions := by
  let H0 := unionHist H (singleHist (E := Sig.EventType) 3 (.some ⟨.propose,[(0 : V)]⟩))
  let H1 := unionHist H0 (singleHist (E := Sig.EventType) 3 (.some ⟨.propose,[(1 : V)]⟩))
  let H2 := unionHist H1 (singleHist (E := Sig.EventType) 3 (.some ⟨.propose,[(2 : V)]⟩))
  have exec0 : PaddedEcho.run T (κ E) L H0 ∈ Proto.executions := add_proposal Proto E L H exec 3 0
  have exec1 : PaddedEcho.run T (κ E) L H1 ∈ Proto.executions := add_proposal Proto E L H0 exec0 3 1
  have exec2 : PaddedEcho.run T (κ E) L H2 ∈ Proto.executions := add_proposal Proto E L H1 exec1 3 2
  have sub : (unionHist H triplePad).val ⊆ H2.val := by
    intro w hw
    simpa only [H2,H1,H0,triplePad,mem_unionHist,or_assoc] using hw
  apply Proto.local_closure
  intro w hw _ _
  exact ⟨PaddedEcho.run T (κ E) L H2,exec2,rfl,rfl,sub w hw⟩

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.triplePad_extend' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triplePad_extend

end ModalDistribution.LowerBound.PayloadHistoryClock.Values
