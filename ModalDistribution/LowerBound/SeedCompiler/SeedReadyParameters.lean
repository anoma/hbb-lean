import ModalDistribution.LowerBound.SeedCompiler.SeedReadyRules

/-! # Executable fresh tags and seed assumptions for the ready layer -/

namespace ModalDistribution.LowerBound.SeedReady

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def voteIndex (w : World P (signature V).EventType) : Nat :=
  match w.event with
  | .some ⟨.vote n,_⟩ => n
  | _ => 0

def maxVote : List (World P (signature V).EventType) → Nat
  | [] => 0
  | w :: ws => max (voteIndex w) (maxVote ws)

def freshTag (F : History P (signature V).EventType) : Nat := maxVote F.val.toList + 1

omit [Nonempty P] in
theorem voteIndex_le {ws : List (World P (signature V).EventType)}
    {w : World P (signature V).EventType} (mem : w ∈ ws) : voteIndex w ≤ maxVote ws := by
  induction ws with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih inside) (Nat.le_max_right ..)

omit [Nonempty P] in
theorem freshTag_spec (F : History P (signature V).EventType) : Fresh F (freshTag F) := by
  intro w hw v
  have bound := voteIndex_le (mem_toList.mpr hw)
  constructor
  · intro label
    have index : voteIndex w = freshTag F := by
      unfold voteIndex
      rw [label]
      rfl
    rw [index] at bound
    simp only [freshTag] at bound
    omega
  · intro label
    have index : voteIndex w = freshTag F + 1 := by
      unfold voteIndex
      rw [label]
      rfl
    rw [index] at bound
    simp only [freshTag] at bound
    omega

def SeedInput (F : History P (signature V).EventType) : Prop :=
  ∀ d ∈ F.val, ∀ a v : V, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    PaddedEcho.Proposed d.time v

/-- In an extension protocol with agreement that permits the seed tuples, two
seed deliveries agree whenever their joint cone is admitted and their learners
are correlated there. -/
theorem seed_cones_agree
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (agreement : Proto.Agreement) (environment : Proto.env = Environment B T κ 0)
    (F : History P (signature V).EventType) (seed : SeedPermissions Proto T κ F)
    {d : World P (signature V).EventType} (hd : d ∈ F.val)
    {e : World P (signature V).EventType} (he : e ∈ F.val) {a b v u : V}
    (dl : d.event = .some ⟨.deliverSlow,[a,v]⟩) (el : e.event = .some ⟨.deliverSlow,[b,u]⟩)
    (valid : Environment B T κ 0
      (PaddedEcho.run T κ ∅ (unionHist (coneHist F d hd) (coneHist F e he))))
    (edge : ∀ p, κ p (unionHist (coneHist F d hd) (coneHist F e he)).val a b) : v = u := by
  let H := unionHist (coneHist F d hd) (coneHist F e he)
  let M := PaddedEcho.run T κ ∅ H
  have within : H.val ⊆ F.val := by
    intro w hw
    rcases mem_unionHist.mp hw with left | right
    · rcases mem_coneHist.mp left with rfl | before
      · exact hd
      · exact F.time_subset hd w before
    · rcases mem_coneHist.mp right with rfl | before
      · exact he
      · exact F.time_subset he w before
  have exec : M ∈ Proto.executions := generated_execution Proto T κ F seed H
    (fun w hw _ _ => Or.inl (within w hw)) ∅
  have dM : d ∈ M.history.val := mem_unionHist.mpr (Or.inl (mem_coneHist.mpr (Or.inl rfl)))
  have eM : e ∈ M.history.val := mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inl rfl)))
  apply agreement M exec (environment ▸ valid) a b v u
  · intro p
    change corrOf (symbols 0).toBase M p M.history.val a b
    rw [show corrOf (symbols 0).toBase M = κ from PaddedEcho.run_corr ..]
    exact edge p
  · exact ⟨d,dM,ofEvent_iff.mpr ⟨dl,dM⟩⟩
  · exact ⟨e,eM,ofEvent_iff.mpr ⟨el,eM⟩⟩

theorem seedAgreement_of_extension
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (agreement : Proto.Agreement) (environment : Proto.env = Environment B T κ 0)
    (total : ∀ p h a b, κ p h a b)
    (F : History P (signature V).EventType) (seed : SeedPermissions Proto T κ F) :
    SeedAgreement F T κ B := by
  intro d hd e he a b v u dl el valid
  exact seed_cones_agree Proto T κ B agreement environment F seed hd he dl el valid
    (fun p => total ..)

end ModalDistribution.LowerBound.SeedReady
