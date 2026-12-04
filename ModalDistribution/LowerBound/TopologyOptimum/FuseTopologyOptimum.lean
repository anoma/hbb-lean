import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis
import ModalDistribution.LowerBound.HBB4Analysis.LocalFuseGap

/-! # The all-target optimum of a finite fuse instance

For `D = r + 2` fuses the original common budget is `r + 1`. The generic
frozen-row recovery construction supplies one protocol for every eligible
learner, value, quorum and designated deliverer at depth `r + 4`. The original
fuse lower bound applies to the main learner and its main quorum, so the
all-target optimum is exactly `r + 4`.

The environment is exactly the original standard environment. Its stability
and null-layer invariance follow from the existing fuse lemmas; no additional
input promise or restriction on executions is introduced.
-/

namespace ModalDistribution.LowerBound.TopologyDepth.Fuse

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open Synthesis
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Environment (π : Params (signature V) P) (r : Nat) :=
  HBB4.FrozenRecovery.Concrete.Environment π.T π.κ r

omit [Nonempty P] in
/-- The fuse relation reads only participant sequentiality. -/
theorem exposure (π : Params (signature V) P) :
    HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased π.κ := by
  intro p h k same
  have fuse (a : V) : π.fuseOk h a ↔ π.fuseOk k a := by
    unfold Params.fuseOk
    exact or_congr Iff.rfl (exists_congr fun i =>
      and_congr_right fun _ => and_congr_right fun _ => same (π.f i))
  funext a b
  exact propext (or_congr Iff.rfl (and_congr (fuse a) (fuse b)))

/-- The strong stability premise follows directly from final sequentiality. -/
theorem stable (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2) :
    HBB4.FrozenRecovery.Concrete.EnvStable π.T π.κ r := by
  intro M he Live H sequential
  exact HBB4.Stable.Construction.environment_of_final π (r + 1) Live
    (by omega) M he.1 he.2.1 he.2.2 H sequential

omit [Nonempty P] in
theorem tickInvariant (π : Params (signature V) P) :
    HBB4.Local.Hiding.TickInvariant π.κ := HBB4.Local.Hiding.fuse_tickInvariant π

/-- A standard-environment seed, without any execution or fairness premise. -/
theorem seed (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2) :
    ∃ M, Environment π r M := by
  exact ⟨BudgetDepth.Rounds.model π (r + 1),
    BudgetDepth.Rounds.environment π (r + 1) (by omega),
    BudgetDepth.Rounds.model_topology π (r + 1),
    BudgetDepth.Rounds.model_correlation π (r + 1)⟩

/-- One protocol attains the upper bound simultaneously for every target. -/
theorem upper (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    Realizable (Environment π r) (Within (T := π.T) (r + 4)) := by
  obtain ⟨proto,correct,hide,env,network,witness⟩ :=
    HBB4.FrozenRecovery.Concrete.exists_protocol π.T π.κ r (stable π r hD)
      (tickInvariant π) participants allP values allV (seed π r hD)
  refine ⟨proto,correct,hide,env,network,?_⟩
  intro target
  obtain ⟨p,hp,different⟩ := target.other
  obtain ⟨M,exec,henv,fair,_,_,live,happy,unique,d,member,deliver,place,
      only,honest,after,depth⟩ :=
    witness target.learner target.value target.quorum target.quorum_ok
      p target.deliverer hp target.member different
  exact ⟨M,exec,henv,fair,live,happy,unique,d,member,deliver,place,
    only,honest,after,Nat.le_of_eq depth⟩

/-- A single main-quorum target forces the lower bound for every competitor. -/
theorem lower (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (n : Nat) (real : Realizable (Environment π r) (Within (T := π.T) n)) :
    r + 4 ≤ n := by
  have htwo : 2 ≤ π.D := by omega
  let target : Target π.T :=
    ⟨π.g 0,π.g 0,π.Q,π.Q_quorum,π.f 1,
      π.mem_Q.mpr ⟨1,⟨Nat.le_refl _,π.D_pos⟩,rfl⟩,
      π.f 2,π.mem_Q.mpr ⟨2,⟨by omega,htwo⟩,rfl⟩,
      π.f_ne htwo π.D_pos (by omega)⟩
  obtain ⟨proto,correct,_,env,_,all⟩ := real
  obtain ⟨M,exec,henv,_,_,_,_,d,member,deliver,_,only,honest,after,depth⟩ := all target
  have standard : Environment π r M := env ▸ henv
  have covers (N : Mdl P V) (top : N.learner = π.T) (corr : corrOf (σ V) N = π.κ)
      (henv : EnvOK (σ V) N) (coherent : Coherent (σ V) N)
      (bound : DepthLE (σ V) N (π.D - 1)) : proto.env N := by
    rw [env]
    refine ⟨?_,top,corr⟩
    exact HBB4.env_of_budget (symbols (r + 1)) (B := π.D - 1)
      (fun _ => by change π.D - 1 ≤ r + 1; omega) N henv coherent bound
  have onEnvironment (N : Mdl P V) (henv : proto.env N) : EnvOK (σ V) N :=
    (show Environment π r N from env ▸ henv).1.1.correlationSeq
  have bound := fuse_depth_lower_bound_proposal proto correct π htwo covers onEnvironment
    M ⟨exec,henv,standard.2.1,standard.2.2⟩ d member (π.g 0) deliver only honest after
  change π.D + 2 ≤ worldDepth d at bound
  omega

/-- The least all-target cap is exactly `r + 4`, at original budget `r + 1`. -/
theorem optimum (π : Params (signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    first (Environment π r) π.T (r + 4) = some (r + 4) := by
  obtain ⟨n,eq,bound,real,_⟩ := first_spec π.T π.κ (Environment π r)
    (fun _ he => he.2) (r + 4) (upper π r hD participants allP values allV)
  have same : n = r + 4 := Nat.le_antisymm bound (lower π r hD n real)
  rwa [same] at eq

/-- The canonical finite instance with `B + 1` fuses has all-target optimum
`B + 3` for every positive original budget `B`. -/
theorem finite_optimum (B : Nat) (hB : 1 ≤ B) :
    first (Environment (BudgetDepth.Rounds.finiteParams B) (B - 1))
      (BudgetDepth.Rounds.finiteParams B).T (B + 3) = some (B + 3) := by
  have arithmetic : B - 1 + 4 = B + 3 := by omega
  simpa only [arithmetic] using
    optimum (BudgetDepth.Rounds.finiteParams B) (B - 1)
      (by change B + 1 = B - 1 + 2; omega)
      (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p,rfl⟩)
      (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v,rfl⟩)

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Fuse.finite_optimum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_optimum

end ModalDistribution.LowerBound.TopologyDepth.Fuse
