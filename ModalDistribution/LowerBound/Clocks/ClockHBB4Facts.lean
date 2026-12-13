import ModalDistribution.LowerBound.Clocks.ClockProtocol
import ModalDistribution.LowerBound.HBB4Analysis.ZeroBudgetCompletion

/-! # Original HBB4 evidence on the diagonal hiding clock -/
namespace ModalDistribution.LowerBound.HBB4.Clock
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory
open HidingClockExclusion.Finite (Sig T Q κ)
open ZeroBudget.CompletionConstruction (Seen Certificate)

variable {B : Nat}

 theorem diagonal {M : Model Sig (Fin 4)} (hκ : corrOf (symbols B).toBase M = κ (B+4))
    (w : World (Fin 4) Sig.EventType) {a b : Fin 2}
    (hc : Correlated M (symbols B).correlationSymb w a b) : a = b := by
  change corrOf (symbols B).toBase M w.place w.time a b at hc
  rw [hκ] at hc
  rcases hc with ⟨ha,hb⟩ | ⟨ha,hb,_⟩
  · exact ha.trans hb.symm
  · exact ha.trans hb.symm

 theorem main_witness {M : Model Sig (Fin 4)} (he : Env (symbols B) M)
    (hT : M.learner = T) (hκ : corrOf (symbols B).toBase M = κ (B+4)) :
    ∃ q ∈ Q, isSequential (Event := Sig.EventType) q M.history.val := by
  have hc : Correlated M (symbols B).correlationSymb (finalWorld M (0 : Fin 4))
      (0 : Fin 2) (0 : Fin 2) := by
    change corrOf (symbols B).toBase M _ _ _ _
    rw [hκ]
    exact Or.inl ⟨rfl,rfl⟩
  have hQ : Q ∈ (M.learner (0 : Fin 2)).quorums := by
    rw [hT]
    exact (PaddedEcho.Clock.principal 0 Q).mpr (fun _ hp => hp)
  obtain ⟨q,hq,hs⟩ := (sat_diamond_pair_iff M (finalWorld M (0 : Fin 4))
    (0 : Fin 2) (0 : Fin 2) Formula.seq).mp
      (he.1.correlationSeq (PreHistory.happensBeforeEq_refl _) hc) Q hQ Q hQ
  exact ⟨q,hq.1,hs⟩

 theorem environment (hB : 1 ≤ B) {M : Model Sig (Fin 4)}
    (hb : BackwardRules M (symbols B)) (hT : M.learner = T)
    (hκ : corrOf (symbols B).toBase M = κ (B+4))
    (hmain : ∃ q ∈ Q, isSequential (Event := Sig.EventType) q M.history.val) :
    Env (symbols B) M := by
  have hco := HidingClockExclusion.Finite.coherent hκ
  refine ⟨⟨?_,?_,hco.symm,hco.trans,hco.past⟩,hco.mono⟩
  · intro l
    exact Nat.le_trans (HidingClockExclusion.Finite.depth_one hκ l) hB
  · intro w hw a b hab
    have hab' : κ (B+4) w.place w.time a b := by
      change corrOf (symbols B).toBase M w.place w.time a b at hab
      rwa [hκ] at hab
    have hsub : w.time ⊆ M.history.val := PreHistory.subset_of_happensBeforeEq
      (fun _ hh => History.subset_of_happensBefore hh) hw
    change Sat.check M (fun p => isSequential (Event := Sig.EventType) p w.time) [a,b] Set.univ
    intro U hU W hW
    rw [hT] at hU hW
    rcases hab' with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hK⟩
    · obtain ⟨q,hq,hs⟩ := hmain
      exact ⟨q,⟨⟨trivial,(PaddedEcho.Clock.principal 0 U).mp hU hq⟩,
        (PaddedEcho.Clock.principal 0 W).mp hW hq⟩,Params.isSequential_mono hsub hs⟩
    · have hn : ¬ HidingClock.Shallow (symbols B).toBase (B+4) (0 : Fin 2) w.time := by
        rintro ⟨d,hd,hdepth,v,hE⟩
        have hdM := hsub d hd
        have hge := BudgetDepth.slow_delivery_depth hb (M.time_le_of_mem hdM)
          (ofEvent_iff.mpr ⟨hE,hdM⟩)
        change B+4 ≤ worldDepth d at hge
        omega
      have hh : isHereditarilyTransitive w.time := by
        rcases (PreHistory.happensBeforeEq_iff _ _).mp hw with h | h
        · exact M.history.hered.desc h
        · rw [h]; exact M.history.hered
      have hs := (HidingClock.k_iff_sequential_of_not_shallow (symbols B).toBase (B+4)
        (0 : Fin 2) (2 : Fin 4) (3 : Fin 4) hh hn).mp hK
      exact ⟨(2 : Fin 4),⟨⟨trivial,(PaddedEcho.Clock.principal 1 U).mp hU rfl⟩,
        (PaddedEcho.Clock.principal 1 W).mp hW rfl⟩,hs⟩

/-- With diagonal correlation, vote ancestry preserves the learner as well as the value. -/
theorem vote_echo_certificate {M : Model Sig (Fin 4)}
    (hb : BackwardRules M (symbols B))
    (hκ : corrOf (symbols B).toBase M = κ (B+4))
    {w : World (Fin 4) Sig.EventType} (hw : w ∈ M.history.val)
    {l v : Fin 2} {n : Nat} (hv : w.event = .some ⟨.vote n,[l,v]⟩) :
    HasCert M.learner l w ⟨.echo,[v]⟩ := by
  have go : ∀ k, ∀ w : World (Fin 4) Sig.EventType, worldDepth w = k →
      w ∈ M.history.val → ∀ l v n, w.event = .some ⟨.vote n,[l,v]⟩ →
      HasCert M.learner l w ⟨.echo,[v]⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hk hw l v n hv
      have hloc := Stable.Construction.local_of_backward hb hw
      have lift : ∀ {t : World (Fin 4) Sig.EventType}, t ≪ w →
          HasCert M.learner l t ⟨.echo,[v]⟩ → HasCert M.learner l w ⟨.echo,[v]⟩ := by
        rintro t ht ⟨Q,hQ,hall⟩
        refine ⟨Q,hQ,fun q hq => ?_⟩
        obtain ⟨u,hu,hup,he⟩ := hall q hq
        exact ⟨u,accessible_trans (M.time_le_of_mem hw) hu ht,hup,he⟩
      cases n with
      | zero =>
        rcases hloc.voteZero l v hv with hc | ⟨s,m,hc,t,ht,he⟩
        · exact hc
        · have hls : l = s := diagonal hκ w hc
          subst s
          exact lift ht (ih _ (hk ▸ worldDepth_lt_of_accessible ht) t rfl
            (M.history.time_subset hw t ht) l v m he)
      | succ n =>
        obtain ⟨Q,hQ,hall⟩ := hloc.voteSucc l v n hv
        obtain ⟨q,hq,_⟩ := (M.learner l).pairwiseInter hQ hQ
        obtain ⟨t,ht,_,he⟩ := hall q hq
        exact lift ht (ih _ (hk ▸ worldDepth_lt_of_accessible ht) t rfl
          (M.history.time_subset hw t ht) l v n he)
  exact go _ w rfl hw l v n hv

 theorem echo_certificates_agree {M : Model Sig (Fin 4)} (hb : BackwardRules M (symbols B))
    (he : Env (symbols B) M) {l v u : Fin 2}
    (hcorr : Correlated M (symbols B).correlationSymb (finalWorld M (0 : Fin 4)) l l)
    (hv : Certificate M.learner M.history l ⟨.echo,[v]⟩)
    (hu : Certificate M.learner M.history l ⟨.echo,[u]⟩) : v = u := by
  obtain ⟨Q,hQ,hv⟩ := hv
  obtain ⟨R,hR,hu⟩ := hu
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff M (finalWorld M (0 : Fin 4)) l l Formula.seq).mp
    (he.1.correlationSeq (PreHistory.happensBeforeEq_refl _) hcorr) Q hQ R hR
  obtain ⟨s,hsM,hsp,hsv⟩ := hv p hp.1
  obtain ⟨t,htM,htp,htu⟩ := hu p hp.2
  have hsv' : ⟪s⟫ ⊨[M] (symbols B).echo v := ofEvent_iff.mpr ⟨hsv,hsM⟩
  have htu' : ⟪t⟫ ⊨[M] (symbols B).echo u := ofEvent_iff.mpr ⟨htu,htM⟩
  rcases hs s t hsM htM hsp htp with hst | hts | rfl
  · exact (hb.echoNE (M.time_le_of_mem htM) htu'
      ((Sat.past ..).mpr ⟨s,hst,hsp.trans htp.symm,hsv'⟩)).symm
  · exact hb.echoNE (M.time_le_of_mem hsM) hsv'
      ((Sat.past ..).mpr ⟨t,hts,htp.trans hsp.symm,htu'⟩)
  · exact echo_value_eq hsv' htu'

end ModalDistribution.LowerBound.HBB4.Clock
