import ModalDistribution.LowerBound.HeterogeneousRecoverySafety

/-! # Ranked vote safety with learner-indexed echo certificates

Only agreement of root certificates for correlated learners is required by
the rank-conflict proof. This module isolates that assumption and proves it
for learner-indexed echoes with correlation-conditional own non-equivocation.
It does not assert completion or an effective extension theorem.
-/

namespace ModalDistribution.LowerBound.LearnerEchoRankSafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

/-- The root premise may be a learner-indexed echo certificate. -/
structure VoteRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Root : World P S.EventType → S.Value → S.Value → Prop) : Prop where
  vote0? : ∀ {w}, w.time ⪯ M.history.val → ∀ {a v},
    (⟪w⟫ ⊨[M] σ.vote a v 0) → Root w a v ∨
      ∃ b n, Correlated M σ.correlationSymb w a b ∧
        (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote b v n))
  voteN? : ∀ {w}, w.time ⪯ M.history.val → ∀ {a v n},
    (⟪w⟫ ⊨[M] σ.vote a v (n+1)) → (⟪w⟫ ⊨[M] σ.voteCertificate a v n)
  voteNE : ∀ {w}, w.time ⪯ M.history.val → ∀ {a b v u n},
    (⟪w⟫ ⊨[M] σ.vote a v n) → (⟪w⟫ ⊨[M] ↓ᶠ (σ.vote b u n)) →
    Correlated M σ.correlationSymb w a b → u ≠ v →
    ∃ c m, n < m ∧ Correlated M σ.correlationSymb w a c ∧
      (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote c v m))
  root_mono : ∀ {w e}, w.time ⪯ M.history.val → e ≪ w → ∀ {a v},
    Root e a v → Root w a v
  root_agree : ∀ {w}, w.time ⪯ M.history.val → ∀ {a b v u},
    Correlated M σ.correlationSymb w a b → Root w a v → Root w b u → v = u

variable {Root : World P S.EventType → S.Value → S.Value → Prop}

theorem minimal_vote (h : VoteRules M σ Root) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b v : S.Value} {r n : Nat}
    (hb : Correlated M σ.correlationSymb w a b) (hn : r ≤ n)
    (hv : ObservedAt M w (σ.vote b v n)) :
    Nonempty (MinimalVote (M := M) (σ := σ) w a v r) := by
  let A := fun e : World P S.EventType => e ≪ w ∧
    ∃ b n, Correlated M σ.correlationSymb w a b ∧ r ≤ n ∧ (⟪e⟫ ⊨[M] σ.vote b v n)
  obtain ⟨e, he, hv⟩ := hv
  obtain ⟨e, ⟨hew, b, n, hb, hn, hv⟩, hmin⟩ :=
    exists_causally_minimal A ⟨e, he, b, n, hb, hn, hv⟩
  have minimal : ∀ u, u ≪ e → ∀ b n, Correlated M σ.correlationSymb w a b → r ≤ n →
      ¬ (⟪u⟫ ⊨[M] σ.vote b v n) := by
    intro u hue b n hb hn hv
    exact hmin u hue ⟨accessible_trans hw hue hew, b, n, hb, hn, hv⟩
  have hnr : n = r := by
    by_cases hne : n = r
    · exact hne
    apply False.elim
    have hlt : r < n := by omega
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨u, hue, hv'⟩ := quorum_witness
        (h.voteN? (predecessor_possible hw hew) hv)
      exact minimal u hue b k hb (by omega) hv'
  subst n
  exact ⟨⟨e, b, hew, hb, hv, minimal⟩⟩

theorem quorum_pair_before (env : HBB4.Env σ M) {w x y : World P S.EventType}
    (hw : w.time ⪯ M.history.val) (hx : x ≪ w) (hy : y ≪ w)
    {a b : S.Value} {φ ψ : Formula S} (hab : Correlated M σ.correlationSymb w a b)
    (hφ : ⟪x⟫ ⊨[M] □ᶠ↓[[a]] φ) (hψ : ⟪y⟫ ⊨[M] □ᶠ↓[[b]] ψ) :
    ∃ e f, e ≪ x ∧ f ≪ y ∧ e.place = f.place ∧
      (⟪e⟫ ⊨[M] φ) ∧ (⟪f⟫ ⊨[M] ψ) ∧ (e ≪ f ∨ f ≪ e ∨ e = f) := by
  obtain ⟨Q, hQ, hφ⟩ := quorum_exists_iff.mp hφ
  obtain ⟨T, hT, hψ⟩ := quorum_exists_iff.mp hψ
  obtain ⟨p, hp, hseq⟩ :=
    (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
      (φ := Formula.seq)).mp (env.1.correlationSeq hw hab) Q hQ T hT
  obtain ⟨e, he, hep, hφ⟩ := hφ p hp.1
  obtain ⟨f, hf, hfp, hψ⟩ := hψ p hp.2
  exact ⟨e, f, he, hf, hep.trans hfp.symm, hφ, hψ,
    hseq e f (accessible_trans hw he hx) (accessible_trans hw hf hy) hep hfp⟩

theorem conflict_yields_strict_depth_chain (h : VoteRules M σ Root) (env : HBB4.Env σ M) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b c v u : S.Value} {r n k : Nat}
    (hb : Correlated M σ.correlationSymb w a b) (hc : Correlated M σ.correlationSymb w a c) (hvu : v ≠ u)
    (hn : r ≤ n) (hk : r ≤ k)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k)) :
    StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 1) := by
  induction r generalizing w b c v u n k with
  | zero =>
    obtain ⟨V⟩ := minimal_vote h hw hb hn hv
    obtain ⟨U⟩ := minimal_vote h hw hc hk hu
    -- A minimal rank-zero vote is echo-based, or its transfer source lies outside
    -- the observer's row and (by vote monotonicity) inside the row at the vote.
    have classify : ∀ {x}, (X : MinimalVote (M := M) (σ := σ) w a x 0) →
        Root w X.target x ∨
          StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w 1 := by
      intro x X
      have hX := predecessor_possible hw X.before
      rcases h.vote0? hX X.vote with he | ⟨s, _, hls, ht⟩
      · exact Or.inl (h.root_mono hw X.before he)
      · by_cases hs : Correlated M σ.correlationSymb w a s
        · obtain ⟨e, he, hv⟩ := observedAt_iff.mpr ht
          exact False.elim (X.minimal e he s _ hs (Nat.zero_le _) hv)
        · have hmono : ∀ y, Correlated M σ.correlationSymb w X.target y →
              Correlated M σ.correlationSymb X.event X.target y :=
            fun _ hy => env.2 hw hy X.before
          have hta : Correlated M σ.correlationSymb X.event X.target a :=
            hmono a (env.1.correlationSymm hw X.correlated)
          have hincl : ∀ y, Correlated M σ.correlationSymb w a y →
              Correlated M σ.correlationSymb X.event a y := by
            intro y hy
            exact env.1.correlationTrans hX (env.1.correlationSymm hX hta)
              (hmono y (env.1.correlationTrans hw (env.1.correlationSymm hw X.correlated) hy))
          have has : Correlated M σ.correlationSymb X.event a s :=
            env.1.correlationTrans hX (env.1.correlationSymm hX hta) hls
          exact Or.inr (strictEndingDepthChain_append
            (strictEndingDepthChain_zero hX ⟨X.target, env.1.correlationSymm hX hta⟩)
            X.before hw ⟨hincl, s, has, hs⟩ ⟨X.target, X.correlated⟩)
    rcases classify V with hV | hV
    · rcases classify U with hU | hU
      · have hVU := env.1.correlationTrans hw (env.1.correlationSymm hw V.correlated) U.correlated
        have eq : v = u := h.root_agree hw hVU hV hU
        exact False.elim (hvu eq)
      · exact hU
    · exact hV
  | succ r ih =>
    obtain ⟨V⟩ := minimal_vote h hw hb hn hv
    obtain ⟨U⟩ := minimal_vote h hw hc hk hu
    have hVU := env.1.correlationTrans hw (env.1.correlationSymm hw V.correlated) U.correlated
    obtain ⟨e, f, he, hf, hplace, hve, huf, hord⟩ :=
      quorum_pair_before env hw V.before U.before hVU
        (h.voteN? (predecessor_possible hw V.before) V.vote)
        (h.voteN? (predecessor_possible hw U.before) U.vote)
    have step : ∀ {v u}, v ≠ u →
        (V : MinimalVote (M := M) (σ := σ) w a v (r + 1)) →
        (U : MinimalVote (M := M) (σ := σ) w a u (r + 1)) →
        ∀ e f, e ≪ V.event → f ≪ U.event →
        (⟪e⟫ ⊨[M] σ.vote V.target v r) →
        (⟪f⟫ ⊨[M] σ.vote U.target u r) → e ≪ f → e.place = f.place →
        StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 1 + 1) := by
      intro v u hvu V U e f he hf hve huf hef hplace
      have hfw := accessible_trans hw hf U.before
      have hfpos := predecessor_possible hw hfw
      have hVUw := env.1.correlationTrans hw (env.1.correlationSymm hw V.correlated) U.correlated
      -- Vote monotonicity at the later vote of the switch: `U.target`'s row at `f`
      -- contains its row at `w`.
      have hsw : ∀ y, Correlated M σ.correlationSymb w U.target y →
          Correlated M σ.correlationSymb f U.target y :=
        fun _ hy => env.2 hw hy hfw
      have hUa : Correlated M σ.correlationSymb f U.target a :=
        hsw a (env.1.correlationSymm hw U.correlated)
      have hincl : ∀ y, Correlated M σ.correlationSymb w a y →
          Correlated M σ.correlationSymb f a y := by
        intro y hy
        exact env.1.correlationTrans hfpos (env.1.correlationSymm hfpos hUa)
          (hsw y (env.1.correlationTrans hw (env.1.correlationSymm hw U.correlated) hy))
      have haV := hincl V.target V.correlated
      have haU := env.1.correlationSymm hfpos hUa
      have hVU := env.1.correlationTrans hfpos (env.1.correlationSymm hfpos haV) haU
      have hPast : ObservedAt M f (σ.vote V.target v r) := ⟨e, hef, hve⟩
      obtain ⟨c, k, hrk, hcU, hcv⟩ := h.voteNE hfpos huf
        ((Sat.past _ _ _).mpr ⟨e, hef, hplace, hve⟩) (env.1.correlationSymm hfpos hVU) hvu
      have hcv := observedAt_iff.mpr hcv
      have hac := env.1.correlationTrans hfpos haU hcU
      have hnot : ¬ Correlated M σ.correlationSymb w a c := by
        intro hc
        obtain ⟨g, hgf, hgv⟩ := hcv
        exact U.minimal g (accessible_trans (predecessor_possible hw U.before) hgf hf)
          c k hc (by omega) hgv
      have chain := ih hfpos haV hac hvu (Nat.le_refl r) (by omega : r ≤ k) hPast hcv
      exact strictEndingDepthChain_append chain hfw hw ⟨hincl, c, hac, hnot⟩
        ⟨V.target, V.correlated⟩
    rcases hord with hef | hfe | heq
    · exact step hvu V U e f he hf hve huf hef hplace
    · exact step (Ne.symm hvu) U V f e hf he huf hve hfe hplace.symm
    · subst f
      exact False.elim (hvu (vote_value_eq hve huf))

/-- A vote at the depth threshold dominates all conflicting votes in its row. -/
theorem conflicting_rank_lt (h : VoteRules M σ Root) (env : HBB4.Env σ M) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b c v u : S.Value} {n k : Nat}
    (hb : Correlated M σ.correlationSymb w a b) (hc : Correlated M σ.correlationSymb w a c) (hvu : v ≠ u)
    (hn : maxDepth M (Correlated M σ.correlationSymb) a ≤ n)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k)) :
    k < maxDepth M (Correlated M σ.correlationSymb) a := by
  by_cases hk : k < maxDepth M (Correlated M σ.correlationSymb) a
  · exact hk
  have hchain := conflict_yields_strict_depth_chain h env hw hb hc hvu hn (by omega) hv hu
  have hbound := strictEndingDepthChain_le hchain
  omega

private theorem strict_to_ending
    {R : World P S.EventType → S.Value → S.Value → Prop}
    {a : S.Value} {w : World P S.EventType} {n : Nat}
    (h : StrictEndingDepthChain M R a w n) : EndingDepthChain M R a w n := by
  obtain ⟨ws, hp, hc, hr, _, hend⟩ := h
  refine ⟨ws, hp, hc, ?_, hend⟩
  intro i j hij heq
  obtain ⟨b, hbi, hbj⟩ := (hr i j hij).2
  exact hbj (Eq.mp (congrFun heq b) hbi)

/-- A rank-`r` conflict at `w` exhausts a budget of `r + 1`: the entire anchor
row remains equal at every later possible observer `t`. This also covers the
possibility of an empty final row; no reflexivity hypothesis is needed. -/
theorem row_eq_after_conflict (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    {w t : World P S.EventType} (hw : w.time ⪯ M.history.val)
    (ht : t.time ⪯ M.history.val) (hwt : w ≪ t)
    {a b c v u : S.Value} {r n k : Nat}
    (hab : Correlated M σ.correlationSymb w a b)
    (hac : Correlated M σ.correlationSymb w a c) (hne : v ≠ u)
    (hrn : r ≤ n) (hrk : r ≤ k)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k))
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1) :
    correlationRow (Correlated M σ.correlationSymb) a w =
      correlationRow (Correlated M σ.correlationSymb) a t := by
  have chain := conflict_yields_strict_depth_chain h env hw hab hac hne hrn hrk hv hu
  funext x
  apply propext
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hnot
    have hrows : ∀ z, (z ≪ w ∨ z = w) →
        correlationRow (Correlated M σ.correlationSymb) a z ≠
          correlationRow (Correlated M σ.correlationSymb) a t := by
      intro z hz heq
      have hzx : Correlated M σ.correlationSymb z a x := by
        rcases hz with hz | rfl
        · exact env.2 hw hx hz
        · exact hx
      exact hnot (Eq.mp (congrFun heq x) hzx)
    have hlong := endingDepthChain_append (strict_to_ending chain) hwt ht hrows
    have hlarge := endingDepthChain_le hlong
    omega
  · intro hx
    exact env.2 ht hx hwt


/-- A quorum of echoes explicitly addressed to learner `a`. -/
def EchoCertificate (M : Model S P)
    (Echo : World P S.EventType → S.Value → S.Value → Prop)
    (w : World P S.EventType) (a v : S.Value) : Prop :=
  ∃ Q ∈ (M.learner a).quorums, ∀ p ∈ Q,
    ∃ e, e ≪ w ∧ e.place = p ∧ Echo e a v

theorem echoCertificate_mono
    {Echo : World P S.EventType → S.Value → S.Value → Prop}
    {w e : World P S.EventType} (hw : w.time ⪯ M.history.val) (before : e ≪ w)
    {a v : S.Value} (cert : EchoCertificate M Echo e a v) : EchoCertificate M Echo w a v := by
  obtain ⟨Q,quorum,members⟩ := cert
  refine ⟨Q,quorum,?_⟩
  intro p hp
  obtain ⟨s,prior,author,echo⟩ := members p hp
  exact ⟨s,accessible_trans hw prior before,author,echo⟩

/-- A participant may echo distinct values for locally uncorrelated learners. -/
def ConditionalEchoNE (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Echo : World P S.EventType → S.Value → S.Value → Prop) : Prop :=
  ∀ e, e.time ⪯ M.history.val → ∀ a v, Echo e a v →
    ∀ f, f ≪ e → f.place = e.place → ∀ b u, Echo f b u →
      Correlated M σ.correlationSymb e a b → v = u

theorem echoCertificate_agree
    {Echo : World P S.EventType → S.Value → S.Value → Prop}
    (env : HBB4.Env σ M) (ne : ConditionalEchoNE M σ Echo)
    (unique : ∀ w a b v u, Echo w a v → Echo w b u → v = u)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b v u : S.Value} (edge : Correlated M σ.correlationSymb w a b)
    (left : EchoCertificate M Echo w a v) (right : EchoCertificate M Echo w b u) : v = u := by
  obtain ⟨Q,quorumQ,left⟩ := left
  obtain ⟨R,quorumR,right⟩ := right
  obtain ⟨p,member,seq⟩ := (sat_diamond_pair_iff M w a b Formula.seq).mp
    (env.1.correlationSeq hw edge) Q quorumQ R quorumR
  obtain ⟨e,ew,ep,el⟩ := left p member.1
  obtain ⟨f,fw,fp,fl⟩ := right p member.2
  rcases seq e f ew fw ep fp with before | after | same
  · exact (ne f (predecessor_possible hw fw) b u fl e before (ep.trans fp.symm) a v el
      (env.2 hw (env.1.correlationSymm hw edge) fw)).symm
  · exact ne e (predecessor_possible hw ew) a v el f after (fp.trans ep.symm) b u fl
      (env.2 hw edge ew)
  · subst f
    exact unique e a b v u el fl

/-- The frozen-class conclusion survives the generalized root-certificate rule. -/
theorem frozen_class (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    {rank : S.Value → Nat} (depth : ∀ a, maxDepth M (Correlated M σ.correlationSymb) a ≤ rank a+1)
    {w t : World P S.EventType} (hw : w.time ⪯ M.history.val) (ht : t.time ⪯ M.history.val)
    (before : w ≪ t) {a : S.Value} {C : Set S.Value}
    (trigger : HBB4.HeterogeneousRecovery.Trigger M σ rank w a C)
    {b : S.Value} (member : b ∈ C) :
    HBB4.HeterogeneousRecovery.Row M σ t b = C := by
  obtain ⟨rfl,i,j,v,u,n,k,hi,hj,ne,hn,hk,hv,hu⟩ := trigger
  have lock := row_eq_after_conflict h env hw ht before hi hj ne hn hk hv hu (depth a)
  change HBB4.HeterogeneousRecovery.Row M σ w a = HBB4.HeterogeneousRecovery.Row M σ t a at lock
  change HBB4.HeterogeneousRecovery.Row M σ w a b at member
  change HBB4.HeterogeneousRecovery.Row M σ t b = HBB4.HeterogeneousRecovery.Row M σ w a
  rw [lock] at member ⊢
  exact funext (fun x => propext ⟨env.1.correlationTrans ht member,
    env.1.correlationTrans ht (env.1.correlationSymm ht member)⟩)

/-- info: 'ModalDistribution.LowerBound.LearnerEchoRankSafety.conflicting_rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conflicting_rank_lt

/-- info: 'ModalDistribution.LowerBound.LearnerEchoRankSafety.echoCertificate_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms echoCertificate_agree

/-- info: 'ModalDistribution.LowerBound.LearnerEchoRankSafety.frozen_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_class

end ModalDistribution.LowerBound.LearnerEchoRankSafety
