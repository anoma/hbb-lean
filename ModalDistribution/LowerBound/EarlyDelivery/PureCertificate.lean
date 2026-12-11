import ModalDistribution.LowerBound.HBB4Analysis.CertificateSafety

/-!
# A pure early certificate cannot be contested at its own rank

Consider delivering from a rank-`d` certificate one rank early (`d + 1` is the
depth budget of the learner) only when the delivery has a single proposal in
its past. Then no vote in the past of the certificate is for another value: the
certificate is *pure*.

`no_conflict_above_pure` shows, from the backward rules and the environment
alone, that for `d ≥ 2` no actual world sees a pure rank-`d` vote of the
certificate's quorum together with a vote of rank at least `d` for another
value, for a learner correlated with the certificate's learner there.

Such a vote is what a live participant would need in order to be unable to
follow the delivery (its same-rank vote for the delivered value is then not
licensed by `VoteNE`). For `d ≤ 1` the statement fails.

The argument. Take a causally minimal world `w` seeing both votes. The two
votes already force `d + 1` strict changes of the learner's row at `w`, so the
row at the end of time is the row at `w`. The two rank-`d - 1` certificates
below the votes share a signer sequential at `w`; purity puts its vote for the
delivered value first, so its later vote was licensed by a vote of rank at least
`d` for the other value, seen at that later vote `f`. That vote of rank `d - 1`
has a rank-`d - 2` certificate below it (this is where `d ≥ 2` is used), whose
quorum shares with the pure quorum a signer sequential at the end of time;
purity again puts its pure vote first, so `f` sees a pure vote. Hence `f`, which
is before `w`, also sees both votes.
-/

namespace ModalDistribution.LowerBound.HBB4.PureCertificate

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature.{0}} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

/-- No vote for a value other than `v` lies in the past of `e`. -/
def Pure (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (e : World P S.EventType) (v : S.Value) : Prop :=
  ∀ f, f ≪ e → ∀ c u n, (⟪f⟫ ⊨[M] σ.vote c u n) → u = v

/-- Every member of `Q` has cast a pure `Vote_d(a, v)`. -/
def PureQuorum (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (a v : S.Value) (d : Nat) (Q : Set P) : Prop :=
  ∀ p ∈ Q, ∃ e ∈ M.history.val, e.place = p ∧ (⟪e⟫ ⊨[M] σ.vote a v d) ∧ Pure M σ e v

/-- A world that sees a pure `Vote_d(a, v)` and a vote of rank at least `d` for
another value, for a learner correlated with `a` there. -/
def Contested (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (a v : S.Value) (d : Nat) (w : World P S.EventType) : Prop :=
  w ∈ M.history.val ∧
    ∃ e, e ≪ w ∧ (⟪e⟫ ⊨[M] σ.vote a v d) ∧ Pure M σ e v ∧
      ∃ c u m, u ≠ v ∧ d ≤ m ∧ Correlated M σ.correlationSymb w a c ∧
        ObservedAt M w (σ.vote c u m)

private theorem actual_possible {w : World P S.EventType} (hw : w ∈ M.history.val) :
    w.time ⪯ M.history.val := by
  have hF : (finalWorld M w.place).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hwF : w ≪ finalWorld M w.place := hw
  exact predecessor_possible hF hwF

/-- A contested world has an earlier contested world. -/
private theorem contested_descends (h : ProtocolVM M σ) (cm : CausalMonotonicity M σ)
    {a v : S.Value} {k : Nat}
    (depth : maxDepth M (Correlated M σ.correlationSymb) a ≤ k + 3)
    {Q : Set P} (hQ : Q ∈ (M.learner a).quorums) (pure : PureQuorum M σ a v (k + 2) Q)
    {z : P} (hfin : ∃ b, Correlated M σ.correlationSymb (finalWorld M z) a b)
    {w : World P S.EventType} (bad : Contested M σ a v (k + 2) w) :
    ∃ f, f ≪ w ∧ Contested M σ a v (k + 2) f := by
  obtain ⟨hwmem, e, hew, hve, hpe, c, u, m, huv, hm, hac, g, hgw, hug⟩ := bad
  have hw := actual_possible hwmem
  have hF : (finalWorld M z).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hwF : w ≪ finalWorld M z := hwmem
  have haa : Correlated M σ.correlationSymb w a a :=
    h.correlationTrans hw hac (h.correlationSymm hw hac)
  -- the two votes use up the budget at `w`: the row at the end is the row at `w`
  have chain := ThyHBB4C.VM.conflict_yields_strict_depth_chain h hw haa hac
    (Ne.symm huv) (Nat.le_refl (k + 2)) hm ⟨e, hew, hve⟩ ⟨g, hgw, hug⟩
  have hacF : Correlated M σ.correlationSymb (finalWorld M z) a c := by
    apply Classical.byContradiction
    intro hnot
    have longer := strictEndingDepthChain_append chain hwF hF
      ⟨fun b hb => cm hF hb hwF, c, hac, hnot⟩ hfin
    have := strictEndingDepthChain_le longer
    omega
  -- the certificates one rank below the two votes
  have hepos := predecessor_possible hw hew
  have hgpos := predecessor_possible hw hgw
  have certV := h.voteN? hepos hve
  obtain ⟨g', hg'g, certU⟩ := cert_of_higher_vote h.toBaseProtocol hgpos
    (by omega : k + 1 < m) hug
  have hg'w : g' ≪ w := by
    rcases hg'g with hg' | rfl
    · exact accessible_trans hw hg' hgw
    · exact hgw
  obtain ⟨Q1, hQ1, hV⟩ := quorum_exists_iff.mp certV
  obtain ⟨Q2, hQ2, hU⟩ := quorum_exists_iff.mp certU
  obtain ⟨p, hp, hseq⟩ := (sat_diamond_pair_iff M w a c Formula.seq).mp
    (h.correlationSeq hw hac) Q1 hQ1 Q2 hQ2
  obtain ⟨e1, he1e, he1p, hve1⟩ := hV p hp.1
  obtain ⟨f1, hf1g, hf1p, huf1⟩ := hU p hp.2
  have he1w : e1 ≪ w := accessible_trans hw he1e hew
  have hf1w : f1 ≪ w := accessible_trans hw hf1g hg'w
  have hf1pos := predecessor_possible hw hf1w
  -- purity puts the vote for `v` first
  have order : e1 ≪ f1 := by
    rcases hseq e1 f1 he1w hf1w he1p hf1p with h1 | h1 | h1
    · exact h1
    · exact False.elim (huv (hpe f1 (accessible_trans hepos h1 he1e) c u (k + 1) huf1))
    · subst h1
      exact False.elim (huv (hpe e1 he1e c u (k + 1) huf1))
  -- so the later vote was licensed by a vote of rank at least `k + 2`
  have hcaf : Correlated M σ.correlationSymb f1 c a :=
    h.correlationSymm hf1pos (cm hw hac hf1w)
  obtain ⟨c', m', hm', hcc', hsee⟩ := h.voteNE hf1pos huf1
    ((Sat.past _ _ _).mpr ⟨e1, order, he1p.trans hf1p.symm, hve1⟩) hcaf (Ne.symm huv)
  -- a signer of the certificate below the later vote has a pure vote before it
  have certL := h.voteN? hf1pos huf1
  obtain ⟨Q3, hQ3, hL⟩ := quorum_exists_iff.mp certL
  obtain ⟨q, hq, hseqF⟩ := (sat_diamond_pair_iff M (finalWorld M z) a c Formula.seq).mp
    (h.correlationSeq hF hacF) Q hQ Q3 hQ3
  obtain ⟨e2, he2mem, he2q, hve2, hpe2⟩ := pure q hq.1
  obtain ⟨f2, hf2f1, hf2q, huf2⟩ := hL q hq.2
  have hf2mem : f2 ≪ finalWorld M z := accessible_trans hF hf2f1 (accessible_trans hF hf1w hwF)
  have he2f1 : e2 ≪ f1 := by
    rcases hseqF e2 f2 he2mem hf2mem he2q hf2q with h2 | h2 | h2
    · exact accessible_trans hf1pos h2 hf2f1
    · exact False.elim (huv (hpe2 f2 h2 c u k huf2))
    · subst h2
      exact False.elim (huv (ThyHBB4C.vote_value_eq huf2 hve2))
  refine ⟨f1, hf1w, accessible_trans hF hf1w hwF, e2, he2f1, hve2, hpe2, c', u, m', huv,
    by omega, ?_, observedAt_iff.mpr hsee⟩
  exact h.correlationTrans hf1pos (h.correlationSymm hf1pos hcaf) hcc'

/-- For `d ≥ 2` and a row of `a` that changes at most `d + 1` times, no actual
world sees a pure `Vote_d(a, v)` together with a vote of rank at least `d` for
another value, for a learner correlated with `a` there. -/
theorem no_conflict_above_pure (h : ProtocolVM M σ) (cm : CausalMonotonicity M σ)
    {a v : S.Value} {d : Nat} (hd : 2 ≤ d)
    (depth : maxDepth M (Correlated M σ.correlationSymb) a ≤ d + 1)
    {Q : Set P} (hQ : Q ∈ (M.learner a).quorums) (pure : PureQuorum M σ a v d Q)
    {z : P} (hfin : ∃ b, Correlated M σ.correlationSymb (finalWorld M z) a b)
    (w : World P S.EventType) : ¬ Contested M σ a v d w := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  intro bad
  obtain ⟨t, ht, hmin⟩ := exists_causally_minimal
    (fun x => Contested M σ a v (k + 2) x) ⟨w, bad⟩
  obtain ⟨f, hft, hf⟩ := contested_descends h cm depth hQ pure hfin ht
  exact hmin f hft hf

/-! ## Purity from a single proposal -/

/-- Every vote for `u` has a proposal of `u` in its past. -/
theorem proposal_of_vote (h : BaseProtocol M σ) {g : World P S.EventType}
    (hg : g.time ⪯ M.history.val) {b u : S.Value} {n : Nat}
    (hv : ⟪g⟫ ⊨[M] σ.vote b u n) : ObservedAt M g (σ.propose u) := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨t, ⟨htpos, b', n', hvt, hnt⟩, hmin⟩ := exists_causally_minimal
    (fun x : World P S.EventType => x.time ⪯ M.history.val ∧
      ∃ b n, (⟪x⟫ ⊨[M] σ.vote b u n) ∧ ¬ ObservedAt M x (σ.propose u))
    ⟨g, hg, b, n, hv, hnot⟩
  have earlier : ∀ s, s ≪ t → ∀ c k, (⟪s⟫ ⊨[M] σ.vote c u k) → False := by
    intro s hst c k hs
    have hspos := predecessor_possible htpos hst
    have seen : ObservedAt M s (σ.propose u) := by
      apply Classical.byContradiction
      intro hn
      exact hmin s hst ⟨hspos, c, k, hs, hn⟩
    obtain ⟨e, hes, he⟩ := seen
    exact hnt ⟨e, accessible_trans htpos hes hst, he⟩
  cases n' with
  | zero =>
    rcases h.vote0? htpos hvt with hc | ⟨s, m, _, hs⟩
    · obtain ⟨x, hxt, hx⟩ := quorum_witness hc
      obtain ⟨e, hex, he⟩ := observedAt_iff.mpr (h.echo? (predecessor_possible htpos hxt) hx)
      exact hnt ⟨e, accessible_trans htpos hex hxt, he⟩
    · obtain ⟨x, hxt, hx⟩ := observedAt_iff.mpr hs
      exact earlier x hxt s m hx
  | succ k =>
    obtain ⟨x, hxt, hx⟩ := quorum_witness (h.voteN? htpos hvt)
    exact earlier x hxt b' k hx

/-- If every proposal in the past of `x` is of `v`, every event in the past of
`x` is pure for `v`. -/
theorem pure_of_single_proposal (h : BaseProtocol M σ) {x : World P S.EventType}
    (hx : x.time ⪯ M.history.val) {v : S.Value}
    (single : ∀ u, ObservedAt M x (σ.propose u) → u = v)
    {e : World P S.EventType} (hex : e ≪ x) : Pure M σ e v := by
  intro f hfe c u n hf
  have hepos := predecessor_possible hx hex
  obtain ⟨p, hpf, hp⟩ := proposal_of_vote h (predecessor_possible hepos hfe) hf
  exact single u ⟨p, accessible_trans hx hpf (accessible_trans hx hfe hex), hp⟩

/-- The statement for a delivery with a single proposal in its past.

Let the actual world `x` see a rank-`d` certificate for `(a, v)` and no
proposal other than of `v`, with `d ≥ 2`, and let the row of `a` change at most
`d + 1` times. Then no actual world `w` sees a vote `e` of that certificate
together with a vote of rank at least `d` for another value, for a learner
correlated with `a` at `w`. -/
theorem no_conflict_after_single_proposal (h : ProtocolVM M σ) (cm : CausalMonotonicity M σ)
    {a v : S.Value} {d : Nat} (hd : 2 ≤ d)
    (depth : maxDepth M (Correlated M σ.correlationSymb) a ≤ d + 1)
    {x : World P S.EventType} (hx : x ∈ M.history.val)
    (cert : ⟪x⟫ ⊨[M] σ.voteCertificate a v d)
    (single : ∀ u, ObservedAt M x (σ.propose u) → u = v)
    {z : P} (hfin : ∃ b, Correlated M σ.correlationSymb (finalWorld M z) a b)
    {w e : World P S.EventType} (hw : w ∈ M.history.val) (hew : e ≪ w) (hex : e ≪ x)
    (hve : ⟪e⟫ ⊨[M] σ.vote a v d) {c u : S.Value} {m : Nat} (huv : u ≠ v) (hm : d ≤ m)
    (hac : Correlated M σ.correlationSymb w a c) :
    ¬ ObservedAt M w (σ.vote c u m) := by
  intro hobs
  have hxpos := actual_possible hx
  have hF : (finalWorld M z).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hxF : x ≪ finalWorld M z := hx
  obtain ⟨Q, hQ, hV⟩ := quorum_exists_iff.mp cert
  have pure : PureQuorum M σ a v d Q := by
    intro p hp
    obtain ⟨t, htx, htp, hvt⟩ := hV p hp
    exact ⟨t, accessible_trans hF htx hxF, htp, hvt,
      pure_of_single_proposal h.toBaseProtocol hxpos single htx⟩
  exact no_conflict_above_pure h cm hd depth hQ pure hfin w
    ⟨hw, e, hew, hve, pure_of_single_proposal h.toBaseProtocol hxpos single hex,
      c, u, m, huv, hm, hac, hobs⟩

end ModalDistribution.LowerBound.HBB4.PureCertificate
