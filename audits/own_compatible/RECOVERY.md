# A fixed recovery regression for local own-vote permission

[`recovery.json`](recovery.json) extends the fixed 38-world hub-follows
counterexample with 13 non-null actions and four null worlds. It is a
55-world execution on the same three-fuse topology, with environment budget
`B = 2`, delivery rank `r = 1`, and live participants `c` and `q3`.
Both live participants deliver value `0` for `L3`.

The verifier uses the exact terminal local obligations of
[`docs/own-vote-recovery.md`](../../docs/own-vote-recovery.md):

* Votes are restricted to the learner's minimal quorum.
* The hub must observe the matching fuse's same-rank side vote through
  rank `r`. This restriction stops above `r`.
* The forward guard checks only the acting participant's own conflicting
  same-rank votes, with exactly the higher-vote exception in `VoteNE`.
* Rank-zero transfer accepts an observed vote of any rank for a currently
  correlated learner. Positive ranks require the predecessor certificate.
* The forward obligations include ranks `0..B`, and delivery still requires
  a rank-`r` certificate.
* Every live participant has a greatest actual null world. Obligations are
  tested at its strict past. Fast-delivery and malformed event labels are
  forbidden.

Run from the repository root:

```sh
python3 scripts/check-own-compatible.py --fixture audits/own_compatible/recovery.json
```

The result checks hereditary transitivity, the complete echo/vote/delivery
backward rules, the fuse environment including final possible worlds, 29
enabled terminal action obligations, and 1,838 instances of the restricted
Knowledge schemes. The realized row depths of `L,L1,L2,L3,O` are
`2,1,2,2,0`. The signer-preserving and outer-quorum reductions used by the
Knowledge check are the same exact finite reductions documented in the
original [`hub-follows audit`](../hub_follows/COUNTEREXAMPLE.md).

Running the script without arguments reconstructs this recovery by finite
saturation and reports 13 added non-null actions. The fixed JSON is checked
independently of that reconstruction. As a negative control, passing the
original 38-world counterexample to this checker fails on a missing terminal
recovery vote at rank two.

This is a single-model regression, not a proof of universal correctness or
completion. The complete mathematical construction is in the linked protocol
note; its certificate-safety and local-permission lemmas are separately
kernel-checked in Lean.
