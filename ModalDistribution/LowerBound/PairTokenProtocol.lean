import ModalDistribution.LowerBound.HubFastProtocol

/-! # Two-participant token broadcast

An initial own proposal, echo, or slow delivery is a token. Echoes and
deliveries agree with every earlier own token. A slow delivery additionally
observes a token of the other participant, so it certifies both participants.
Only the protected learner list is finite; application values are arbitrary.
-/

namespace ModalDistribution.LowerBound.PairToken

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

class TwoParticipants (P : Type) where
  first : P
  second : P
  distinct : first ≠ second
  covers : ∀ p : P, p = first ∨ p = second

variable {P : Type} [Nonempty P] [DecidableEq P] [TwoParticipants P]

abbrev ps : List P := [TwoParticipants.first,TwoParticipants.second]
omit [Nonempty P] [DecidableEq P] in
theorem casesP (p : P) : p = TwoParticipants.first ∨ p = TwoParticipants.second :=
  TwoParticipants.covers p

omit [Nonempty P] [DecidableEq P] in
theorem allP (p : P) : p ∈ ps := by
  rcases casesP p with rfl | rfl <;> simp [ps]

def other (p : P) : P := if p = TwoParticipants.first then TwoParticipants.second else TwoParticipants.first

omit [Nonempty P] in
theorem other_ne (p : P) : other p ≠ p := by
  rcases casesP p with rfl | rfl <;>
    simp [other,TwoParticipants.distinct,Ne.symm TwoParticipants.distinct]

omit [Nonempty P] in
theorem eq_or_other (p q : P) : p = q ∨ p = other q := by
  rcases casesP p with rfl | rfl <;> rcases casesP q with rfl | rfl <;>
    simp [other,TwoParticipants.distinct,Ne.symm TwoParticipants.distinct]

variable {V : Type}
abbrev Event (V : Type) := (signature V).EventType
abbrev base (V : Type) := (symbols (V := V) 0).toBase
abbrev H (P V : Type) := History P (Event V)
abbrev W (P V : Type) := World P (Event V)
abbrev Mdl (P V : Type) [Nonempty P] := Model (signature V) P
abbrev Token := HubFast.Token (P := P) (V := V)
abbrev Seen := HubFast.Seen (P := P) (V := V)

def Compatible (p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  ∀ u, Seen p h u → u = v

def CanEcho (p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  PaddedEcho.Proposed h v ∧ Compatible p h v

def CanSlow (p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  PaddedEcho.Proposed h v ∧ Seen (other p) h v ∧ Compatible p h v

def Rules (ls : List V) (H : H P V) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E →
    (∃ v, w.event = .some ⟨.propose,[v]⟩) ∨
    (∃ v, w.event = .some ⟨.echo,[v]⟩ ∧ CanEcho w.place w.time v) ∨
    ∃ l v, w.event = .some ⟨.deliverSlow,[l,v]⟩ ∧ l ∈ ls ∧ CanSlow w.place w.time v

omit [Nonempty P] in
theorem echo_rule {ls : List V} {H : H P V} (hr : Rules ls H)
    {w} (hw : w ∈ H.val) {v : V} (he : w.event = .some ⟨.echo,[v]⟩) :
    CanEcho w.place w.time v := by
  rcases hr w hw _ he with ⟨u,hu⟩ | ⟨u,hu,h⟩ | ⟨l,u,hu,_⟩
  · cases he.symm.trans hu
  · cases he.symm.trans hu
    exact h
  · cases he.symm.trans hu

omit [Nonempty P] in
theorem slow_rule {ls : List V} {H : H P V} (hr : Rules ls H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverSlow,[l,v]⟩) :
    l ∈ ls ∧ CanSlow w.place w.time v := by
  rcases hr w hw _ he with ⟨u,hu⟩ | ⟨u,hu,_⟩ | ⟨k,u,hu,h⟩
  · cases he.symm.trans hu
  · cases he.symm.trans hu
  · cases he.symm.trans hu
    exact h

omit [Nonempty P] in
theorem tokens_agree {ls : List V} {H : H P V} (hr : Rules ls H)
    {p : P} (seq : isSequential p H.val) {v u : V}
    (hv : Seen p H.val v) (hu : Seen p H.val u) : v = u := by
  have earlier {s t : W P V} {a b : V} (ht : t ∈ H.val)
      (sv : Token p s a) (tv : Token p t b) (before : s ≪ t) : a = b := by
    rcases tv.2 with ⟨_,first⟩ | echo | ⟨l,slow⟩
    · exact (first s before sv.1).elim
    · exact (echo_rule hr ht echo).2 a ⟨s,before,tv.1.symm ▸ sv⟩
    · exact (slow_rule hr ht slow).2.2.2 a ⟨s,before,tv.1.symm ▸ sv⟩
  obtain ⟨s,hs,sv⟩ := hv
  obtain ⟨t,ht,tu⟩ := hu
  rcases seq s t hs ht sv.1 tu.1 with before | after | same
  · exact earlier ht sv tu before
  · exact (earlier hs tu sv after).symm
  · exact HubFast.token_eq sv (same ▸ tu)

omit [Nonempty P] in
theorem seen_proposal {ls : List V} {H : H P V} (hr : Rules ls H)
    {p : P} {v : V} (seen : Seen p H.val v) : PaddedEcho.Proposed H.val v := by
  obtain ⟨w,hw,_,token⟩ := seen
  rcases token with ⟨label,_⟩ | label | ⟨l,label⟩
  · exact ⟨w,hw,label⟩
  · obtain ⟨s,hs,label⟩ := (echo_rule hr hw label).1
    exact ⟨s,H.time_subset hw s hs,label⟩
  · obtain ⟨s,hs,label⟩ := (slow_rule hr hw label).2.1
    exact ⟨s,H.time_subset hw s hs,label⟩

omit [Nonempty P] in
theorem slow_tokens {ls : List V} {H : H P V} (hr : Rules ls H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverSlow,[l,v]⟩)
    (p : P) : Seen p H.val v := by
  rcases eq_or_other p w.place with same | same
  · exact ⟨w,hw,same.symm,Or.inr (Or.inr ⟨l,he⟩)⟩
  · obtain ⟨t,ht,token⟩ := (slow_rule hr hw he).2.2.1
    exact ⟨t,H.time_subset hw t ht,same ▸ token⟩

def Env (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (M : Mdl P V) : Prop :=
  M.learner = T ∧ corrOf (base V) M = κ ∧ ∃ p, isSequential p M.history.val

def Present (H : H P V) (p : P) (l v : V) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w.event = .some ⟨.deliverSlow,[l,v]⟩

/-- Terminal obligations are relevant precisely when both participants are live. -/
def Fair (ls : List V) (M : Mdl P V) : Prop :=
  (M ⊨ᵀ ThyLive (base V).liveSymb) ∧
  ((∀ p, IsLive (base V) M p M.history.val) →
    (∀ v, PaddedEcho.Proposed M.history.val v → UniqueOccurrence M (base V).propose →
      ∀ l ∈ ls, ∀ p, OccursAt M p ((base V).deliver l v)) ∧
    (∀ a v, Occurs M ((base V).deliver a v) →
      ∀ l ∈ ls, ∀ p, OccursAt M p ((base V).deliver l v)))

theorem agreement {ls : List V} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {M : Mdl P V}
    (hr : Rules ls M.history) (env : Env T κ M)
    {a b v u : V} (hv : Occurs M ((base V).deliver a v))
    (hu : Occurs M ((base V).deliver b u)) : v = u := by
  obtain ⟨p,seq⟩ := env.2.2
  obtain ⟨s,hs,sv⟩ := hv
  obtain ⟨t,ht,tu⟩ := hu
  exact tokens_agree hr seq (slow_tokens hr hs (ofEvent_iff.mp sv).1 p)
    (slow_tokens hr ht (ofEvent_iff.mp tu).1 p)

end ModalDistribution.LowerBound.PairToken
