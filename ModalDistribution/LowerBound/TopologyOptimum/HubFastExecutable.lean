import ModalDistribution.LowerBound.TopologyOptimum.HubFastStar

/-! # Executable finite-history permissions for the hub protocol

The checkers below compute with literal hereditary histories and decidable
participant/value equality. `permittedCheck_spec` proves that the executable
test is exactly the mathematical permission, including the original fast
guard. No decision oracle for a set of protocols is involved.
-/

namespace ModalDistribution.LowerBound.HubFast.Executable

open BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append)
open scoped PreHistory

variable {P V : Type}

local instance : DecidableEq (signature V).EventSymb :=
  (inferInstance : DecidableEq BudgetDepth.Rounds.EventSymbol)
local instance [DecidableEq V] : DecidableEq (signature V).Value := (inferInstance : DecidableEq V)

private def eventDecidableEq [DecidableEq V] : DecidableEq (Event V) := fun a b => by
  cases a with
  | mk sa xa =>
    cases b with
    | mk sb xb =>
      by_cases hs : sa = sb
      · subst sb
        by_cases hx : xa = xb
        · subst xb; exact isTrue rfl
        · exact isFalse (fun h => hx (congrArg Signature.Event.args h))
      · exact isFalse (fun h => hs (congrArg Signature.Event.sym h))

local instance [DecidableEq V] : DecidableEq (Event V) := eventDecidableEq

deriving instance DecidableEq for MaybeEvent
attribute [-instance] instDecidableEqMaybeEvent
local instance {E : Type} [DecidableEq E] : DecidableEq (MaybeEvent E) := instDecidableEqMaybeEvent

private def listDecEq {A : Type} (xs ys : List A)
    (cmp : ∀ x ∈ xs, ∀ y ∈ ys, Decidable (x = y)) : Decidable (xs = ys) :=
  match xs,ys with
  | [],[] => isTrue rfl
  | [],_ :: _ => isFalse (by intro h; cases h)
  | _ :: _,[] => isFalse (by intro h; cases h)
  | x :: xt,y :: yt =>
    match cmp x (List.mem_cons_self) y (List.mem_cons_self) with
    | isFalse hn => isFalse (fun he => hn (List.cons.inj he).1)
    | isTrue he =>
      match listDecEq xt yt (fun a ha b hb => cmp a (List.mem_cons_of_mem x ha)
          b (List.mem_cons_of_mem y hb)) with
      | isFalse hn => isFalse (fun h => hn (List.cons.inj h).2)
      | isTrue ht => isTrue (by rw [he,ht])
termination_by xs.length

private def historyDecEq {A E : Type} [DecidableEq A] [DecidableEq E]
    (h k : PreHistory A E) : Decidable (h = k) := by
  cases h with
  | mk xs =>
    cases k with
    | mk ys =>
      have cmp : ∀ t ∈ xs, ∀ u ∈ ys, Decidable (t = u) := by
        intro t ht u hu
        rcases t with ⟨pt,et,htime⟩
        rcases u with ⟨pu,eu,utime⟩
        have dp : Decidable (pt = pu) := inferInstance
        cases dp with
        | isFalse hn => exact isFalse (fun h => hn (congrArg Prod.fst h))
        | isTrue he =>
          subst pu
          have de : Decidable (et = eu) := inferInstance
          cases de with
          | isFalse hn => exact isFalse (fun h => hn (congrArg World.event h))
          | isTrue he =>
            subst eu
            cases historyDecEq htime utime with
            | isFalse hn => exact isFalse (fun h => hn (congrArg World.time h))
            | isTrue he => exact isTrue (by rw [he])
      cases listDecEq xs ys cmp with
      | isFalse hn => exact isFalse (fun he => hn (PreHistory.mk.inj he))
      | isTrue he => exact isTrue (congrArg PreHistory.mk he)
termination_by PreHistory.height h
decreasing_by
  exact PreHistory.height_lt_of_happensBefore ⟨_,_,ht⟩

local instance {A E : Type} [DecidableEq A] [DecidableEq E] : DecidableEq (PreHistory A E) := historyDecEq

def args : MaybeEvent (Event V) → List V
  | .none => []
  | .some e => e.args

def values (h : PreHistory P (Event V)) : List V := h.toList.flatMap fun w => args w.event

theorem value_mem {h : PreHistory P (Event V)} {w : World P (Event V)} (hw : w ∈ h)
    {e : Event V} (he : w.event = .some e) {v : V} (hv : v ∈ e.args) : v ∈ values h := by
  apply List.mem_flatMap.mpr
  refine ⟨w,mem_toList.mpr hw,?_⟩
  rw [he]
  exact hv

theorem ownEcho_value {p : P} {h : PreHistory P (Event V)} {v : V}
    (hv : OwnEcho p h v) : v ∈ values h := by
  obtain ⟨w,hw,_,he⟩ := hv
  exact value_mem hw he List.mem_cons_self

theorem token_value {hub : P} {h : PreHistory P (Event V)} {v : V}
    (hv : Seen hub h v) : v ∈ values h := by
  obtain ⟨w,hw,_,he⟩ := hv
  rcases he with ⟨he,_⟩ | he | ⟨l,he⟩
  · exact value_mem hw he List.mem_cons_self
  · exact value_mem hw he List.mem_cons_self
  · exact value_mem hw he (List.mem_cons_of_mem _ List.mem_cons_self)

variable [DecidableEq P] [DecidableEq V]

def proposedCheck (h : PreHistory P (Event V)) (v : V) : Bool :=
  decide (∃ w ∈ h.toList, w.event = .some ⟨.propose,[v]⟩)

omit [DecidableEq P] in
theorem proposedCheck_spec (h : PreHistory P (Event V)) (v : V) :
    proposedCheck h v = true ↔ PaddedEcho.Proposed h v := by
  simp only [proposedCheck,decide_eq_true_eq,PaddedEcho.Proposed,mem_toList]

def ownEchoCheck (p : P) (h : PreHistory P (Event V)) (v : V) : Bool :=
  decide (∃ w ∈ h.toList, w.place = p ∧ w.event = .some ⟨.echo,[v]⟩)

theorem ownEchoCheck_spec (p : P) (h : PreHistory P (Event V)) (v : V) :
    ownEchoCheck p h v = true ↔ OwnEcho p h v := by
  simp only [ownEchoCheck,decide_eq_true_eq,OwnEcho,mem_toList]

def tokenCheck (hub : P) (w : World P (Event V)) (v : V) : Bool :=
  decide (w.place = hub ∧ ((w.event = .some ⟨.propose,[v]⟩ ∧ ∀ u ∈ w.time.toList, u.place ≠ hub) ∨
    w.event = .some ⟨.echo,[v]⟩ ∨ ∃ l ∈ args w.event, w.event = .some ⟨.deliverSlow,[l,v]⟩))

theorem tokenCheck_spec (hub : P) (w : World P (Event V)) (v : V) :
    tokenCheck hub w v = true ↔ Token hub w v := by
  simp only [tokenCheck,decide_eq_true_eq,Token,mem_toList]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l,_,h⟩; exact ⟨l,h⟩
  · rintro ⟨l,h⟩
    exact ⟨l,by rw [h]; exact List.mem_cons_self,h⟩

def seenCheck (hub : P) (h : PreHistory P (Event V)) (v : V) : Bool :=
  h.toList.any fun w => tokenCheck hub w v

theorem seenCheck_spec (hub : P) (h : PreHistory P (Event V)) (v : V) :
    seenCheck hub h v = true ↔ Seen hub h v := by
  simp only [seenCheck,List.any_eq_true,tokenCheck_spec,mem_toList,Seen]

def sequentialCheck (p : P) (h : PreHistory P (Event V)) : Bool :=
  decide (∀ s ∈ h.toList, ∀ t ∈ h.toList, s.place = p → t.place = p →
    s ∈ t.time.toList ∨ t ∈ s.time.toList ∨ s = t)

theorem sequentialCheck_spec (p : P) (h : PreHistory P (Event V)) :
    sequentialCheck p h = true ↔ isSequential p h := by
  simp only [sequentialCheck,decide_eq_true_eq,mem_toList,isSequential,World.accessible]
  constructor
  · intro hs s t hm hn; exact hs s hm t hn
  · intro hs s hm t hn; exact hs s t hm hn

def allEchoCheck (p : P) (h : PreHistory P (Event V)) (v : V) : Bool :=
  decide (∀ u ∈ values h, ownEchoCheck p h u = true → u = v)

theorem allEchoCheck_spec (p : P) (h : PreHistory P (Event V)) (v : V) :
    allEchoCheck p h v = true ↔ ∀ u, OwnEcho p h u → u = v := by
  simp only [allEchoCheck,decide_eq_true_eq,ownEchoCheck_spec]
  constructor
  · intro hs u hu; exact hs u (ownEcho_value hu) hu
  · intro hs u _ hu; exact hs u hu

def allTokenCheck (hub : P) (h : PreHistory P (Event V)) (v : V) : Bool :=
  decide (∀ u ∈ values h, seenCheck hub h u = true → u = v)

theorem allTokenCheck_spec (hub : P) (h : PreHistory P (Event V)) (v : V) :
    allTokenCheck hub h v = true ↔ ∀ u, Seen hub h u → u = v := by
  simp only [allTokenCheck,decide_eq_true_eq,seenCheck_spec]
  constructor
  · intro hs u hu; exact hs u (token_value hu) hu
  · intro hs u _ hu; exact hs u hu

def permittedCheck (ps : List P) (hub p : P) (h : PreHistory P (Event V)) : Action V → Bool
  | .echo v => proposedCheck h v && allEchoCheck p h v &&
      decide (p = hub → allTokenCheck hub h v = true)
  | .slow _ v => (decide (p = hub) && proposedCheck h v && allTokenCheck hub h v) ||
      (decide (p ≠ hub) && seenCheck hub h v)
  | .fast _ v => decide (∀ q ∈ ps, sequentialCheck q h = true → ownEchoCheck q h v = true)

theorem permittedCheck_spec (ps : List P) (allP : ∀ p, p ∈ ps) (hub p : P)
    (h : PreHistory P (Event V)) (a : Action V) :
    permittedCheck ps hub p h a = true ↔ Permitted hub p h a := by
  cases a with
  | echo v =>
    simp only [permittedCheck,Bool.and_eq_true,decide_eq_true_eq,proposedCheck_spec,
      allEchoCheck_spec,allTokenCheck_spec,Permitted,CanEcho]
    exact and_assoc
  | slow l v =>
    simp only [permittedCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      proposedCheck_spec,seenCheck_spec,allTokenCheck_spec,Permitted,CanSlow]
    simp only [and_assoc]
  | fast l v =>
    simp only [permittedCheck,decide_eq_true_eq,sequentialCheck_spec,ownEchoCheck_spec,Permitted,CanFast]
    exact ⟨fun h q => h q (allP q),fun h q _ => h q⟩

def qualifiedCheck (ls : List V) : Action V → Bool
  | .echo _ => true
  | .slow l _ | .fast l _ => decide (l ∈ ls)

theorem qualifiedCheck_spec (ls : List V) (a : Action V) :
    qualifiedCheck ls a = true ↔ Qualified ls a := by
  cases a <;> simp [qualifiedCheck,Qualified]

/-- Execute a chosen local action when and only when its exact permission holds.
The caller supplies its observed history; no topology/correlation oracle is
used by this compulsory-hub implementation. -/
def perform (ps : List P) (hub : P) (ls : List V) (H : History P (Event V))
    (p : P) (a : Action V) : Option (History P (Event V)) :=
  if qualifiedCheck ls a && permittedCheck ps hub p H.val a then
    some (append H p (.some a.atom)) else none

theorem perform_spec (ps : List P) (allP : ∀ p, p ∈ ps) (hub : P) (ls : List V)
    (H : History P (Event V)) (p : P) (a : Action V) :
    perform ps hub ls H p a = some (append H p (.some a.atom)) ↔
      Qualified ls a ∧ Permitted hub p H.val a := by
  simp [perform,qualifiedCheck_spec,permittedCheck_spec ps allP]

/-- Environment proposals are always accepted. -/
def propose (H : History P (Event V)) (p : P) (v : V) : History P (Event V) :=
  append H p (.some ⟨.propose,[v]⟩)

/-- Replay any finite chosen action schedule, reporting the first disallowed
action by returning `none`. -/
def replay (ps : List P) (hub : P) (ls : List V) (H : History P (Event V)) :
    List (P × Action V) → Option (History P (Event V))
  | [] => some H
  | (p,a) :: rest => (perform ps hub ls H p a).bind fun K => replay ps hub ls K rest

theorem perform_preserves (ps : List P) (allP : ∀ p, p ∈ ps) (hub : P) (ls : List V)
    {H K : History P (Event V)} (hr : Rules hub ls H) {p : P} {a : Action V}
    (h : perform ps hub ls H p a = some K) : Rules hub ls K := by
  have enabled : Qualified ls a ∧ Permitted hub p H.val a := by
    unfold perform at h
    split at h
    · rename_i he
      have both : qualifiedCheck ls a = true ∧ permittedCheck ps hub p H.val a = true := by
        simpa only [Bool.and_eq_true] using he
      exact ⟨(qualifiedCheck_spec ls a).mp both.1,
        (permittedCheck_spec ps allP hub p H.val a).mp both.2⟩
    · contradiction
  have same : K = append H p (.some a.atom) :=
    Option.some.inj (h.symm.trans ((perform_spec ps allP hub ls H p a).mpr enabled))
  subst K
  intro w hw E hE
  rcases HBB4.Stable.Construction.mem_append.mp hw with rfl | hw
  · exact Or.inr ⟨a,rfl,enabled⟩
  · exact hr w hw E hE

omit [DecidableEq P] [DecidableEq V] in
theorem propose_preserves (hub : P) (ls : List V) {H : History P (Event V)}
    (hr : Rules hub ls H) (p : P) (v : V) : Rules hub ls (propose H p v) := by
  intro w hw E hE
  rcases HBB4.Stable.Construction.mem_append.mp hw with rfl | hw
  · exact Or.inl ⟨v,rfl⟩
  · exact hr w hw E hE

theorem replay_preserves (ps : List P) (allP : ∀ p, p ∈ ps) (hub : P) (ls : List V)
    (schedule : List (P × Action V)) {H K : History P (Event V)}
    (hr : Rules hub ls H) (h : replay ps hub ls H schedule = some K) : Rules hub ls K := by
  induction schedule generalizing H with
  | nil => exact Option.some.inj h ▸ hr
  | cons x rest ih =>
    cases hp : perform ps hub ls H x.1 x.2 with
    | none => simp [replay,hp] at h
    | some J =>
      apply ih (perform_preserves ps allP hub ls hr hp)
      simpa [replay,hp] using h

/-- Arbitrary natural values are accepted without belonging to the learner list.
The slow action is available immediately after the initial hub proposal. -/
example : (perform (P := Fin 3) [0,1,2] 0 [7,9]
    (propose emptyHist 0 (1000000 : Nat)) 1 (.slow 7 1000000)).isSome = true := by
  decide

/-- The executable trace accepts six fast deliveries after the original
all-sequential-echo guard becomes true. It retains the depth-two slow prefix. -/
def exampleRun : Option (History (Fin 3) (Event Nat)) :=
  replay [0,1,2] 0 [7,9] (propose emptyHist 0 1000000)
    [(1,.slow 7 1000000),
     (0,.echo 1000000),(1,.echo 1000000),(2,.echo 1000000),
     (0,.fast 7 1000000),(1,.fast 7 1000000),(2,.fast 7 1000000),
     (0,.fast 9 1000000),(1,.fast 9 1000000),(2,.fast 9 1000000)]

/-- info: some (11, 6) -/
#guard_msgs in
#eval exampleRun.map fun H => (H.val.toList.length,
  H.val.toList.countP fun w => match w.event with
    | .some e => decide (e.sym = .deliverFast)
    | .none => false)

/-- info: 'ModalDistribution.LowerBound.HubFast.Executable.permittedCheck_spec' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms permittedCheck_spec

/-- Conflicting later proposals stay free, while a conflicting hub echo is
rejected after the initial hub endorsement. -/
example : (perform (P := Fin 3) [0,1,2] 0 [7,9]
    (propose (propose emptyHist 0 (1000000 : Nat)) 2 17) 0 (.echo 17)).isSome = false := by
  decide

end ModalDistribution.LowerBound.HubFast.Executable
