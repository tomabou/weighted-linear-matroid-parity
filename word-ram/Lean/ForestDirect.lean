import ForestDeskFork

/-!
# Equality projection on an already forward direct child

At a direct parent collision r-y use the current entry as donor.
The proof applies even before the next positive clock change. Only
the separate representation theorem needs actual dummy membership.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityProjection ParityUnits
  ParityClipGraft
variable {F P : Type} [Field F] {a : Desk F P} {i j y r : Nat}

def clearOp (a : Desk F P) (y r : Nat) := create a.s.g (a.s.entry y) r y

def scrub (a : Desk F P) (y r : Nat) : Desk F P :=
  let e := a.clearOp y r
  ⟨{a.shelf with
    M := perform a.shelf.M e
    K := ParityInsertFlow.nextK a.shelf.M a.shelf.K a.shelf.E e},a.s⟩

theorem scrubSide (o : a.Oriented) (y r : Nat) : (a.scrub y r).Oriented := o

theorem scrubDiff (chg : (a.scrub y r).shelf.M i j ≠ a.shelf.M i j) :
    (j = y ∧ a.shelf.M i (a.s.entry y) ≠ 0) ∨
    (i = y ∧ a.shelf.M (a.s.entry y) j ≠ 0) := by
  change perform a.shelf.M (a.clearOp y r) i j ≠ _ at chg
  rw [perform] at chg
  split at chg
  · exact .inr (donor (turn a.shelf.M) (a.clearOp y r) (i:=j) (j:=i) chg)
  exact .inl (donor _ _ chg)

variable [IntModule P]

structure Direct (a : Desk F P) (y r : Nat) : Prop where
  plus : a.s.g.role y = .plus
  parent : a.s.prev (a.s.g.block y) = some r
  tie : a.s.g.h r + a.s.g.h y = 0
  hit : Touch a.shelf.M r y

variable [LE P] {sc : Scalars P} (v : a.LiveState sc) (o : a.Oriented) (p : a.Direct y r)
include v p

theorem scrubDifferent : y ≠ a.s.entry y := by
  intro e
  exact (v.book.parent _ _ p.plus p.parent).2.2.1 ((congrArg a.s.g.role e).symm.trans p.plus)

theorem scrubOuter : a.s.g.block r ≠ a.s.g.block y := by
  intro e
  have lt := (v.book.parent _ _ p.plus p.parent).2.1
  rw [e] at lt
  exact Nat.lt_irrefl _ lt

theorem scrubPrice : a.s.g.h y = a.s.g.h (a.s.entry y) := by
  have prev : a.s.g.h r + a.s.g.h (a.s.entry y) = 0 :=
    (v.book.parent _ _ p.plus p.parent).2.2.2
  have eq := p.tie
  grind only

theorem scrubFeasible : Feasible (a.scrub y r).s.g (a.scrub y r).shelf.M := by
  intro i j out nz
  change Outside a.s.g i j at out
  change 0 ≤ a.s.g.h i + a.s.g.h j
  by_cases ok : (a.scrub y r).shelf.M i j = a.shelf.M i j
  · exact v.dual _ _ out (ok ▸ nz)
  have same : a.s.g.block (a.s.entry y) = a.s.g.block y := (v.book.entrance p.plus p.parent).2
  have eq := scrubPrice v p
  rcases scrubDiff ok with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [eq]
    exact v.dual _ _ (fun b => out (b.trans same)) h
  rw [eq]
  exact v.dual _ _ (fun b => out (same.symm.trans b)) h

theorem scrubLinks : (a.scrub y r).s.Links (a.scrub y r).shelf.M := by
  intro x z mx pr
  let g := a.s.gate (a.s.g.block x)
  have m : a.s.g.role x = .plus := mx
  have e : a.s.prev (a.s.g.block x) = some z := pr
  obtain ⟨_,lt,off,_⟩ := v.book.parent _ _ m e
  have ne : g ≠ y := fun b => off ((congrArg a.s.g.role b).trans p.plus)
  have block : z = y → ¬Touch a.shelf.M g (a.s.entry y) := by
    intro eq
    subst z
    have apart : Outside a.s.g x y := by
      intro h
      rw [h] at lt
      exact Nat.lt_irrefl _ lt
    exact v.protect x y y r m p.plus e p.parent apart (Ne.symm (scrubOuter v p))
      (by rw [AddCommMonoid.add_comm]; exact p.tie) p.hit.symm
  have prev := v.links _ _ m e
  change Touch _ z g
  have left : (a.scrub y r).shelf.M z g = a.shelf.M z g := by
    apply Classical.byContradiction; intro h
    rcases scrubDiff h with h|h
    · exact ne h.1
    exact block h.1 (.inr h.2)
  have right : (a.scrub y r).shelf.M g z = a.shelf.M g z := by
    apply Classical.byContradiction; intro h
    rcases scrubDiff h with h|h
    · exact block h.1 (.inl h.2)
    exact ne h.1
  unfold Touch
  rw [left,right]
  exact prev

include o

theorem scrubFront : Front a.s.g a.shelf.axes (a.scrub y r).shelf.M := by
  have fr := o.front v.sparse
  have z : Touch a.shelf.M r (a.s.entry y) := v.links _ _ p.plus p.parent
  have step := (outgoing (i:=y) (s:=a.s) fr z).1
  have q := (aimed (s:=a.s) fr step p.hit).1
  exact transfer (e:=a.clearOp y r) fr q (v.live p.plus) (v.book.entrance p.plus p.parent).2

theorem scrubSparse : (a.scrub y r).shelf.Sparse := by
  have on : ParityFinite.Support a.shelf.axes a.shelf.M := by
    intro i j nz
    obtain ⟨x,z⟩ := v.sparse.2 i j nz
    exact ⟨List.mem_append_left _ x,List.mem_append_right _ z⟩
  refine ⟨v.sparse.1,?_⟩
  intro i j nz
  obtain ⟨m,n⟩ := ParityFinite.one on (a.clearOp y r) _ _ nz
  obtain ⟨x,z,_⟩ := scrubFront v o p _ _ nz
  exact ⟨(List.mem_append.mp m).resolve_right (fun q => by rw [o.2 i q] at x; contradiction),
         (List.mem_append.mp n).resolve_left (fun q => by rw [o.1 j q] at z; contradiction)⟩

theorem scrubCleared : ¬ Touch (a.scrub y r).shelf.M r y := by
  intro z
  have edge : Touch a.shelf.M r (a.s.entry y) := v.links _ _ p.plus p.parent
  obtain ⟨opp,q⟩ := outgoing (i:=y) (s:=a.s) (o.front v.sparse) edge
  have nz := (aimed (s:=a.s) (scrubFront v o p) opp z).2
  change perform a.shelf.M (a.clearOp y r) _ _ ≠ 0 at nz
  cases h : a.s.g.pos (a.s.entry y) <;>
    simp only [parent,create,incoming,h,Bool.false_eq_true,↓reduceIte,clearOp,perform] at nz q
  · exact nz (clears a.shelf.M (a.clearOp y r) q)
  exact nz (clears (turn a.shelf.M) (a.clearOp y r) q)

theorem scrubGrounded {R : Type} {A : R → Nat → F} {rs : List R} {xs : List Nat}
    (g : a.shelf.Grounded A rs xs)
    (bud : a.s.entry y ∈ a.shelf.D ∨ a.s.entry y ∈ a.shelf.E) :
    (a.scrub y r).shelf.Grounded A rs xs := by
  refine ⟨g.part,g.real,?_,scrubSparse v o p⟩
  have nd : a.shelf.E.Nodup := (List.nodup_append.mp (List.nodup_append.mp v.sparse.1).2.1).2.1
  refine ParityInsertFlow.project g.table nd (a.clearOp y r) ⟨scrubDifferent v p,?_⟩
  rcases bud with m|m
  · have h := o.1 _ (List.mem_append_right _ m)
    simpa [clearOp,create,h] using m
  have h := o.2 _ (List.mem_append_right _ m)
  simpa [clearOp,create,h] using m

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem scrubCalm : (a.scrub y r).s.Calm (a.scrub y r).shelf.M := by
  intro i j mi mj ext tie edge
  have sr := (v.book.parent _ _ p.plus p.parent).1
  have no := scrubCleared v o p
  rcases v.book.uniquePair mi mj sr p.plus ext (scrubOuter v p)
      (tie.trans p.tie.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no edge
  exact no edge.symm

theorem scrubbed : (a.scrub y r).LiveState sc :=
  ⟨scrubSparse v o p,v.book,scrubLinks v p,v.bound,
    Book.Calm.protectedSide v.book (scrubCalm v o p),scrubFeasible v p,v.active,v.idle⟩

variable [DecidableEq F] [DecidableEq P]

theorem scrubNoMeet : (a.scrub y r).meet = none :=
  (scrubbed v o p).exactMeet.mpr (scrubCalm v o p)

theorem scrubDrop : (a.scrub y r).quota < a.quota := by
  have has : a.meet.isSome := by
    cases e : a.meet with
    | some => rfl
    | none =>
      exact False.elim (v.missed e _ _ (v.book.parent _ _ p.plus p.parent).1
        p.plus (scrubOuter v p) p.tie p.hit)
  rw [quota,quota,scrubNoMeet v o p,ite_eq_left has]
  change 2 * (a.domain .idle).length + 0 < 2 * (a.domain .idle).length + 1
  omega

#print axioms scrubSide
#print axioms scrubDiff
#print axioms scrubDifferent
#print axioms scrubOuter
#print axioms scrubPrice
#print axioms scrubFeasible
#print axioms scrubLinks
#print axioms scrubFront
#print axioms scrubSparse
#print axioms scrubCleared
#print axioms scrubGrounded
#print axioms scrubCalm
#print axioms scrubbed
#print axioms scrubNoMeet
#print axioms scrubDrop
end ForestLine.Executable.Desk
