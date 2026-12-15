import ForestTelescope
import BoardOrder

/-!
# Positive movements on a closed desk

The only extra roster requirement is that eligible ports of a dormant
unit are dormant. Hidden interior endpoints need not be idle. This
property is inherited from the original pair roster and does not need
to be re-established by a separate oracle after a merge.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ForestChain
variable {R F P : Type} {k i j x y t b : Nat}

namespace Desk
variable {a : Desk F P} {mark : Nat → Option Nat} {pool : Nat → Roster}

def Quiet (a : Desk F P) (pool : Nat → Roster) :=
  ∀ i ∈ a.shelf.axes, a.s.g.role i = .idle → ∀ j, (pool i).site j → a.s.g.role j = .idle

variable [IntModule P] [LE P] {sc : Scalars P}

theorem Quiet.woken (h : a.Quiet pool) (r : a.Sleeping sc mark pool)
    (p : Roster) (x y : Nat) : (a.wake p x y).Quiet pool := by
  intro i m e j site
  have out : a.s.g.block i ≠ a.s.g.block y :=
    fun b => (Discovery.inside (p:=p) (x:=x) b).2.2 e
  have old := (Discovery.off (p:=p) (x:=x) out).1.symm.trans e
  have key := ((r i m old).1.live j site).2
  have ne : a.s.g.block j ≠ a.s.g.block y := fun b => out (key.symm.trans b)
  exact (Discovery.off (p:=p) (x:=x) ne).1.trans (h i m old j site)

theorem reversePrice (old : a.s.ReverseAt sc i) (n : a.s.NotIdle) (δ : Lex P) :
    (a.s.bump δ).ReverseAt sc i := by
  obtain ⟨u,q⟩ := old
  refine ⟨u,q.parent,q.names,q.ports,q.stem,q.entry,?_,q.normal⟩
  have sz := ((q.names i).mpr rfl).1
  intro j m
  have e := (q.ports _).mpr (.inl m)
  have down := n.dormant e.1 (fun sj => q.stem ((q.names _).mp ⟨sj,e.2⟩ ▸ m))
  have up : (a.s.bump δ).g.h j = a.s.g.h j + δ := by simp only [Book.bump,advance,down,move]
  rw [up,Book.bumpSend sz]
  have eq : a.s.g.h j + δ - -(a.s.g.h i - δ) = a.s.g.h j - -a.s.g.h i := by grind only
  rw [eq]
  exact q.price j m

theorem Facing.bumped (h : a.Facing sc mark) (n : a.s.NotIdle) (δ : Lex P) :
    (a.bump δ).Facing sc mark := by
  intro i r m e
  have old := h i r m e
  change match mark (a.s.g.block i) with
    | none => a.Lone (a.s.g.block i)
    | some d => a.spareBud d ∧
      (a.s.entry i = d ∨ (d = i ∧ (a.s.bump δ).ReverseAt sc i))
  cases k : mark (a.s.g.block i) with
  | none => rw [k] at old; exact old
  | some d =>
    rw [k] at old
    obtain ⟨mem,l|⟨e,rev⟩⟩ := old
    · exact ⟨mem,.inl l⟩
    exact ⟨mem,.inr ⟨e,reversePrice rev n δ⟩⟩

theorem Sleeping.bumped (r : a.Sleeping sc mark pool) (h : a.Quiet pool) (δ : Lex P) :
    (a.bump δ).Sleeping sc mark pool := by
  intro i m e
  obtain ⟨u,w,stamp⟩ := r i m e
  have still : ∀ j, (pool i).site j → (a.s.bump δ).g.h j = a.s.g.h j := by
    intro j q
    simp only [Book.bump,advance,h _ m e j q,move]
  refine ⟨⟨u.apart,u.active,u.live,?_⟩,w,?_⟩
  · obtain ⟨n,L,N,Q⟩ := u.node
    refine ⟨n,L,N,?_⟩
    intro j live
    change ParityPriceRead.Enc sc
      ((a.s.bump δ).g.h j - -(a.s.bump δ).g.h (pool i).stem) _
    rw [still _ (.inl rfl),still _ (.inr ((L _).mp live))]
    exact Q j live
  change match mark (a.s.g.block i) with
    | none => a.Lone (a.s.g.block i)
    | some d => a.spareBud d ∧ d = (pool i).stem
  exact stamp

variable [Field F]

theorem Quiet.applied {c : Cutout} {response : Response} (h : a.Quiet pool)
    (r : a.Sleeping sc mark pool) (fresh : a.shelf.Fresh (a.tag c t b)) :
    (response.apply a c t b).Quiet pool := by
  intro i m e j site
  cases response with
  | fuse =>
    obtain ⟨axis,idle,out,_⟩ := LiveState.idleOrigin fresh m e
    obtain ⟨mj,key⟩ := (r i axis idle).1.live j site
    have off : ¬a.s.activeKey c (a.s.g.block j) := fun w => out (key ▸ w)
    have free : ¬(j=t ∨ j=b) := _root_.not_or.mpr (Shelf.freed fresh mj)
    change (a.s.fold c t b).g.role j = .idle
    simp only [Book.fold,ite_eq_right free,ite_eq_right off,h i axis idle j site]
  | swing d z =>
    obtain ⟨old,ext⟩ := LiveState.swingIdle (a:=a) (d:=d) (r:=z) e
    have key := ((r i m old).1.live j site).2
    have out : a.s.g.block j ≠ a.s.g.block d := fun f => ext (key.symm.trans f)
    exact (Book.Turning.outside out).trans (h _ m old j site)
  | scrub _ _ => exact h i m e j site

#print axioms Quiet.woken
#print axioms reversePrice
#print axioms Facing.bumped
#print axioms Sleeping.bumped
#print axioms Quiet.applied
end Desk

namespace Frontline
variable {s u : Frontline F P}
  [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  {sc : Scalars P} {A : R → Nat → F} {rs : List R} {xs : List Nat}

def shift (s : Frontline F P) (δ : Lex P) : Frontline F P :=
  {s with desk := s.desk.bump δ}

structure Armed (s : Frontline F P) (sc : Scalars P) (A : R → Nat → F)
    (rs : List R) (xs : List Nat) : Prop where
  ready : s.Ready sc A rs xs
  quiet : s.desk.Quiet s.pool

omit [DecidableEq F] [DecidableEq P] in
theorem Armed.ticked (h : s.Armed sc A rs xs) (δ : Lex P)
    (v : (s.desk.bump δ).LiveState sc) :
    (s.shift δ).Armed sc A rs xs := by
  have b := h.ready
  exact ⟨⟨v,b.side,b.table,b.active.bumped (fun _ => b.live.notIdle) δ,
    b.rest.bumped h.quiet δ⟩,h.quiet⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Armed.next (h : s.Armed sc A rs xs) (e : s.next = some u) :
    u.Armed sc A rs xs := by
  refine ⟨(h.ready.step e).1,?_⟩
  unfold Frontline.next at e
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst u
      exact h.quiet.woken h.ready.rest _ _ _
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i = s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst u
      exact h.quiet.applied (response:=s.desk.route s.mark (s.desk.indexedFork i j))
        h.ready.rest (s.desk.fresh _)
    simp [same] at e

theorem Armed.last (h : s.Armed sc A rs xs) : s.run.last.Armed sc A rs xs :=
  h.ready.runs.progress.preserves (T:=fun b => b.Armed sc A rs xs)
    h.ready h (fun _ _ _ b e => b.next e)

variable [DecidableLE P] {δ : Lex P} {cap : Option (Lex P)} {R₁ C₁ : List Nat}

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Armed.ordered (h : s.Armed sc A rs xs)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (rows : R₁.Perm s.desk.shelf.rows) (cols : C₁.Perm s.desk.shelf.cols)
    (ok : ∀ t, cap = some t → 0 < t)
    (m : s.desk.orderedTime cap R₁ C₁ sc = some δ) :
    s.desk.runFast cap sc = some (δ,(s.shift δ).desk) ∧
    0 < δ ∧ (s.shift δ).Armed sc A rs xs ∧
    (cap = some (δ+δ) ∨ ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M) := by
  rw [Desk.order_eq h.ready.live.sparse rows cols] at m
  obtain ⟨time,pos,v,alt⟩ := h.ready.live.runFast closed ok m
  exact ⟨time,pos,h.ticked δ v,alt⟩

#print axioms Armed.ticked
#print axioms Armed.next
#print axioms Armed.last
#print axioms Armed.ordered
end Frontline
end ForestLine.Executable
