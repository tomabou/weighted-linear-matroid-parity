import PortChartRoundInvariant
import PortPriceSingle
import BoardLatch
/-! At a fresh fold its own zero charge rises; at any later positive
clock the usual cap may be applied without a spurious zero deadline. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack
variable {r : Nat} {c : Cutout}


theorem LivePrice.newCut (stem : s.desk.s.before c=some r) (all : w.paidAll) (t d : Nat) :
    LivePrice (latch s c t d) (w.folder s.desk c t d) := by
  let a:=s.desk
  change LivePrice (latch s c t d) (w.folder a c t d)
  unfold Books.folder
  dsimp only
  rw [show a.s.before c=some r from stem]
  let p := install w.p a.s.g.h (a.tag c t d)
  let W := w.attach (Desk.spare w.cs) (area a c t) (joint a t d r) p
  intro k mk
  rcases List.mem_cons.mp mk with eq|old
  · subst k
    refine Or.inr ⟨d,?_,?_,?_⟩
    · change Desk.Response.fuse.next a c d s.mark
        ((a.s.fold c t d).g.block (W.link (Desk.spare w.cs)).1)=some d
      have new : W.link (Desk.spare w.cs)=joint a t d r := ite_eq_left rfl
      rw [new]
      have present := Band.put (a:=a) (c:=c) stem s.mark d
      have lk := a.s.stemKey c t d
      unfold joint
      split <;> simp only [lk.1,lk.2,present]
    · change d=(W.link (Desk.spare w.cs)).1 ∨ d=(W.link (Desk.spare w.cs)).2
      rw [show W.link (Desk.spare w.cs)=joint a t d r from ite_eq_left rfl]
      unfold joint
      split <;> simp
    · change (a.s.fold c t d).g.role d=.minus
      simp [Book.fold]
  left
  have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  change 0 < W.q k
  rw [show W.q k=w.q k from (Books.atOld free old).2.2]
  exact all k old

theorem LivePrice.toSeason (a : LivePrice s w) (q : Fence s.desk) : Season s w := by
  intro k mk
  rcases a k mk with paid|⟨i,mark,d,_⟩
  · exact .inl paid
  exact .inr ⟨q,i,mark,d⟩

theorem LivePrice.again (h : Station sc u s w) (a : LivePrice s w)
    (hit : s.desk.discover=some (i,j)) :
    LivePrice (s.rising i j) w := by
  have live := h.armed.ready.live
  obtain ⟨_,_,idle,_,edge⟩ := live.discovered hit
  have old := (Shelf.places live.sparse edge).2
  intro k mk
  rcases a k mk with paid|⟨d,md,which,minus⟩
  · exact .inl paid
  refine .inr ⟨d,md,which,?_⟩
  by_cases same : s.desk.s.g.block (w.link k).1 = s.desk.s.g.block j
  · obtain ⟨_,_,acts⟩ := h.armed.ready.rest j old idle
    rw [same] at md
    rw [md] at acts
    have off := h.armed.quiet _ old idle d (.inl acts.2)
    rw [minus] at off
    contradiction
  have block : s.desk.s.g.block d ≠ s.desk.s.g.block j :=
    fun eq=>same ((h.escrow.toNetwork.marks _ _ md).2.1.symm.trans eq)
  change (s.desk.s.wake (s.pool j) i j).g.role d = .minus
  simp [Book.wake,block,minus]

theorem LivePrice.merge (h : Station sc u s w) (period : Season s w)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j) (t d : Nat) :
    LivePrice (s.fuseAt i j t d) (w.fuse s i j t d) := by
  let c:=s.desk.indexedFork i j
  have v := h.armed.ready.live
  have f := v.forkRead hit same
  have all := period.atMeet v hit
  obtain ⟨r,stem⟩:=h.plain.normal v f (v.found hit).2.2
  change LivePrice ⟨(s.desk.route s.mark c).apply s.desk c t d,
      (s.desk.route s.mark c).next s.desk c d s.mark,s.pool⟩
    (w.respond s.desk c t d (s.desk.route s.mark c))
  cases s.desk.route s.mark c with
  | fuse => exact LivePrice.newCut stem all t d
  | _ => exact LivePrice.fromPaid all

theorem LivePrice.next (a : LivePrice s w) (h : Station sc u s w)
    (period : Season s w) (e : s.next=some z) : LivePrice z (w.next s) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some pair =>
      obtain ⟨i,j⟩ := pair
      simp only [q,Option.some.injEq] at e
      subst z
      exact LivePrice.again h a q
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact LivePrice.merge h period m same _ _
    simp [same] at e

#print axioms LivePrice.newCut
#print axioms LivePrice.toSeason
#print axioms LivePrice.again
#print axioms LivePrice.merge
#print axioms LivePrice.next
end PortChart.Exit
