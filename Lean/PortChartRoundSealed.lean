import PortChartRoundPulse
/-! A newborn cut is charged to the post-search forest. Its logical
identity may be buried by further contractions, but its *current owner*
remains forward: it cannot be the maximal backward cut being removed.
The owner need not be either endpoint of the cut's own dummy pair. -/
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
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}


def Sealed (s : Frontline F P) (w : Books P) (k : Nat) : Prop :=
  k∈w.cs ∧ ∃d,s.mark (s.desk.s.g.block (w.link k).1)=some d ∧ s.desk.s.g.role d=.minus

theorem Sealed.notFalling (v : Sealed s w k) : w.falling s.desk s.mark k≠true := by
  obtain ⟨_,d,mark,minus⟩:=v
  simp [Books.falling,mark,minus]

theorem Sealed.notMature (v : Sealed s w k) (m : Mature s w δ k) : False :=
  v.notFalling m.2.1

theorem Sealed.shift (v : Sealed s w k) (δ : Lex P) :
    Sealed (s.shift δ) (w.tick s.desk s.mark δ) k := v

theorem Sealed.wake (v : Sealed s w k) (h : Station sc u s w)
    (hit : s.desk.discover=some (i,j)) : Sealed (s.rising i j) w k := by
  obtain ⟨mk,d,md,minus⟩:=v
  have live := h.armed.ready.live
  obtain ⟨_,_,idle,_,edge⟩ := live.discovered hit
  have old := (Shelf.places live.sparse edge).2
  refine ⟨mk,d,md,?_⟩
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

theorem Sealed.turn (v : Sealed s w k) (net : Network u s.desk s.mark w)
    (own : s.mark (s.desk.s.g.block i)=some i) (r : Nat) :
    Sealed ⟨s.desk.swing i r,s.mark,s.pool⟩ w k := by
  obtain ⟨mk,d,md,minus⟩:=v
  refine ⟨mk,d,md,?_⟩
  by_cases same : s.desk.s.g.block d=s.desk.s.g.block i
  · have id : d=i:=Option.some.inj (md.symm.trans
      ((congrArg s.mark ((net.marks _ _ md).2.1.symm.trans same)).trans own))
    subst d
    change (s.desk.s.reorient i).g.role i=.minus
    simp [Book.reorient]
  exact (Book.Turning.outside same).trans minus

theorem Sealed.born (stem : s.desk.s.before c=some r) (t d : Nat) (w : Books P) :
    Sealed (latch s c t d) (w.folder s.desk c t d) (Desk.spare w.cs) := by
  unfold Books.folder
  dsimp only
  rw [stem]
  let a:=s.desk
  let p := install w.p a.s.g.h (a.tag c t d)
  let W := w.attach (Desk.spare w.cs) (area a c t) (joint a t d r) p
  refine ⟨List.mem_cons_self,d,?_,?_⟩
  · change Desk.Response.fuse.next a c d s.mark
      ((a.s.fold c t d).g.block (W.link (Desk.spare w.cs)).1)=some d
    rw [show W.link (Desk.spare w.cs)=joint a t d r from ite_eq_left rfl]
    have present := Band.put (a:=a) (c:=c) stem s.mark d
    have lk := a.s.stemKey c t d
    unfold joint
    split <;> simp only [lk.1,lk.2,present]
  change (a.s.fold c t d).g.role d=.minus
  simp [Book.fold]

theorem Sealed.fold (v : Sealed s w k) (net : Network u s.desk s.mark w)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t d))
    (plan : s.desk.s.Plan c t d) (stem : s.desk.s.before c=some r) :
    Sealed (latch s c t d) (w.folder s.desk c t d) k := by
  obtain ⟨mk,b,mb,minus⟩:=v
  have axis:=(net.axes mk).1
  unfold Books.folder
  dsimp only
  rw [stem]
  let a:=s.desk
  let p := install w.p a.s.g.h (a.tag c t d)
  let W := w.attach (Desk.spare w.cs) (area a c t) (joint a t d r) p
  have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  have link : W.link k=w.link k:=(Books.atOld free mk).1
  refine ⟨List.mem_cons_of_mem _ mk,?_⟩
  change ∃x,Desk.Response.fuse.next a c d s.mark ((a.clip c t d).s.g.block (W.link k).1)=some x ∧
    (a.clip c t d).s.g.role x=.minus
  rw [link]
  by_cases on : a.s.activeKey c (a.s.g.block (w.link k).1)
  · refine ⟨d,?_,by simp [Desk.clip,Book.fold]⟩
    have same : (a.clip c t d).s.g.block (w.link k).1=a.s.tipKey c :=
      (Book.oldAxis fresh axis).2.trans (Book.fused on)
    rw [same]
    exact Band.put (a:=a) (c:=c) stem s.mark d
  obtain ⟨mo,key,_⟩:=net.marks _ _ mb
  have stable:=(Band.untouched (mark:=s.mark) fresh plan axis on).1
  refine ⟨b,?_,(Band.untouched (mark:=s.mark) fresh plan mo (key.symm ▸ on)).2.1.trans minus⟩
  rw [stable,Band.retained plan on]
  exact mb

#print axioms Sealed.notFalling
#print axioms Sealed.notMature
#print axioms Sealed.shift
#print axioms Sealed.wake
#print axioms Sealed.turn
#print axioms Sealed.born
#print axioms Sealed.fold
end PortChart.Exit
