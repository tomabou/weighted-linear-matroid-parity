import PortFreshMeter
import BoardAvailable

/-! An arbitrary sequence of same-price forest operations carries
the very same physical name supply, geometry and chronological marks.
A reverse can consume its stage only once: the fact needed by History
is derived from the active bud directory in this session. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


open ForestLine.Executable (Frontline Desk)
open BoardCalendar (Log History)
open PortFreshPairs (demand)
open PortLedger (Valid Record)
variable {z₀ z₁ : Record} {s q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Session (t : Table) (u : Input F P) (e : Record)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat) (s : Log F P)
    (f : Frontline F P) (x : Ctrl F P) (xs : List Nat) : Prop where
  desk : s.desk=f.desk
  armed : f.Armed sc A rs E
  ready : Loaded t u e s x xs
  meter : Meter (lines u.m u.n) (PortLedger.cuts e.start).length s xs
  cover : s.Covered
  reverse : s.Reversible f.mark

namespace Session
variable (h : Session t u z₀ sc A rs E s f x xs)
include h

omit [DecidableLE P] in
theorem rise (m : f.desk.meet=none) (p : f.desk.discover=some (i,j)) :
    History sc s (s.wake (f.pool j) i j) ∧ (f.rising i j).desk.stock<f.desk.stock ∧
      Session t u z₀ sc A rs E (s.wake (f.pool j) i j) (f.rising i j) x xs := by
  have q := h.ready.rise h.desk h.armed m p
  refine ⟨q.path,q.progress,q.matchDesk,q.armed,q.stock,h.meter.wake _ _ _,
    Log.coveredWake h.cover,?_⟩
  apply h.reverse.awake h.cover
  · rw [h.desk];exact h.armed.ready.live
  · rw [h.desk];exact h.armed.ready.rest
  · rw [h.desk];exact h.armed.quiet
  rw [h.desk]
  obtain ⟨_,a,b,c,d⟩ := h.armed.ready.live.discovered p
  exact ⟨a,b,d,c⟩

omit [DecidableLE P] in
theorem scrub {l b : Nat} (m : f.desk.meet=some (i,j))
    (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.scrub l b) :
    History sc s (s.scrub l b) ∧ (f.joining i j).desk.stock<f.desk.stock ∧
      Session t u z₀ sc A rs E (s.scrub l b) (f.joining i j) x xs := by
  have q := h.ready.scrub h.desk h.armed m p dir
  refine ⟨q.path,q.progress,q.matchDesk,q.armed,q.stock,h.meter.scrub _ _,h.cover,?_⟩
  change (s.scrub l b).Reversible ((f.desk.route f.mark (f.desk.indexedFork i j)).next
    f.desk (f.desk.indexedFork i j) (f.desk.vacant+1) f.mark)
  rw [dir]
  exact h.reverse.cleared _ _

omit [DecidableLE P] in
theorem swing {l b : Nat} (m : f.desk.meet=some (i,j))
    (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.swing l b) :
    History sc s (s.swing l b) ∧ (f.joining i j).desk.stock<f.desk.stock ∧
      Session t u z₀ sc A rs E (s.swing l b) (f.joining i j) x xs := by
  have rev := h.reverse.available h.armed h.desk m p dir
  have q := h.ready.swing h.desk h.armed m p dir rev
  refine ⟨q.path,q.progress,q.matchDesk,q.armed,q.stock,h.meter.swing _ _,Log.coveredSwing h.cover,?_⟩
  change (s.swing l b).Reversible ((f.desk.route f.mark (f.desk.indexedFork i j)).next
    f.desk (f.desk.indexedFork i j) (f.desk.vacant+1) f.mark)
  rw [dir]
  exact h.reverse.swung (by rw [h.desk];exact Log.routedMark dir) b

omit [DecidableLE P] [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem tick (δ : ParityPrice.Lex P) (v : (f.desk.bump δ).LiveState sc) :
    Session t u z₀ sc A rs E (s.tick δ) (f.shift δ) x xs := by
  refine ⟨?_,h.armed.ticked δ v,⟨h.ready.space,h.ready.stored,
    h.ready.stock.toReady.tick δ,h.ready.stock.account⟩,h.meter.tick δ,h.cover,h.reverse.bumped δ⟩
  change s.desk.bump δ=f.desk.bump δ
  rw [h.desk]

theorem fuse (m : f.desk.meet=some (i,j)) (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.fuse)
    (v : Valid (lines u.m u.n) z₁) (actual : demand z₁=demand z₀+1)
    (old : z₁.start=z₀.start) :
    ∃ y k ys, Runs sc u (pop t) x y (42*physical u.n+31) ∧ Frame t u x y ∧
      xs=k::ys ∧ y.index 22=2*k ∧ y.index 23=2*k+1 ∧ 2*k+1<physical u.n ∧
      History sc s (s.fold (f.desk.indexedFork i j) (2*k) (2*k+1)) ∧
      (f.fuseAt i j (2*k) (2*k+1)).desk.stock<f.desk.stock ∧
      Session t u z₁ sc A rs E (s.fold (f.desk.indexedFork i j) (2*k) (2*k+1))
        (f.fuseAt i j (2*k) (2*k+1)) y ys := by
  obtain ⟨y,k,ys,r,g,rfl,a,b,n,q⟩ := h.ready.fuse h.desk h.armed m p dir v actual
  refine ⟨y,k,ys,r,g,rfl,a,b,n,q.path,q.progress,q.matchDesk,q.armed,q.stock,?_,
    Log.coveredFold h.cover,?_⟩
  · rw [old]
    exact h.meter.fold _
  change (s.fold _ _ _).Reversible ((f.desk.route f.mark (f.desk.indexedFork i j)).next
    f.desk (f.desk.indexedFork i j) (2*k+1) f.mark)
  rw [dir]
  have l : s.desk.LiveState sc := by rw [h.desk];exact h.armed.ready.live
  have z := h.ready.stock.toReady.plan l
  have plan : s.desk.s.Plan (f.desk.indexedFork i j) (2*k) (2*k+1) := by
    rw [h.desk] at z ⊢
    exact h.armed.ready.live.book.plan (b:=h.armed.ready.live.family) rfl rfl
      (h.armed.ready.live.forkRead m p) z
  have rev := h.reverse.folded l plan
  rw [h.desk] at rev
  exact rev

#print axioms rise
#print axioms scrub
#print axioms swing
#print axioms tick
#print axioms fuse
end Session
end PortFreshBank
