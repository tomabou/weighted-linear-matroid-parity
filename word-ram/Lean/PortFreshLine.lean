import PortFreshDesk
import ForestFreshAt

/-! The chronological book and the grounded, oriented search state
make the very same fold, with names fetched by the actual program.
No Plan, free-label, or collision-fork oracle is an input. -/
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

structure Move (t : Table) (u : Input F P) (z₁ : Record)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (s q : Log F P) (f g : Frontline F P) (y : Ctrl F P) (ys : List Nat) : Prop where
  matchDesk : q.desk=g.desk
  armed : g.Armed sc A rs E
  path : History sc s q
  progress : g.desk.stock<f.desk.stock
  stock : Loaded t u z₁ q y ys

theorem Loaded.fuse (h : Loaded t u z₀ s x xs)
    (sync : s.desk=f.desk) (a : f.Armed sc A rs E) (m : f.desk.meet=some (i,j))
    (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.fuse)
    (v : Valid (lines u.m u.n) z₁) (actual : demand z₁=demand z₀+1) :
    ∃ y k ys, Runs sc u (pop t) x y (42*physical u.n+31) ∧ Frame t u x y ∧
      xs=k::ys ∧ y.index 22=2*k ∧ y.index 23=2*k+1 ∧ 2*k+1<physical u.n ∧
      Move t u z₁ sc A rs E s (s.fold (f.desk.indexedFork i j) (2*k) (2*k+1))
        f (f.fuseAt i j (2*k) (2*k+1)) y ys := by
  have l : s.desk.LiveState sc := sync.symm ▸ a.ready.live
  have plan : ∀ v b, s.desk.s.fresh v b → s.desk.s.Plan (f.desk.indexedFork i j) v b := by
    rw [sync]
    exact fun _ _ free=>a.ready.live.book.plan (b:=a.ready.live.family)
      rfl rfl (a.ready.live.forkRead m p) free
  obtain ⟨y,k,ys,run,fr,head,t1,t2,bd,free,path,stock⟩ :=
    h.fold v actual l (f.desk.indexedFork i j) plan
  rw [sync] at free
  have jump := a.ready.fuseAt m p free
  refine ⟨y,k,ys,run,fr,head,t1,t2,bd,?_,a.fuseAt m p free,path,jump.2.2.2,stock⟩
  change s.desk.clip (f.desk.indexedFork i j) (2*k) (2*k+1) =
    (f.desk.route f.mark (f.desk.indexedFork i j)).apply f.desk (f.desk.indexedFork i j)
      (2*k) (2*k+1)
  rw [sync,dir]
  rfl

#print axioms Loaded.fuse
end PortFreshBank
