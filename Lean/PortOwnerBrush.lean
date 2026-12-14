import PortOwnerImprint
/-! Set up the bounded survey of one child by resolving its route pointer once, not once per incident axis. A bare pair needs no route storage. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

variable {found : Option (Nat×Nat)}

structure Fixed (x : Ctrl F P) (T U M C H N : Nat) : Prop where
  dim : x.index 1=N
  slot : x.index 10=T
  side : x.index 12=U
  mask : x.index 13=M
  row : x.index 14=C
  hooks : x.index 15=H
  zero : x.index 16=0
  one : x.index 17=1

theorem Fixed.move (f : Fixed x T U M C H N)
    (h : ∀i,i≤17→i≠11→y.index i=x.index i) : Fixed y T U M C H N :=
  ⟨(h 1 (by decide) (by decide)).trans f.dim,(h 10 (by decide) (by decide)).trans f.slot,
    (h 12 (by decide) (by decide)).trans f.side,(h 13 (by decide) (by decide)).trans f.mask,
    (h 14 (by decide) (by decide)).trans f.row,(h 15 (by decide) (by decide)).trans f.hooks,
    (h 16 (by decide) (by decide)).trans f.zero,(h 17 (by decide) (by decide)).trans f.one⟩

def brush:=runUp 27 15 24 1 ;;ₚ
  equal 23 16 (block [.mov 27 13]) (block [.get 27 27])

def stripe (x : Ctrl F P) (m M H d₀ : Nat):=if m=0 then M else x.index (H+d₀)

theorem brushRun (sc : Scalars P) (u : Input F P) (f : Fixed x T U M C H N)
    (high : 49≤H) (tag : x.index 23=m) (d : x.index 24=d₀) (small : d₀<N) :
    ∃y,Runs sc u brush x y (4*N+7) ∧
      y.index 27=stripe x m M H d₀ ∧ (∀i,i≠11→i≠27→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  obtain ⟨z,r,s⟩:=runUpRun sc u x 27 15 24 1 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  rw [f.hooks,d,Nat.mul_one] at s
  rw [d] at r
  let y:=setI z 27 (stripe x m M H d₀)
  have q : z.index 23=m:=(s.kept _ (by decide) (by decide)).trans tag
  have e : z.index 16=0:=(s.kept _ (by decide) (by decide)).trans f.zero
  refine ⟨y,?_,set_eq _ _ _,fun i n ne=>(set_ne _ _ ne).trans (s.kept i n ne),s.field,s.val,s.res⟩
  by_cases h:m=0
  · have w : Runs sc u (block [.mov 27 13]) z y 1:=by
      unfold y;rw [stripe,ite_eq_left h,←f.mask,←s.kept 13 (by decide) (by decide)]
      exact straight sc u z _
    exact (r.seq (Runs.eq (q.trans (h.trans e.symm)) w _)).mono (by omega)
  have w : Runs sc u (block [.get 27 27]) z y 1:=by
    unfold y;rw [stripe,ite_eq_right h,←s.kept (H+d₀) (by omega) (by omega),←s.out]
    exact straight sc u z _
  exact (r.seq (Runs.ne (show z.index 23≠z.index 16 by omega) w _)).mono (by omega)

def paintStart:=block [.lit 36 0,.mov 37 10,.mov 38 12,.mov 39 13,.mov 40 14,
  .mov 41 27,.mov 45 18,.inc 45]
def pave := (brush ;;ₚ paintStart) ;;ₚ stroke

theorem paintStartRun (sc : Scalars P) (u : Input F P) (f : Fixed x T U M C H N)
    (a : x.index 18=i) (b : x.index 19=o) (c : x.index 23=m) (d : x.index 24=d₀)
    (e : x.index 34=t₀) (out : outcome x found) (ptr : x.index 27=W) :
    ∃y,Runs sc u paintStart x y 8 ∧ Cursor y 0 T U M C W ∧ Paint y i m d₀ t₀ o found ∧
      (∀i,i<36 ∨ 45<i→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result:=by
  let y:=setI (setI (setI (setI (setI (setI (setI (setI x 36 0) 37 T) 38 U) 39 M)
    40 C) 41 W) 45 i) 45 (i+1)
  have st : Runs sc u paintStart x y 8:=by
    have eq : after sc x [.lit 36 0,.mov 37 10,.mov 38 12,.mov 39 13,.mov 40 14,
        .mov 41 27,.mov 45 18,.inc 45]=y:=by
      simp [after,act,setI,put,y,f.slot,f.side,f.mask,f.row,ptr,a]
    rw [←eq];exact straight sc u x _
  have k (i : Nat) (h : i<36 ∨ 45<i) : y.index i=x.index i:=by
    unfold y;repeat rw [set_ne _ _ (by omega)]
  exact ⟨y,st,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨f.zero,f.one,a,b,c,d,e,
    outcomeMove out (fun i m=>k _ (by omega)),rfl⟩,k,rfl,rfl,rfl⟩

#print axioms brushRun
#print axioms paintStartRun

end Arm

end PortOwnerView

