import PortZeroCodes
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open PortRecordBank (top)
open ParityPriceDigits (count)

structure LiftRoot (tab : Table) (k : Nat) (x y : Ctrl F P) (i : Nat) : Prop
    extends Hold x y where
  run : y.index 40=i
  tree : y.index 41=x.index 41
  point : y.index 42=x.index 39
  metadata : y.index 39=header tab+10+k+12*i

structure RootCursor (j : Nat) (x y : Ctrl F P) (i : Nat) : Prop extends Hold x y where
  run : y.index 40=i
  tree : y.index 41=x.index 41
  point : y.index 42=x.index 39+4*i
  size : y.index 39=j

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

theorem rootStart (sc : Scalars P) (tab : Table) (k : Nat) (x : Ctrl F P) :
    LiftRoot tab k x (after sc x (aim tab k)) 0 := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [aim,after,act]
  repeat' apply Hold.set (ok:=by decide)
  exact .id _

theorem LiftRoot.step (sc : Scalars P) (h : LiftRoot tab k x y i) :
    LiftRoot tab k x (after sc y shift12) (i+1) := by
  refine ⟨?_,congrArg Nat.succ h.run,h.tree,h.point,?_⟩
  · simp only [shift12,after,act]
    repeat' apply Hold.set (ok:=by decide)
    exact h.toHold
  change y.index 39+12=_
  rw [h.metadata];omega

theorem LiftRoot.root (sc : Scalars P) (h : LiftRoot tab k x y (64*n))
    (wide : 128≤header tab) (m : x.index (archive tab n+k)=j) :
    RootCursor j x (after sc y bindRoot) 0 := by
  refine ⟨?_,rfl,h.tree,h.point,?_⟩
  · simp only [bindRoot,after,act]
    repeat' apply Hold.set (ok:=by decide)
    exact h.toHold
  change y.index (y.index 39)=_
  rw [show y.index 39=archive tab n+k by rw [h.metadata];unfold archive;omega,
    h.above (show 100≤archive tab n+k by unfold archive;omega),m]

theorem RootCursor.step (sc : Scalars P) (h : RootCursor j x y i) :
    RootCursor j x (after sc y shift4) (i+1) := by
  refine ⟨?_,congrArg Nat.succ h.run,h.tree,?_,h.size⟩
  · simp only [shift4,after,act]
    repeat' apply Hold.set (ok:=by decide)
    exact h.toHold
  change y.index 42+4=_
  rw [h.point];omega

variable [DecidableEq F] [DecidableLE P]
theorem slotRun (sc : Scalars P) (dim : x.index 1=64*u.n) (wide : 128≤header tab)
    (m : x.index (archive tab u.n+k)=j) (le : j≤u.n) :
    ∃ y, Runs sc u (slot tab k) x y (22*(64*u.n)+7) ∧ Hold x y ∧
      y.index 41=x.index 41 ∧ y.index 42=x.index 39+4*j := by
  obtain ⟨v,r,h⟩ := iterate (sc:=sc) (u:=u) (n:=64*u.n) (d:=.le 1 40)
    (body:=block shift12) (k:=13) (fun a y=>LiftRoot tab k x y a) (rootStart sc tab k x)
    (fun a m z h=>⟨by rw [test,h.run,h.keep 1 (by unfold fixed;decide) (by decide),dim];omega,
      _,straight sc u z shift12,h.step sc⟩)
    (fun _ h=>by rw [test,h.run,h.keep 1 (by unfold fixed;decide) (by decide),dim];omega)
  obtain ⟨w,q,z⟩ := iterate (sc:=sc) (u:=u) (n:=j) (d:=.le 39 40)
    (body:=block shift4) (k:=5) (fun a y=>RootCursor j x y a) (h.root sc wide m)
    (fun a m z h=>⟨by rw [test,h.run,h.size];omega,_,straight sc u z shift4,h.step sc⟩)
    (fun _ h=>by rw [test,h.run,h.size];omega)
  refine ⟨_,((straight sc u x (aim tab k)).seq
    (r.seq ((straight sc u v bindRoot).seq q))).mono ?_,z.toHold,z.tree,z.point⟩
  change 3+(64*u.n*15+1+(2+(j*7+1)))≤_
  omega

#print axioms slotRun
end PortZero
