import PortOrderTrail
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}


structure Slots (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop where
  dim : x.index 1=D.N
  pointer : x.index 23=base t D
  span : x.index 46=PortController.span D.u
  side : x.index 47=extent t D.u
  role : x.index 48=bank D.u.n R
  start : x.index 49=room D.u.n R
  low : x.index 58=trail D.u D.d.line
  next : x.index 59=lead D.u D.d.line
  mate : x.index 60=SinglePortStart.root D.u D.d.mate
  tip : x.index 61=SinglePortStart.root D.u D.d.top

structure Begun (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop
    extends Slots t D R x where
  rows : x.index 54=x.index (top R D.u.n-1)
  cols : x.index 55=x.index (top (top R D.u.n) D.u.n-1)
  atStart : x.index 73=room D.u.n R

def roots : List Atom := [.get 54 54,.get 55 55,.mov 73 49]

def setup (t : Table) := enter t ;;ₚ commands geometry ;;ₚ commands pairs ;;ₚ align ;;ₚ block roots

theorem beginRun (sc : Scalars P) (f : Fixed t D R x) (p : x.index 23=base t D)
    (lo : 100≤R) :
    Quiet x (after sc x roots) ∧ Begun t D R (after sc x roots) := by
  have a : 98≤top R D.u.n-1 := by unfold top;omega
  have b : 98≤top (top R D.u.n) D.u.n-1 := by unfold top;omega
  have q : Quiet x (after sc x roots) := by
    simp only [after,roots,act]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  refine ⟨q,⟨f.dim,p,f.span,f.side,f.role,f.start,f.low,f.next,f.mate,f.tip⟩,?_,?_,f.start⟩
  · rw [q.keep (top R D.u.n-1) (by omega)]
    change x.index (x.index 54)=_
    rw [f.rows]
  rw [q.keep (top (top R D.u.n) D.u.n-1) (by omega)]
  change (setI x 54 (x.index (x.index 54))).index (x.index 55)=_
  rw [f.cols,set_ne _ _ (by omega)]

theorem setupRun (sc : Scalars P) (wide : 128≤header t) (sp : Space t D.u x)
    (ar : Arena t D.u R x) (m : Manifest t D.u D.d x) (dim : x.index 1=D.N)
    (p : x.index 23=base t D) (lo : 100≤R) :
    ∃ y,Runs sc D.u (setup t) x y (762*D.N) ∧ Quiet x y ∧ Begun t D R y := by
  obtain ⟨v,a,b,c⟩ := enterRun sc wide sp ar m dim
  obtain ⟨w,d,e,f⟩ := geometryRun sc c
  obtain ⟨q,g,h,i⟩ := pinRun sc f
  obtain ⟨y,j,k,l⟩ := alignRun sc i
  have keep := ((b.trans e).trans h).trans k
  obtain ⟨r,s⟩ := beginRun sc l ((keep.keep _ (by decide)).trans p) lo
  refine ⟨_,(a.seq (d.seq (g.seq (j.seq (straight sc D.u y roots))))).mono ?_,keep.trans r,s⟩
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  change 135*D.N+55+(580*D.N+17+(44*D.N+22+(8+3)))≤_
  omega

#print axioms setupRun
end PortOrder
