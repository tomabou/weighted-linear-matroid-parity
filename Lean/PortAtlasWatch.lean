import PortAtlasStage
import PortAtlasActualDeadline
import PortClockChart
/-! An arbitrary repeated ordinary positive event, from the live
unsorted class panel to a physical winning pair with genuine price. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}

open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}


def watch (t : Table) :=
  (repaintBuild t ;;ₚ install t) ;;ₚ (PortAtlasActual.contact t ;;ₚ snapshot)

structure Witness (prior : Request t price D x) (z : Ctrl F P) (e : Nat×Nat) : Prop where
  pair : PortClockShift.pair z=orient prior.task e
  nonzero : z.field 1=FiveScan.lookup prior.task e
  due : PortIndexPacket.price z (z.index 101)=FiveScan.due prior.task e
  high : 128≤z.index 101

def budget (prior : Request t price D x) :=
  (40*D.N+6*(FiveScan.reads prior.task + 1))*packet t D.u.n

theorem watchRun (h : Plan t D (x.index 2) prior.desk y) (m : Memory t D y)
    (wide : 128≤header t) (won : (FiveScan.run prior.task).winner=some e) :
    ∃ z, Runs D.sc D.u (watch t) y z (budget prior) ∧ Witness prior z e ∧
      Kept t D (x.index 2) y z := by
  obtain ⟨a,tr,j,s,u,f⟩ := build h m wide
  obtain ⟨b,k,i,g⟩ := place s wide u
  obtain ⟨c,l,_,winner⟩ := PortAtlasDeadline.actual i wide
  obtain ⟨decode,val,fee,high,left,right,shield,tape,_⟩ := winner e won
  obtain ⟨z,r,stable,actual⟩ := snapshotRun D.sc D.u high left right
  have same := stable.keep 101 (by decide)
  have lo := (baseLo t D wide).2.1
  have mid : Kept t D (x.index 2) b c := ⟨shield,fun i h m=>tape i (by omega) m⟩
  have after : Kept t D (x.index 2) c z :=
    ⟨stable.protection wide D (x.index 2),fun _ a _=>stable.keep _ (by omega)⟩
  refine ⟨z,((j.seq k).seq (l.seq r)).mono ?_,
    ⟨actual.trans decode,(congrFun stable.field _).trans val,?_,by omega⟩,
    (f.chain g).chain (mid.chain after)⟩
  · have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
    have many : 64≤D.N := by unfold Job.N;have := D.positive;omega
    change (28+20*D.N*packet t D.u.n+(738*D.N+81))+
      ((8*D.N+6*(FiveScan.reads prior.task+1))*packet t D.u.n+26)≤_
    unfold budget
    rw [Nat.add_mul (40*D.N),Nat.add_mul (8*D.N),Nat.mul_assoc 20,Nat.mul_assoc 8,Nat.mul_assoc 40]
    omega
  rw [same,PortIndexPacket.price,stable.val]
  exact fee

#print axioms watchRun
end PortAtlas
