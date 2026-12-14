import BoardChroniclePeel
import BoardChronicleDoorTableau
import PortChartReleaseTouch
import PortOwnerTurn
namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortEpoch.Physical
open PortEpoch.Physical.Door (Ticket)
open PortGauge.Trim.Yard (vault)
open PortBill (physical)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline)
open Chronicle (tileRequest)
open FiveBound (width)
open StencilStartup (directory)
open StencilPort (header)
open PortScanArena (mark)

def bill (tb:Table) (n children units count:Nat) :=
  2048*PortBill.physical n*(children+1)+count*PeelProbe.fee tb (width n)+128*PortBill.physical n*(units+1)

structure Staged {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
    (tb:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P) (e:FiveStore.Store F) (rr:PortRoster.Roster)
    (s:Frontline F P) (w:Books P) (routes:Nat→List Nat) (storage:Nat→Nat→List Nat)
    (d:Desk F P) (ds:Nat→Option Nat) (f past:Nat→Nat) (δ:Lex P) (k:Nat) (xs:List Ticket) : Prop where
  trace:∃v z:Ctrl F P,∃rows,Counted tb e (PortBill.physical u.n) (width u.n) (directory tb u.n)
    (vault u.n R+8*(PortBill.physical u.n*PortBill.physical u.n)+12*PortBill.physical u.n)
    (tileRequest u s w routes storage k) rows v z xs
  ready:Reader.Valid tb u R y e rr (w.tick s.desk s.mark δ) d ds f past
  deep:PortDeep.Exact u.n R y d (w.tick s.desk s.mark δ)
  signed:PortShadow.Signed u.n R y d (w.tick s.desk s.mark δ)
  stated:PortOwnerView.Arm.Stated y (vault u.n R+8*(PortBill.physical u.n*PortBill.physical u.n))
      (Schur.parent s w k) (Schur.gate s w k) (tileRequest u s w routes storage k).t
      ((tileRequest u s w routes storage k).mate (tileRequest u s w routes storage k).t)
      (tileRequest u s w routes storage k).run
  length:(tileRequest u s w routes storage k).run.length≤PortBill.physical u.n
  markAt:y.index 42=mark u.n R
  dim:y.index 1=PortBill.physical u.n
  stable:∀i,header tb≤i→i<vault u.n R+8*(PortBill.physical u.n*PortBill.physical u.n)→y.index i=x.index i
  values:∀i,16≤i→y.value i=x.value i
  fields:∀i,3≤i→y.field i=x.field i
  res:y.result=x.result

theorem billPlus (tb:Table) (n children units count:Nat) :
    count*PeelProbe.fee tb (width n) ≤ bill tb n children units count:=by
  unfold bill; omega

#print axioms billPlus
end PortChart.Exit.Doorway
