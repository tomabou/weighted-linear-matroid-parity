import PortOrderEvent
/-! Recover all four resident maps and the boot chart after the ordered
zero-contact detector. In particular an empty result need not re-sort. -/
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

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

open PortLaunch (orderedR orderedC canonicalAxes)
open PortRecordBank (start)
open PortDeadlineMerge (key)
open PortZero (Account Encoding)
open BoardCalendar (Sample)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
variable [DecidableEq P] {s : Store F}

open PortRecordStart (Issued)
open ParityPrice (Lex)
variable {z₀ : FiveScan.Task Nat Nat (Lex P) F} {tr : Tree Nat Nat} {f : Nat→Nat}

theorem Bridge.issued (g : Bridge n R x y) (a : Issued x R z₀) : Issued y R z₀ := by
  have lo := a.low
  have hi := a.high
  have first := a.mid
  have second := a.stop
  have eq := a.link
  have len := a.count
  have free : R≤room n R := Nat.le_add_right .. 
  have b : 100≤R := by omega
  have l := g.low (i:=27) b (by decide) (by decide)
  have m := g.low (i:=28) b (by decide) (by decide)
  have k := g.low (i:=29) b (by decide) (by decide)
  have r := g.low (i:=30) b (by decide) (by decide)
  refine ⟨by omega,by omega,?_,?_,?_,by omega,by omega,by omega,by omega⟩
  · rw [l];exact a.rows.copy (fun _ _ _=>g.early (by omega) (by omega))
  · rw [k];exact a.cols.copy (fun _ _ _=>g.early (by omega) (by omega))
  rw [l];exact a.data.copy (fun _ _ _=>g.early (by omega) (by omega))

theorem Bridge.stable (g : Bridge n R x y)
    (a : PortRecordBank.Stable x n q p xs f tr) (bound : top q n≤room n R) :
    PortRecordBank.Stable y n q p xs f tr := by
  have lo := a.low
  have begin : q≤PortRecordBank.strip q n := Nat.le_add_right _ _
  obtain ⟨l,r⟩ := a.room
  have len := a.perm.length_eq
  rw [List.length_map] at len
  have equal (i) (m : i∈items tr) : key y i=key x i := g.prices (a.present m).1
  refine ⟨⟨lo,a.small,a.room,?_,?_,?_,?_,?_,a.perm,?_,?_,a.good,a.height⟩,?_⟩
  · rw [g.early (i:=top q n-1) (by omega) (by omega),
      g.early (i:=PortRecordBank.cell q n xs.length) (by omega) (by omega),a.ptr]
  · rw [g.early (i:=top q n-2) (by omega) (by omega),a.base]
  · rw [g.early (i:=top q n-3) (by omega) (by omega),a.length]
  · rw [g.early (i:=top q n-4) (by omega) (by omega),a.address]
  · exact a.data.copy (fun _ _ _ => g.early (by omega) (by omega))
  · exact a.ordered.imp_of_mem (by intro i j mi mj le;rw [equal i mi,equal j mj];exact le)
  · rw [g.early (i:=top q n-1) (by omega) (by omega)]
    exact a.live.transport (fun _ k _=>g.early k (by omega))
  exact List.Pairwise.imp_of_mem (by intro i j mi mj e;rw [equal i mi,equal j mj];exact e) a.ties

theorem Bridge.banks (g : Bridge n R x y) (b : 100≤R) (a : Banks x n R p z₀ trees) :
    Banks y n R p z₀ trees := by
  refine ⟨(g.low b (by decide) (by decide)).trans a.pointer,
    (g.low b (by decide) (by decide)).trans a.high,
    g.issued a.send,g.payload a.words,fun i j=>⟨g.stable (a.bank i j).toStable ?_,(a.bank i j).exactOrder⟩⟩
  cases i <;> cases j <;> simp [start,top,room,physical] <;> omega

#print axioms Bridge.banks
end PortOrder
