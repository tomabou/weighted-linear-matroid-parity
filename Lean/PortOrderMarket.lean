import PortOrderWire
/-! The address computation and stream writes preserve all earlier
sender trees, the signed height payload and the installed store. -/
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


def reference (o : Order D a) (v : a.LiveState sc) : Sample F P :=
  ⟨BoardCalendar.init a,none,orderedR D,orderedC D,
    by change (orderedR D).Perm a.shelf.rows;rw [o.rows];exact (canonicalAxes D).2.1,
    by change (orderedC D).Perm a.shelf.cols;rw [o.cols];exact (canonicalAxes D).2.2,v.sparse⟩

theorem Bridge.prices (h : Bridge n R x y) (l : 100≤i) : key y i=key x i := by
  rw [key,key,h.val _ (by omega),h.val _ (by omega)]

theorem Bridge.payload (h : Bridge n R x y) {task : FiveScan.Task Nat Nat (ParityPrice.Lex P) F}
    (p₀ : Payload x p R task) : Payload y p R task := by
  refine ⟨p₀.small,?_⟩
  intro i m
  obtain ⟨lo,hi⟩ := p₀.small i m
  obtain ⟨tag,id,height⟩ := p₀.read i m
  have room' : R≤room n R := Nat.le_add_right .. 
  exact ⟨(h.early lo (by omega)).trans tag,
    (h.early (by omega) (by omega)).trans id,(h.prices lo).trans height⟩

theorem Wired.market (h : Wired t D R a x y)
    (o : Order D a) (v : a.LiveState sc) (dir : a.Oriented)
    (b : Banks x D.u.n R (base t D) (task D a) trees) :
    Market a (base t D) D.u.n trees y := by
  constructor
  · intro row
    have origin := b.bank true row
    let T := top (start R D.u.n true row) D.u.n
    have eq : y.index (root row)=x.index (T-1) := by
      cases row
      · exact h.second
      exact h.first
    have bound : T≤room D.u.n R := by
      cases row <;> simp [T,start,top,room,physical] <;> omega
    have mem := origin.live.transport (c:=y.index)
      (fun i lo hi=>h.early lo (by change i<T-4 at hi;omega))
    refine ⟨PortZero.fromBank (sample:=reference o v) b dir v row,?_,?_⟩
    · rw [eq];exact ⟨_,_,mem⟩
    exact origin.ordered.imp_of_mem (by
      intro i j mi mj old
      rw [h.prices (origin.present mi).1,h.prices (origin.present mj).1];exact old)
  intro row
  apply Nat.le_trans (b.bank true row).height
  apply Nat.succ_le_succ
  apply FiveIndexCost.monotone
  apply Nat.le_trans (List.length_filter_le _ _)
  have s := ((reference o v).perm.trans o.all.symm).length_eq
  rw [List.length_range] at s
  change (orderedR D++orderedC D).length=span D.u at s
  change (orderedR D++orderedC D).length≤_
  rw [s]
  exact Nat.le_trans D.dim (Nat.le_mul_of_pos_right _ D.long)

theorem Bridge.account (g : Bridge D.u.n R x y) (wide : 128≤header t)
    (h : Plan t D R a x) (o : Order D a) (dir : a.Oriented)
    (data : Buffer t s D.N (width D.u.n) (directory t D.u.n) (tape x))
    (cells : ∀ i∈a.shelf.rows,∀ j∈a.shelf.cols, a.shelf.M i j=eval s i j) :
    Account t D.u R s a (base t D) y := by
  have f := g.protect (u:=D.u) wide
  have payload := g.payload h.payload
  refine ⟨wide,f.arena h.arena,f.buffer h.arena data,?_,?_,
    ⟨dir,fun i m=>(payload.small i (h.layout.symm.subset m)).1,
      fun i m=>(payload.read i (h.layout.symm.subset m)).1,
      fun i m=>(payload.read i (h.layout.symm.subset m)).2.1,
      fun i m=>(payload.read i (h.layout.symm.subset m)).2.2,fun i l j m=>(cells i l j m).symm⟩⟩
  · rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover D.u.n)
  intro i m
  exact Nat.lt_of_lt_of_le (List.mem_range.mp (o.all.symm.subset m)) D.dim

#print axioms Wired.market
#print axioms Bridge.account
end PortOrder
