import PortEpochAwakeMeet
import BoardChronicleAwakeReserve
import BoardChronicleTied
import BoardChronicleEdit
import PortCueClaims
import PortChartGaugeRiseGrow
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk Frontline)
open TensorBlocks (Table)
open PortPivot (Bid)
open PortPrefix (Book)
open PortController (grand)
open PortGauge.Reroll (control)
open BoardCalendar (Sample Log)
open PortLedger (cuts Record created)
open PortFreshPairs (demand)
open PortEpoch.Physical.Reader.Clean.Dawn (Ticket)
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V W : Book F P} {t : Table} {x y : Ctrl F P}
  {g : Awake t sc u V x} {E : Record} {label : Nat→Nat} {pts : List (Sample F P)}
  {l : Log F P} {xs : List Nat} {i j k n m : Nat}

/-- The count records births, including retired names. -/
def emitted (E : Record) := (cuts E.start).length+demand E

def AdvanceBy : Nat → List Nat → Prop
  | _, [] => True
  | a, i::is => i≤a ∧ AdvanceBy (a+1) is

structure Range (u : Input F P) (desk : Desk F P) (w : Books P)
    (E : Record) (xs : List Nat) : Prop where
  axis : ∀i∈desk.shelf.axes,i<2*(grand u+emitted E)
  keys : ∀k∈w.cs,k<emitted E
  queue : AdvanceBy (grand u+emitted E) xs

structure Resources (g : Awake t sc u V x) (E : Record)
    (label : Nat→Nat) (pts : List (Sample F P)) (l : Log F P) (xs : List Nat) : Prop where
  paid : AwakeBooked g E label pts l
  stock : PortFreshBank.Loaded t u E l x xs
  zero : PortClipVacant.Zero (FiveStore.eval g.s) xs
  slotted : PortGauge.Trim.Yard.Files.Repair.Rise.Slotted u.n g.X.book g.num
  present : Sweeper.Present g.X.line.desk g.s
  claims : PortCue.ActiveClaims g.X.line.desk g.X.line.mark
    (V.log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty)
  area : control t u.n+17≤g.R
  empty : x.result=[]
  cold : PortEpoch.Physical.Reader.Clean.Available t u g.R x g.X.book
  limit : Range u g.X.line.desk g.X.book E xs

theorem emitted_le {s : Frontline F P} {w : Books P}
    (p : Chronicle.Active u s w E label) : emitted E≤4*grand u := by
  have h:=PortLedger.forest_bound p.hist.valid.initial
  have q:=p.ceiling
  unfold Chronicle.issuances at q
  simp only [emitted,demand,created,Record.localEvents,p.hist.external]
  change (cuts E.start).length+((E.out.flatMap PortLedger.Outside.create).length+0+0)≤4*grand u
  omega

theorem boundSpare {ys : List Nat} (a : ∀i∈ys,i<n) : Desk.spare ys≤n := by
  induction ys with
  | nil => simp [Desk.spare]
  | cons i ys ih =>
    rw [Desk.spare]
    exact Nat.max_le.mpr ⟨a i List.mem_cons_self,ih (fun j m=>a j (List.mem_cons_of_mem _ m))⟩

theorem Resources.valid (p : Resources g E label pts l xs) (legal : u.Legal)
    (r : k∈g.X.book.cs) : k+g.X.line.desk.vacant<physical u.n/2 := by
  have a:=boundSpare p.limit.axis
  have b:=p.limit.keys k r
  have c:=emitted_le p.paid.active
  have d:=PortBill.dimensions legal.1 legal.2.1
  rw [←PortEpoch.dimension u] at d
  unfold Desk.vacant
  omega

theorem Resources.ticket (p : Resources g E label pts l xs) (legal : u.Legal)
    (hit : g.X.line.desk.meet=some (i,j))
    (diff : g.X.line.desk.ancestorAt i≠g.X.line.desk.ancestorAt j)
    (pair : (x.index 106,x.index 107)=(i,j)) : Ticket g i j E label :=
  ⟨p.paid.active,hit,diff,pair,p.empty,p.cold,fun _ m=>p.valid legal m,p.area⟩

#print axioms emitted_le
#print axioms Resources.ticket
end PortEpoch.Later
