import PortChartSignedVault

/-! Each visit's full shear fee is separately visible on the real edit
log. DFS setup, including the empty-deck case, is paid by the one actual
subsequent outer clock. No cost-free lookup or second scan is used. -/
namespace PortChart.Exit.SignedSweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Frontline)
open PortRoster (Roster)
open PortScanArena (mark Arena)
open PortClip (Tags Live)
open PortRefresh (Plan)
open PortScrub (Sorted Surround Written)
open Sweeper (Pass Within Plays Cue deck order sweep Realized doneOnce)
open Sweeper.Driver (price)
open FiveStore (Store)
open BoardCalendar (History Log)
open PortCue (sweptBook)
open PortPivotBook (held)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {t : Table} {x y z : Ctrl F P} {R : Nat}
  {f g : Frontline F P} {w : Books P} {s e : Store F} {r : Roster}
  {V : PortPrefix.Book F P} {d : PortLedger.Record} {l : Log F P}
  {ds : List Cue} {xs : List Nat}

open PortPrefix (spent diff Extends sum_more)
open FiveScanCost (total)
open FiveBound (width)
open PortCue (packets donorList widthWords)
variable {W : PortPrefix.Book F P}

def calls (u : Input F P) (f : Frontline F P) :=
  packets (donorList (PortBill.physical u.n) f (deck f (order f))) (deck f (order f))

theorem outer (ext : Extends V W) (n : Nat)
    (step : V.log.outer.length<W.log.outer.length) :
    (spent n V).scan+PortBill.physical n≤(spent n W).scan := by
  have jobs : FiveBill.touches V.log.edits ≤ FiveBill.touches W.log.edits := sum_more _ ext.edits
  have out : total V.log.outer ≤ total W.log.outer := sum_more _ ext.outer
  have inn : total V.log.inner ≤ total W.log.inner := sum_more _ ext.inner
  have read := ext.reads.length_le
  have edit := ext.edits.length_le
  have i := ext.inner.length_le
  have count := Nat.mul_le_mul_left (PortBill.physical n)
    (show V.log.outer.length+V.log.inner.length+1≤W.log.outer.length+W.log.inner.length from by omega)
  rw [Nat.mul_succ] at count
  simp only [spent,PortPrefix.tab,PortBill.invoice,PortBill.visits]
  omega

variable (q : Receipt sc t u R x y r s e V f w)
include q

theorem Receipt.claims (h : Station sc u f w)
    (old : PortCue.ActiveClaims f.desk f.mark (V.log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty)) :
    PortCue.ActiveClaims (Sweeper.sweep f).desk (Sweeper.sweep f).mark
      ((sweptBook u f V).log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty) := by
  change PortCue.ActiveClaims _ _ ((V.log.edits++(calls u f).map (PortCue.opcode F)).foldl _ _)
  rw [List.foldl_append]
  exact (PortCue.activeAfter h (PortCue.allLegal q.plays) old).pass q.path

theorem Receipt.debit (h : Station sc u f w) :
    diff (spent u.n (sweptBook u f V)) (spent u.n V) =
      (⟨(deck f (order f)).length+2*(calls u f).length,0,0,0⟩ : PhaseMachine.Bill) := by
  have eq : widthWords (calls u f)=(deck f (order f)).length := (PortCue.groupedExact h q.plays).2.2.2
  rw [←eq]
  exact PortCue.debit V (calls u f)

theorem Receipt.meter (h : Station sc u f w) (ext : Extends (sweptBook u f V) W)
    (step : V.log.outer.length<W.log.outer.length) :
    PortBill.physical u.n+(deck f (order f)).length+2*(calls u f).length ≤
      (diff (spent u.n W) (spent u.n V)).scan := by
  have p := outer ext u.n step
  have d := congrArg PhaseMachine.Bill.scan (q.debit h)
  change (spent u.n (sweptBook u f V)).scan - (spent u.n V).scan =
    (deck f (order f)).length+2*(calls u f).length at d
  have hg : (spent u.n V).scan ≤ (spent u.n (sweptBook u f V)).scan := by
    have ext₁ := (PortCue.grows V (calls u f)).1
    have jobs : FiveBill.touches V.log.edits ≤ FiveBill.touches (sweptBook u f V).log.edits :=
      sum_more _ ext₁.edits
    have edit : V.log.edits.length ≤ (sweptBook u f V).log.edits.length := ext₁.edits.length_le
    simp only [spent,PortPrefix.tab,PortBill.invoice,PortBill.visits]
    change _ ≤ (_+V.log.queries.length+FiveBill.touches (sweptBook u f V).log.edits+
      (sweptBook u f V).log.edits.length+total V.log.outer+total V.log.inner+
      PortBill.physical u.n*(V.log.outer.length+V.log.inner.length)) - _
    omega
  simp only [diff]
  omega

theorem Receipt.funded (h : Station sc u f w) (ext : Extends (sweptBook u f V) W)
    (step : V.log.outer.length<W.log.outer.length) :
    fee t u.n f ≤ (StencilShearLoop.factor t+600)*
      ((diff (spent u.n W) (spent u.n V)).scan*FiveBound.width u.n) := by
  have a := q.meter h ext step
  have hn : 0<u.n := Nat.lt_of_lt_of_le q.plan.space.legal.1 q.plan.space.legal.2
  have large : 64≤PortBill.physical u.n := by unfold PortBill.physical;omega
  have z := Nat.le_mul_of_pos_right (diff (spent u.n W) (spent u.n V)).scan (FiveBound.width_pos hn)
  have op := Nat.mul_le_mul_left (StencilShearLoop.factor t)
    (Nat.mul_le_mul_right (FiveBound.width u.n) (show (deck f (order f)).length ≤
      (diff (spent u.n W) (spent u.n V)).scan from by omega))
  unfold fee price
  rw [Nat.add_mul,Nat.mul_left_comm (deck f (order f)).length]
  omega

#print axioms outer
#print axioms Receipt.claims
#print axioms Receipt.debit
#print axioms Receipt.meter
#print axioms Receipt.funded
end PortChart.Exit.SignedSweep
