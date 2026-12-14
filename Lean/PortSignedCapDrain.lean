import PortSignedCapStep
import PortPriceSingle

/-! Every live price is physically shifted at a chosen cap event, and the
specific cut returned by scanning is the only cut that needs release.
The matrix/forest BR4 release program itself is separate. -/
namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books Network Ports Station Cabinet Mature Listed)
open PortChart.Exit.Station (forgetKey)
open ForestLine.Executable (Desk Frontline Shelf)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open ParityGuard (Closed)
open PortDeadlineMerge (key cell)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6600000
set_option maxRecDepth 7400

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
  {w : Books P} {s : Frontline F P} {n R : Nat} {slot : Nat→Nat}
  {δ : Lex P} {routes : Nat→List Nat}

theorem singleAfterRun (h : Station sc u s w) (even : u.m%2=0)
    (cab : Cabinet s w) (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (prev : Folios sc u s w routes) (stock : Listed s w)
    (pack : Pack x w s.desk s.mark n R slot) (safe : BankSafe x w s.desk n R slot)
    (date : w.cap s.desk s.mark=some (δ+δ))
    (first : δ+δ≤contactTime x) :
    ∃ y k,Runs sc u adjustAll x y (87*w.cs.length+29) ∧
      w.winner s.desk s.mark=some k ∧ Mature s w δ k ∧
      (forgetKey (w.tick s.desk s.mark δ) k).paidAll ∧
      (∀ j∈w.cs,key y (slot j)=(w.tick s.desk s.mark δ).q j) ∧
      (∀ j∈w.cs,key y (slot j)=0→j=k) ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k ∧
      y.field=x.field ∧ y.result=x.result := by
  have eq : beforeContact x w s.desk s.mark=true := by simp [beforeContact,takeBefore,date,first]
  have price' : if beforeContact x w s.desk s.mark then w.cap s.desk s.mark=some (δ+δ)
      else contactTime x=δ+δ := by simpa [eq] using date
  obtain ⟨y,run,keys,frame,pointer,f,r⟩ := adjustAllRun (sc:=sc) pack safe h.escrow.toNetwork h.ports price'
  obtain ⟨k,win,mature,paid,uniq⟩ := h.residualPrice even cab closed timed pos prev stock date
  exact ⟨y,k,run,win,mature,paid,keys,fun j mem z=>uniq j ((keys j mem).symm.trans z) mem,frame,(pointer k win).1,(pointer k win).2,f,r⟩

#print axioms singleAfterRun

theorem cutCount (h : Network u s.desk s.mark w) :
    2*w.cs.length≤s.desk.shelf.axes.length := by
  have r : s.desk.shelf.D.length=w.cs.length := by
    rw [h.layout.1]
    simp [Books.ds,ParityLayout.dr,ParityLayout.dc]
  have c : s.desk.shelf.E.length=w.cs.length := by
    rw [h.layout.2]
    simp [Books.ds,ParityLayout.dr,ParityLayout.dc]
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append,r,c]
  omega

theorem reduceFee (h : Network u s.desk s.mark w)
    (size : s.desk.shelf.axes.length≤n) :
    87*w.cs.length+29≤44*n+29 := by
  have r := cutCount h
  omega

#print axioms reduceFee
end PortSignedCap
