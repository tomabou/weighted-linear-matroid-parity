import BoardChronicleStatic
import BoardEpochFirst
namespace PortEpoch
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable PortChart PortChart.Exit
open PortChart.Exit.Reopen PortChart.Exit.Reopen.Gauge PortChart.Exit.Reopen.Gauge.Mixed
open PortAtlas (Cycle)
open PortChart.Exit.Sweeper (Pass Clear sweep order)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D : Job F P} {s z : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {b c : Cycle F P}
  {i j k t r : Nat}

open PortChart.Exit.Chronicle
open PortController (grand)

theorem dimension (u:Input F P) : grand u=PortBill.lines u.m u.n := by
  unfold grand PortBill.lines ParityPriceDigits.count
  change u.g+u.m/2+u.m=(2*u.g+3*u.m)/2
  omega

theorem room (h:carried D.u w) (nd:w.cs.Nodup) :
    w.cs.length≤2*PortBill.lines D.u.m D.u.n := by
  obtain ⟨f,label,p,v⟩:=h
  rw [←dimension]
  exact p.bound v nd

theorem pushed (h:carried D.u w) (phase:OpenPhase D.sc D.u s w) (clear:Clear s)
    (cab:Cabinet s w) (hit:s.desk.meet=some (i,j)) (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fresh:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t r)) :
    carried D.u (w.fuse s i j t r) := by
  obtain ⟨f,label,p,v⟩:=h
  have proof:=phase.base.armed.ready.live
  obtain ⟨d,stem⟩:=phase.base.plain.indexed proof hit same
  have use:=(clear.structural phase hit same).1
  have issue:=liveIssue p phase.base cab phase.even (proof.forkRead hit same) stem fresh use
  let x:=grand D.u+Desk.spare (PortLedger.cuts f)
  have large : grand D.u ≤ x := Nat.le_add_right _ _
  have ne : x∉PortLedger.cuts f := by
    intro m
    have lt:=Desk.spareGt m
    exact Nat.not_lt_of_ge (Nat.le_add_left _ _) lt
  unfold Books.fuse
  dsimp only
  rw [use]
  exact ⟨_,_,issue.root p large ne,(issue.unlocked p).sound v x⟩

structure Tied (D:Job F P) (b:Cycle F P) : Prop where
  chart : Complete D b
  forest : carried D.u b.purse

theorem Tied.advance (h:Tied D b) (phase:OpenPhase D.sc D.u b.line b.purse)
    {δ:Lex P} (nn:0≤δ) : Tied D (b.advance δ) :=
  ⟨h.chart.advance phase nn,h.forest.fix rfl (fun _ _=>rfl)⟩

theorem Tied.awake (h:Tied D b) (phase:OpenPhase D.sc D.u b.line b.purse)
    (dis:b.desk.discover=some (i,j)) : Tied D (b.wake i j) :=
  ⟨h.chart.awake phase dis,h.forest⟩

theorem Tied.physical (h:Tied D b) (phase:OpenPhase D.sc D.u b.line b.purse)
    (clear:Clear b.line) (hit:b.desk.meet=some (i,j)) (same:b.desk.ancestorAt i=b.desk.ancestorAt j)
    (fresh:b.desk.shelf.Fresh (b.desk.tag (b.desk.indexedFork i j) t r))
    (line:c.line=sweep (b.line.fuseAt i j t r)) (purse:c.purse=b.purse.fuse b.line i j t r) :
    Tied D c := by
  obtain ⟨routes,storage,p⟩:=h.chart
  constructor
  · unfold Complete;rw [line,purse]
    exact ⟨_,_,p.fold phase clear hit same fresh⟩
  rw [purse]
  exact pushed h.forest phase clear p.cab hit same fresh

#print axioms Tied.physical
end PortEpoch
