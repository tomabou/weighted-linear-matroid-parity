import WordRosterTurn
import WordGaugeFlow
import WordSalaryRevive
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

def moving (H : Harvest F P) (xs ys : List Nat) :=
  xs.filter (fun i=> !Carry.turns H i) ++ ys.filter (Carry.turns H)

theorem moving_eq (a : H.Contact sc u) (xs ys : List Nat)
    (r : xs⊆ends (graph u)) (s : ys⊆ends (graph u)) :
    moving H xs ys=ParityBare.swap xs ys H.walk := by
  unfold moving ParityBare.swap ParityBare.stay ParityBare.take
  congr 1 <;>apply List.filter_congr
  · intro i m
    simp [Carry.turns,a.selectedReal,r m]
  intro i m
  simp [Carry.turns,a.selectedReal,s m]

def inserted (H : Harvest F P) (u : Input F P) (side : Nat) :=
  (List.range H.ledger.cs.length).map (fun k=>span u+2*k+side)

def axesNext (H : Harvest F P) (u : Input F P) :=
  (moving H H.board.B H.board.N ++ inserted H u 0) ++
    (moving H H.board.N H.board.B ++ inserted H u 1)

theorem axis (c : Cursor sc u) : axes (Source.after c)=axesNext (contactAt c).x.harvest u := by
  let x:=(contactAt c).x
  let y:=Source.after c
  have r:=(Source.cycle c).1.restart
  have ok : Ready sc u y:=(Source.cycle c).2.2.2.2.1
  have a:=Compact.Indexed.station ok.state.mounted.st ok.state.even
  have v:=renew c
  have len : y.book.cs.length=x.harvest.ledger.cs.length:=
    (List.length_map _).trans (count r)
  have b : y.line.desk.shelf.B=x.harvest.board.B':=r.exactB
  have n : y.line.desk.shelf.N=x.harvest.board.N':=r.tour.realN
  have ls : y.book.ds=(List.range x.harvest.ledger.cs.length).map
      (fun k=>(span u+2*k,span u+2*k+1)):=by
    have ord : y.book.cs=List.range x.harvest.ledger.cs.length:=v.1.trans (by rw [len])
    rw [Books.ds,←ord]
    exact List.map_inj_left.mpr v.2
  have p:=r.contact.phase.base.armed.ready.table.part
  have br : x.harvest.board.B⊆ends (graph u):=fun i mi=>p.mem_iff.mpr (List.mem_append_left _ mi)
  have cr : x.harvest.board.N⊆ends (graph u):=fun i mi=>p.mem_iff.mpr (List.mem_append_right _ mi)
  change y.line.desk.shelf.axes=axesNext x.harvest u
  unfold axesNext Shelf.axes Shelf.rows Shelf.cols
  rw [b,n,a.layout.1,a.layout.2,ls,moving_eq r.contact _ _ br cr,moving_eq r.contact _ _ cr br]
  simp only [inserted,dr,dc,List.map_map,Function.comp_def]
  rfl

theorem oldKeys (r : H.Restart sc u routes) :
    (List.range H.ledger.cs.length).map (WordOrbit.Packed.old H)=touched H ++ stable H := by
  let w:=reserve H.board
  have ord : w.cs.map (Compact.cut w).put=List.range w.cs.length:=by
    rw [List.range_eq_range']
    exact Compact.Alias.ordered 0 (Compact.Indexed.station r.present.base r.present.even).keys
  rw [←count r,←partition r,←ord]
  exact (Compact.cut w).back _

#print axioms oldKeys
#print axioms axis

end Roster
end Salary
end WordRAM.Native.Low32

