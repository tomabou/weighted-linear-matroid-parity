import PortCopyLedger
import PortWalkPath
/-! Number of copies and complete exchange size from actual occupancy.
The physical queue meter spends two labels per external creation. Visible
dummy rows and columns each list precisely the current cut ids. -/
namespace PortCopyLedger
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (run tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
open PortChart.Exit (Harvest Books)
open PortChart (Labels)
open PortWalkPath (Prepared)
open PortRoster (Roster)
open PortPivot (Bid)
open PortLedger (cuts)
open ForestLine.Executable (Proposal Shelf)
open BoardCalendar (Log)
open ParityLayout (dr dc)
variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {r : Roster} {h : Harvest F P} {sc : Scalars P} {S : Labels}
  {b : Bid} {q : Log F P} {xs : List Nat}

theorem axes (ok : h.Contact sc u) :
    h.front.desk.shelf.axes.length=PortController.span u+2*h.ledger.cs.length := by
  have part := ok.phase.base.armed.ready.table.part.length_eq
  rw [PortChart.Exit.graph,PortController.fullLabels u ok.phase.even,List.length_range] at part
  obtain ⟨r,c⟩:=ok.phase.base.escrow.layout
  rw [List.length_append] at part
  have rows:=congrArg List.length r
  have cols:=congrArg List.length c
  simp only [dr,dc,Books.ds,List.length_map] at rows cols
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append]
  omega

theorem copies (ok : h.Contact sc u)
    (input : Prepared t u b S v s x r q xs z) (desk : q.desk=h.front.desk)
    (none : z.inside=[]) (empty : cuts z.start=[]) :
    h.board.newGates.length≤(z.out.flatMap Outside.create).length := by
  have bound := input.meter.limit input.loaded.stock
  rw [desk,axes ok,names,empty,none,created,same none,List.flatMap_nil,List.length_nil] at bound
  have len := ok.annotation.all.length_eq
  rw [List.length_append] at len
  change _=h.ledger.cs.length at len
  rw [Proposal.newGates,ParityConnect.reserved,List.length_map]
  simp only [List.length_nil] at bound
  unfold lines PortController.span at bound
  omega

theorem workload (ok : h.Contact sc u)
    (input : Prepared t u b S v s x r q xs z) (desk : q.desk=h.front.desk)
    (none : z.inside=[]) (empty : cuts z.start=[]) :
    ((h.board.X++h.board.C)++(h.board.Y++h.board.T)).length ≤
       names (lines u.m u.n) (book z h.board.newGates.length) := by
  have scope := copies ok input desk none empty
  rw [(numbers none scope).2.2]
  have bound := input.meter.limit input.loaded.stock
  rw [desk] at bound
  have unique : (h.board.X++h.board.Y).Nodup := ok.exact.2.2.2.1
  have walk : h.walk.Perm (h.board.X++h.board.Y) := ok.exact.2.2.1
  have cut := ok.phase.base.escrow.transaction ok.phase.base.armed.ready.live ok.cards.openEdges
    ok.cards.ports ok.collision ok.distinct
  have sub : h.walk⊆h.front.desk.shelf.axes := by
    intro i m
    rcases List.mem_append.mp (cut.listed.subset m) with l|r
    · exact List.mem_append_left _ (h.front.desk.shelf.rowSub h.walk l)
    exact List.mem_append_right _ (h.front.desk.shelf.colSub h.walk r)
  have few := PortLedger.placed (xs:=h.board.X++h.board.Y) (ys:=h.front.desk.shelf.axes)
    ⟨unique,walk.symm.subset.trans sub⟩
  simp only [Proposal.C,Proposal.T,List.length_append,List.length_map] at few ⊢
  omega

#print axioms axes
#print axioms copies
#print axioms workload
end PortCopyLedger
