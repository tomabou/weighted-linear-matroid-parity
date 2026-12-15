import BoardPageOld
import PortChartBoundaryLocation
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
open ParityShieldPort (depth)
namespace Boundary
variable {b : Proposal F (Lex P)} {v : Nat→Lex P} {M : Nat→Nat→F}
  {side : Bool} {o : Option Nat}
  (a : h.Contact sc u) (pkt : Packet h.board M v)
  (z : Origin h.board side i x o)



omit [LT P] [Std.LawfulOrderLT P] in
theorem noSpan (b : Proposal F (Lex P)) (i : Nat) : b.amount i i=0 := by
  unfold Proposal.amount
  rw [ParityShieldPort.diff (fun _ _ e=>e)]
  grind only

include a
theorem endpoints (n : k∈h.board.new) :
    let b := h.board
    let x := src b k
    let y := b.matching x
    b.amount x y=b.a x+b.a y := by
  have mr : src h.board k∈h.sites := List.mem_append_left _ (srcR a.annotation n)
  have mc := a.oldMatch.maps _ mr
  exact (h.ledger.zonesSep (a:=h.front.desk) (a.onShelf mr) (a.onShelf mc)).trans
    (a.oldMatch.edge _ mr).2

theorem midSum (n : k∈h.board.new) (q : Bool) :
    let b := h.board
    let i := copies b q k
    let x := src b k
    let y := b.matching x
    b.amount i x + b.amount i y=b.a x+b.a y := by
  let b := h.board
  let x := src b k
  let y := b.matching x
  let p := b.active k
  have bridge : b.amount x y=b.a x+b.a y := endpoints a n
  have geom := ParityConnectGate.geom a.annotation.scan.lam (ports a.annotation n)
  have orient := ParityConnectGate.shape (ports a.annotation n)
  have pivot : p.mark x=true ∧ p.mark y=false := a.annotation.schedule.cross _ (current n)
  have reverse (i : Nat) : b.amount i x=b.amount x i := ParityTight.sep_symm _ _ _ _ _
  cases q
  · change b.amount p.row x + b.amount p.row y=b.a x+b.a y
    have e : b.amount x p.row + b.amount p.row y=b.amount x y+b.amount p.row p.row :=
      ParityGateGeo.left b.p geom orient p.mr pivot.2 pivot.1
    rw [reverse,e,noSpan,bridge]
    grind only
  change b.amount p.col x + b.amount p.col y=b.a x+b.a y
  have e : b.amount p.col y + b.amount x p.col=b.amount x y+b.amount p.col p.col :=
    ParityGateGeo.right b.p geom orient pivot.1 p.mc pivot.2
  rw [reverse,AddCommMonoid.add_comm,e,noSpan,bridge]
  grind only

include pkt
theorem copyFees (mk : k∈h.board.new) (q : Bool) :
    let b := h.board
    v (copies b q k)=b.amount (copies b q k) (shadow b (!q) k)-b.a (shadow b (!q) k) := by
  let b := h.board
  let p := b.active k
  let x := src b k
  have ann := a.annotation
  have gp : p∈b.newGates := current mk
  obtain ⟨r,c⟩ := ann.place (List.mem_append_right _ gp)
  obtain ⟨rt,cc⟩ := ann.plan.data.new _ gp
  have notRow : p.row∉b.src := ann.plan.labels.fresh _ rt
  have pre : p.col∈b.src := List.mem_append_right _ cc
  have post : p.row∈b.target := List.mem_append_left _ r
  have notCol : p.col∉b.target := ann.plan.post _ c
  obtain ⟨left,right⟩ := Reopen.Gauge.feesContact a mk
  cases q
  · have fee : moved b.src b.target v p.row=b.signed p.row :=
      pkt.final _ (List.mem_append_left _ r)
    rw [PortChart.Boundary.moved,col,ite_eq_left post,col,ite_eq_right notRow,left] at fee
    change v p.row=b.amount p.row x-b.a x
    change -v p.row=b.a x-b.amount p.row x at fee
    grind only
  have fee : moved b.src b.target v p.col=b.signed p.col :=
    pkt.final _ (List.mem_append_right _ c)
  rw [PortChart.Boundary.moved,col,ite_eq_right notCol,col,ite_eq_left pre,right] at fee
  change v p.col=b.amount p.col (b.matching x)-b.a (b.matching x)
  change -v p.col=b.a (b.matching x)-b.amount p.col (b.matching x) at fee
  grind only

include z
theorem basePay : v i + h.board.amount i x = h.board.a x := by
  cases z with
  | first m =>
    have old : i∈h.board.beforeRows++h.board.beforeCols := by
      cases side
      · exact List.mem_append_right _ m
      exact List.mem_append_left _ m
    rw [pkt.initial _ old,noSpan,AddCommMonoid.add_zero]
  | @copy k mk =>
    have fee := copyFees a pkt mk side
    have eq := midSum a mk side
    cases side <;> simp only [shadow,Bool.not_false,Bool.not_true,ite_true,
      Bool.false_eq_true,ite_false] at fee ⊢ <;> grind only

end Boundary


#print axioms Boundary.basePay
end PortChart.Exit
