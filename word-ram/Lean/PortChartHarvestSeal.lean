import PortChartHarvestGates
import PortChartRealWeight

/-! Actual post-augmentation normalized dual and terminal criterion. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

open ForestLine.Executable (Proposal)
open TensorBlocks (Table)
variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P}
variable {T : Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}

omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Sound.keepReal (a : h.Sound sc u s w) (m : k∈h.board.cs)
    (e : Nat × Nat) (he : e∈graph u) :
    h.board.zones k e.1 = h.board.zones k e.2 := by
  have part := a.phase.base.armed.ready.table.part
  have both := bothEnds he
  have l := Desk.realAxis (a:=h.front.desk) (part.subset both.1)
  have r := Desk.realAxis (a:=h.front.desk) (part.subset both.2)
  exact (h.ledger.oldZone l k).trans
    ((a.phase.base.escrow.real k m e he).trans (h.ledger.oldZone r k).symm)

/-- All four books on the computed output, with no fresh post-state assumption:
normalized basis and chart, complementary pair costs, odd positive cuts including
new gates, and signed entry inequalities. -/
theorem Harvest.Sound.seal (a : h.Sound sc u s w) :
    let b := h.board
    Feasible sc u b.B' b.N' b.dummyRows b.dummyCols b.table b.fit b.zones b.p b.cs b.signed := by
  let cap := a.capital
  let key := a.annotation
  refine ⟨⟨a.part,cap.basis,cap.rep,HarvestProof.distinct key,key.fits.2.2⟩,
    ⟨a.df1,fun _ m _=>a.keepReal m,?_,HarvestProof.paid key cap⟩,
    a.phase.base.escrow.ledger.nonneg,cap.df2⟩
  exact fun _ m _=>HarvestProof.odd key a.part m (a.keepReal m)

def Harvest.Sound.certificate (a : h.Sound sc u s w)
    (done : defect h.board.B' (graph u)=0) :
    TerminalOddCertificate.Proof (normalized u) u.rows (graph u)
      (tagged sc u) (chosen u h.board.B') Nat :=
  witness a.phase.even a.seal.shelf a.seal.charges a.seal.nn a.seal.bound done

def Harvest.result (h : Harvest F P) (sc : Scalars P) (u : Input F P) :=
  ParityPenalty.decode u.G (extra u) u.w (penalty u sc) (chosen u h.board.B')

theorem Harvest.Sound.correct (a : h.Sound sc u s w)
    (done : defect h.board.B' (graph u)=0) :
    u.right (h.result sc u) :=
  SinglePortStart.finish u sc a.phase.even (PortPivot.shear_minimum (aligned a.phase.even)
    (forgetPrice sc (TerminalOddCertificate.minimum (a.certificate done))))

theorem fourth (boot : PortWeighted.Started T program D y₀) (rank : D.u.m = 4) :
    defect (readHarvest T D.u D.sc y₀).board.B' (graph D.u)=0 := by
  have eq := (secondExposure boot).2.1
  exact Nat.add_right_cancel (eq.trans rank)

theorem rankFour (boot : PortWeighted.Started T program D y₀) (rank : D.u.m = 4) :
    D.u.right ((readHarvest T D.u D.sc y₀).result D.sc D.u) :=
  (readSound boot).correct (fourth boot rank)

#print axioms Harvest.Sound.seal
#print axioms Harvest.Sound.correct
#print axioms rankFour
end Exit
end PortChart

