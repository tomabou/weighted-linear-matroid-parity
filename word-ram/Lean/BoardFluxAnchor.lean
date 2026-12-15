import BoardFluxAvailable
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

open PortPivot Flow
local notation "B" => h.board
local notation "W" => reserve h.board
local notation "T₀" => tip h.ledger k
local notation "D₀" => bud h.ledger k
variable {N : Nat→Nat→F} {g : Tray F} {r : Nat}
  (zero : Zero h.board v)
  (mk : k∈h.board.new) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)

variable {xs ys : List Nat} {α β : Nat→F} {ξ η : Lex P} {n f : Nat}


variable (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (c : Child (reserve h.board) j k)
local notation "A₀" => h.restarted u routes
open Harvest.Contact
open Slice
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable (no : ¬Slice.Lead (h.restarted u routes) (reserve h.board) k j)
  (adm:(reserve h.board).stalk j∈nextRoutes h routes k)
  (d:Child h.ledger l k) (on:h.ledger.sets l x=true)
  (hit:(h.ledger.wires h.front.desk).edge x (tip h.ledger k))
local notation "T₁" => tip (reserve h.board) k
local notation "B₁" => bud h.ledger n

include a mk p both prior d on hit
theorem anchorOnly (m:h.ledger.sets k y=true) (o:h.ledger.sets l y=false)
    (xy:(h.ledger.wires h.front.desk).edge x y) : y=T₀ := by
  obtain ⟨_,Z⟩ := a.originalZone p both prior mk
  obtain ⟨disc,A⟩ := scene a.phase.base (a.visitedFee mk).1 p
    ⟨a.cards.shape,a.cards.secure⟩ a.paid a.phase.even a.phase.free
  apply Classical.byContradiction
  intro nt
  have raw := A.rawOther d on m o xy nt
  have q := A.heightSum d on m o xy
  have r := A.heightSum d on (A.docket.both A.slot).1 (Z.safe d) hit
  have eq : H h.ledger y=Reopen.Gauge.start h.ledger k := by
    rw [←A.docket.fromTip A.slot];grind only
  obtain ⟨i,b,f,_,t,pay⟩ := A.wheel.address _ raw
  have nil (L:List Nat) : ParityRoute.code (fun _=>0) L=0 := by
    induction L with
    | nil => rfl
    | cons j js ih => rw [ParityRoute.code,ih];rfl
  have empty : Enc sc (0:Lex P)
      (ParityRoute.code (fun _=>0) (List.range (grand u))) := by
    rw [Enc,nil,IntModule.zero_zsmul]
    change (0:P)+0=0
    grind only
  have all := A.beam.chart.read (t.span A.beam.chart) (fun _=>Or.inl rfl)
    t.silent (fun _ _=>rfl) pay empty (by rw [eq];change (_:P)-_=0;grind only)
  obtain ⟨i,_,nz⟩:=t.live A.beam.chart.rule
  exact nz (congrFun all i)

theorem anchorOther (r:Child h.ledger n k) (ne:l≠n)
    (hb:(h.ledger.wires h.front.desk).edge T₀ (bud h.ledger l)) : False := by
  obtain ⟨_,Z⟩ := a.originalZone p both prior mk
  obtain ⟨disc,A⟩ := scene a.phase.base (a.visitedFee mk).1 p
    ⟨a.cards.shape,a.cards.secure⟩ a.paid a.phase.even a.phase.free
  have live := (A.stock l d.key).2 _ on
    ⟨T₀,by simp [cabin,Z.safe d,Reopen.Gauge.separate A.vault A.slot d.key],hit.1⟩
  obtain ⟨f,t,pf⟩:=A.beam.markedAt A.docket A.slot A.even d (A.stock _ d.key).1 live
  obtain ⟨use,_,charge⟩:=A.beam.marked _ d
  obtain ⟨g,z,pg⟩:=A.beam.back A.docket A.slot use charge (A.docket.childDepth A.slot d)
  have rev:=reverseEdge hit
  have e:Pivot h.front.desk.shelf h.ledger k x:=⟨A.slot,d.below _ on,rev.1,rev.2⟩
  have ib:= (shell A.base A.cab).inside d.key A.slot d.ne d.below (cabin_iff.mpr (.inr rfl))
  have u₁:Pivot h.front.desk.shelf h.ledger k (h.ledger.stalk l):=⟨A.slot,ib,hb.1,hb.2⟩
  have eq: H h.ledger x-Reopen.Gauge.start h.ledger k=
      H h.ledger (h.ledger.stalk l)-Reopen.Gauge.start h.ledger k:=by
    rw [A.docket.full e,A.docket.full u₁]
  have same:=A.beam.chart.read (t.span A.beam.chart) (z.span A.beam.chart)
    t.silent z.silent pf pg (by rw [eq];rfl)
  apply A.beam.chart.rule.opposite use (A.beam.marked _ r).1
    (show 2*l+1≠2*n+1 by omega) true
  intro i slot
  exact ((t.agree (j:=2*n+1) (by omega)) i slot).symm.trans
    ((congrFun same i).trans ((z.agree (j:=2*n+1) (by omega)) i slot))

end Boundary


#print axioms Boundary.anchorOther
end PortChart.Exit
