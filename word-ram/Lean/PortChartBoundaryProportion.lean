import PortChartBoundaryAlign
/-! Among the inside columns reachable at equality, any outside row
is a scalar multiple of the tip.  Zeros as well as hits are compared. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (mk : k∈h.board.new) (ext : h.board.zones k (copies h.board side k)=false)
local notation "B" => h.board
local notation "D" => copies h.board side k
local notation "T" => copies h.board (!side) k
local notation "X₀" => shadow h.board side k
local notation "Y₀" => shadow h.board (!side) k
local notation "depth₀" => depth h.board.zones h.board.p h.board.cs

theorem directed (pkt : Packet b M v) (mi : i∈bank b side) (mj : j∈bank b (!side))
    (hit : panel b side i j≠0) : b.amount i j ≤ v i+v j := by
  cases side
  · have fe := pkt.fe j mj i mi hit
    rw [reflectSep b i j]
    grind only
  exact pkt.fe _ mi _ mj hit

include a pkt busy p mk ext

theorem columnRule (mi : i∈bank (B) side) (on : (B).zones k i=true)
    (cap : v i-depth₀ i ≤ v (D)-depth₀ (D))
    (mj : j∈bank (B) (!side)) (off : (B).zones k j=false)
    (pay : (B).amount (D) j=v (D)+v j)
    (hit : panel (B) side i j≠0) :
    ∀ z∈bank (B) (!side),(B).zones k z=false →
      panel (B) side i z=panel (B) side (X₀) z := by
  obtain ⟨x,o,r⟩:=originAt mi
  obtain ⟨y,d,c⟩:=originAt mj
  have e:=budDist a mk ext on off
  have f:=directed pkt mi mj hit
  exact align a pkt busy p mk ext r c on off hit (by grind only) (by grind only)

theorem proportional (mi : i∈bank (B) side) (on : (B).zones k i=true)
    (cap : v i-depth₀ i ≤ v (D)-depth₀ (D))
    (mj : j∈bank (B) (!side)) (off : (B).zones k j=false)
    (pay : (B).amount (D) j=v (D)+v j) :
    panel (B) side i j =
      (panel (B) side (X₀) j * (panel (B) side (X₀) (T))⁻¹) * panel (B) side i (T) := by
  have ⟨out,rate⟩:=mirror a pkt mk ext
  have s : Origin (B) (!side) (T) (Y₀) (some k):=.copy mk
  have cy : Origin (B) (!side) (Y₀) (Y₀) none:=.first (s.base a.annotation)
  have rx : Origin (B) side (D) (X₀) (some k):=.copy mk
  have cx : Origin (B) side (X₀) (X₀) none:=.first (rx.base a.annotation)
  have xx : (B).zones k (X₀)=true := by
    have := splitMasks a.annotation mk side
    grind only
  have same {z o₁ u₁} (r : Origin (B) side z u₁ o₁) (inside : (B).zones k z=true) :
      panel (B) side z (T)=panel (B) side z (Y₀) := by
    have r' : Origin (B) (!(!side)) z u₁ o₁ := by simpa only [Bool.not_not] using r
    rw [flipPanel (B) side z (T),tipClone a.annotation mk (headMark a mk ext) r' inside,
      ←flipPanel]
  obtain ⟨x,o,r⟩:=originAt mi
  have nz : panel (B) side (X₀) (T) ≠ 0 := by
    rw [flipPanel]
    have e:=pivotCell a.annotation mk (headMark a mk ext)
    simpa only [Bool.not_not] using e
  by_cases used : panel (B) side i j ≠ 0 ∨ panel (B) side i (Y₀) ≠ 0
  case neg =>
    rw [same r on]
    grind only
  have active : ∀ z∈bank (B) (!side),(B).zones k z=false →
      panel (B) side i z=panel (B) side (X₀) z := by
    rcases used with hit|hit
    · exact columnRule a pkt busy p mk ext mi on cap mj off pay hit
    · exact columnRule a pkt busy p mk ext mi on cap cy.banked out rate hit
  rw [active _ mj off,same r on,active _ cy.banked out,←same cx xx]
  have := Field.mul_inv_cancel nz
  grind only

#print axioms directed
#print axioms columnRule
#print axioms proportional
end PortChart.Exit.Boundary
