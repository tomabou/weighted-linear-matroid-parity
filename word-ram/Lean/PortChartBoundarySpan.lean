import PortChartBoundaryProportion
/-! Both orientations of the installed panel.  No ordering or
non-overlap of the source rows of different copies is required. -/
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
  (mk : k∈h.board.new)
local notation "B" => h.board
local notation "D" => copies h.board side k
local notation "T" => copies h.board (!side) k
local notation "X₀" => shadow h.board side k
local notation "Y₀" => shadow h.board (!side) k
local notation "depth₀" => depth h.board.zones h.board.p h.board.cs

open ForestLine.CutShear
variable {R C V : List Nat} {m : Nat→Nat} {post : Nat→Lex P}
  (deck : TightTable (panel h.board side) A R C (bank h.board (!side)) V
     h.board.zones h.board.p h.board.cs v post m)
  (rows : R⊆bank h.board side)
  (my : y∈V)
  (keep : y∈bank h.board (!side) → v y=post y)
  (ad : h.board.zones k (copies h.board side k)=h.board.zones k y)
  (cost : h.board.amount (copies h.board (!side) k) y = -v (copies h.board (!side) k)+post y)

include a pkt busy p mk deck rows my keep ad cost


theorem span (mi : i∈R) (away : (B).zones k i≠(B).zones k y)
    (fee : (B).amount i y=v i+post y) :
    ∃ f:F,∀ z∈bank (B) (!side),(B).zones k z=(B).zones k y →
      (z=y ∨ z∈C ∧ A z y≠0) → panel (B) side i z=f*panel (B) side (D) z := by
  by_cases q₀ : (B).zones k y=false
  · have loc : (B).zones k y=false:=q₀
    have out : (B).zones k (D)=false := ad.trans loc
    rw [loc]
    have in₀ : (B).zones k i=true := by grind only
    have e:=budDist a mk out in₀ loc
    have t:=budDist a mk out (headMark a mk out) loc
    have ⟨plus,wage⟩:=armPrice a pkt mk out
    have level : v i-depth₀ i=v (D)-depth₀ (D) := by grind only
    by_cases good : ∃ z∈bank (B) (!side),(B).zones k z=false ∧
        (z=y ∨ z∈C ∧ A z y≠0) ∧ panel (B) side i z≠0
    · obtain ⟨z,mz,off,next,hit⟩:=good
      have amount : (B).amount i z=v i+v z := by
        rcases next with rfl|⟨m,live⟩
        · rw [fee,keep mz]
        exact (deck.visits mi my fee m live hit).1
      obtain ⟨x,o,r⟩:=originAt (rows mi)
      obtain ⟨j,d,c⟩:=originAt mz
      have all:=align a pkt busy p mk out r c in₀ off hit amount level
      refine ⟨1,?_⟩
      intro g mg og _
      obtain ⟨x₀,o₀,w₀⟩:=originAt mg
      rw [all _ mg og,budClone a.annotation mk out w₀ og]
      grind only
    refine ⟨0,?_⟩
    intro z mz oz next
    rw [show (0:F)*panel (B) side (D) z=0 by grind only]
    exact Classical.byContradiction (fun nz=>good ⟨_,mz,oz,next,nz⟩)
  have loc : (B).zones k y=true := by grind only
  rw [loc]
  have out : (B).zones k (T)=false := (opposite a.annotation mk (ad.trans loc)).1
  have outer : (B).zones k i=false := by grind only
  have e:=budDist a mk out loc outer
  rw [reflectSep (B) y i] at e
  have locFee : (B).amount (T) y=depth₀ y-depth₀ (T) :=
    ParityShieldPort.diff (budSub a mk out loc)
  have pay : (B).amount (T) i=v (T)+v i := by grind only
  refine ⟨panel (B) (!side) (Y₀) i * (panel (B) (!side) (Y₀) (D))⁻¹,?_⟩
  intro z mz oz next
  have cap : v z-depth₀ z ≤ v (T)-depth₀ (T) := by
    rcases next with rfl|⟨n,nz⟩
    · have eq:=keep mz
      grind only
    have upper : (B).amount z y ≤ -v z+post y := deck.next _ n _ my nz
    have tr : (B).amount (T) y ≤ (B).amount (T) z+(B).amount z y :=
      triangle (S:=(B).zones) deck.nonneg (T) z y
    have card : (B).amount (T) z=depth₀ z-depth₀ (T) :=
      ParityShieldPort.diff (budSub a mk out oz)
    grind only
  have ix : i∈bank (B) (!(!side)) := by simpa only [Bool.not_not] using rows mi
  have result:=proportional a pkt busy p mk out mz oz cap ix outer pay
  rw [flipPanel (B) side i z,flipPanel (B) side (D) z]
  simpa only [Bool.not_not] using result

#print axioms span
end PortChart.Exit.Boundary
