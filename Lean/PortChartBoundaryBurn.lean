import PortChartBoundaryFire
import PortChartBoundaryCompensates
/-! Inter-child contacts. Selected old cells discharge via the inverse diagonal,
the rest via a two-sided test, allowing both parent-tip error terms. -/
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
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes

open Flow
variable {xs ys : List Nat} {α β γ : Nat→F}

variable (stable : Stable h.board M v)
  {n m₀ : Nat} {side₀ : Bool} {ξ η : Lex P}
  (quiet : Hushed h N v) (fees : Tight h.board.amount (amt h.board v) N)
local notation "TK" => tip (reserve h.board) k


include a pkt zero busy p both prior guarded mk c stable
theorem orientedChild (d₀:Child (W) l k) (e₀:Child (W) n k) (ne:l≠n)
    (xi:(W).sets l x=true) (yi:(W).sets n y=true)
    (xy: ((W).wires h.front.desk).edge x y)
    (mx:x∈(B).beforeRows) (my:y∈(B).beforeCols) (edge:(B).M x y≠0) :
    Slice.Lead (A₀) (R₀) k j := by
  apply Classical.byContradiction
  intro no
  have skip : x∈h.sites → (B).matching x ≠ y := by
    intro q eq
    have cost:=a.selectedBridge busy p both prior mk c no q d₀ e₀ ne xi (by rw [eq];exact yi)
    exact no (compensatesLead a pkt zero busy p both prior guarded mk c cost)
  obtain ⟨_,scene⟩:=Slice.scene a.phase.base (a.visitedFee mk).1 p
    ⟨a.cards.shape,a.cards.secure⟩ a.paid a.phase.even a.phase.free
  obtain ⟨jy,ny,lx,nx⟩:=scene.distinct d₀ e₀ ne xi yi xy
  have left: Beam h true l x:=⟨d₀.key,mx,xi,y,jy,ny,xy.1⟩
  have right: Beam h false n y:=⟨e₀.key,my,yi,x,lx,nx,(Slice.reverseEdge xy).1⟩
  rcases interiorMix a pkt p mk mx my d₀ e₀ ne xi yi xy edge skip with nz|⟨fee,nz⟩|⟨fee,nz⟩
  · exact no (rayBridgeLead a pkt zero busy p both prior mk c stable d₀ e₀ ne left right
      (wireCost a pkt xy) nz)
  · have rev : (B).amount y (TK)=v y+amt (B) v (TK) := by
      rw [reflectSep,fee,AddCommMonoid.add_comm]
    rw [mixSwap] at nz
    have sym : (fun i x=>reflected (B) M x i) = reflected (B) M:=
      funext (fun _=>funext (fun _=>reflection _ _ _ _))
    rw [sym] at nz
    exact no (rayTipLead a pkt zero busy p both prior mk c stable e₀ right rev nz)
  exact no (rayTipLead a pkt zero busy p both prior mk c stable d₀ left fee nz)

theorem childrenLead (d₀:Child (W) l k) (e₀:Child (W) n k) (ne:l≠n)
    (xi:(W).sets l x=true) (yi:(W).sets n y=true)
    (xy: ((W).wires h.front.desk).edge x y) :
    Slice.Lead (A₀) (R₀) k j := by
  rcases partitionEdge a xy.1 with ⟨mx,my,q⟩|⟨my,mx,q⟩
  · exact orientedChild a pkt zero busy p both prior guarded mk c stable d₀ e₀ ne xi yi xy mx my q
  exact orientedChild a pkt zero busy p both prior guarded mk c stable e₀ d₀
    (Ne.symm ne) yi xi (Slice.reverseEdge xy) my mx q

theorem paidSpike (d₀:Child (W) l k) (on:(W).sets l x=true)
    (hit: ((W).wires h.front.desk).edge x (tip (W) k)) (z:Spike h M v k l x) :
    Slice.Lead (A₀) (R₀) k j := by
  rcases z with comp|⟨n,e₀,me,ne,raw|⟨s₀,mx,fee,nz⟩⟩
  · exact compensatesLead a pkt zero busy p both prior guarded mk c comp
  · have keep:=guarded.kept raw.1 raw.2 (fun i mi=>⟨central a mk e₀ (a.visitedFee mi).1,
        siteSpare a (a.newBud me) i mi,tipSpare a busy p mk i mi⟩)
    exact centerTip a pkt mk busy p both prior guarded c e₀ me keep raw.2
  · have off : (W).sets l (tip (W) k)=false :=
      ((W).oldZone (a:=h.front.desk) (a.onShelf (a.newTip mk)) l).symm.trans
        ((color a mk e₀ d₀.key).symm.trans ((central a mk e₀ d₀.key).trans (externalTip a mk d₀)))
    have notBud : tip (W) k≠bud (W) l:= by
      intro eq
      have old : Slice.Mark (W) l (tip (W) k) := by rw [eq];exact Slice.outer
      exact d₀.ne (Slice.oneMark a.phase.base d₀.key (a.visitedFee mk).1 old Slice.innerTip)
    have beam : Beam h s₀ l x:=⟨d₀.key,mx,on,_,off,notBud,hit.1⟩
    exact rayCenterLead a pkt zero busy p both prior mk c stable d₀ e₀ me ne beam fee nz

#print axioms orientedChild
#print axioms childrenLead
#print axioms paidSpike
end PortChart.Exit.Boundary
