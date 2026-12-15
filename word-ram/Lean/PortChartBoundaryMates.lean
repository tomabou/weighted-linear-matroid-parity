import PortChartBoundaryColor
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
  (zero : Zero h.board v) (mk : k∈h.board.new)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat}
variable (one : Only (h.board.installed h.board.matching)
  (h.board.X++h.board.C) (h.board.Y++h.board.T) m)

theorem firstCell (ann : Annotated b G) (mk : k∈b.new) (e : b.zones k (copies b side k)=true) :
    copies b side k=tip (reserve b) k := by
  have axis:=ann.twinIn (ports ann mk).mem
  have sharp : (reserve b).sets k (twin b k).1=b.zones k (copies b false k) :=
    maskAxis b k axis.1
  rw [tip]
  change _=if (reserve b).sets k (twin b k).1 then (twin b k).1 else (twin b k).2
  rw [sharp]
  cases side
  · rw [ite_eq_left e]; rfl
  rw [ite_eq_right (fun q=>foldSide ann mk true (e.trans q.symm))]
  rfl

include a pkt zero one mk
theorem budProjection (d : Child (W) j k) (e : Child (W) l k) (mj : j∈(B).new)
    (chosen : (B).matching (bud (W) j)=bud (W) l) :
    m (bud (W) j)=bud (W) l := by
  have site : bud (W) j∈h.sites:=a.newBud mj
  rcases projectedPair a.annotation one.1 site with q|⟨n,mn,s₀,hit,cast⟩
  · exact q.trans chosen
  have nc:=(a.visitedFee mn).1
  have z:=alignedPair a pkt zero one site n nc
  have idn := (color a mk d nc).trans (color a mk e nc).symm
  rw [chosen] at cast
  rw [hit] at z
  exact (splitMasks a.annotation mn s₀ (z.symm.trans (idn.trans (congrArg ((B).zones n) cast)))).elim

theorem terminalProjection (d : Child (W) j k) (cx : h.crossSite k (bud (W) j)) :
    m (bud (W) j)=tip (reserve (B)) k := by
  have site : bud (W) j∈h.sites:=cx.1
  have old : (B).zones k ((B).matching (bud (W) j))=false :=
    ((W).oldZone (a:=h.front.desk) (a.onShelf (a.oldMatch.maps _ site)) k).trans cx.2.2
  have kc:=(a.visitedFee mk).1
  have he : (B).zones k (m (bud (W) j))=true :=
    (alignedPair a pkt zero one site k kc).symm.trans
      (((W).oldZone (a:=h.front.desk) (a.onShelf site) k).trans cx.2.1)
  rcases projectedPair a.annotation one.1 site with q|⟨n,mn,s₀,hit,cast⟩
  · rw [q,old] at he;contradiction
  rw [hit] at he ⊢
  by_cases eq:n=k
  · subst n
    exact firstCell a.annotation mk he
  have sub:=below a.annotation kc mn eq he
  have nc:=(a.visitedFee mn).1
  have same : (B).zones n (T₀)=(B).zones n (D₀) := by
    have z:=Docket.originalContact a
    have e₀:=(W).oldZone (a:=h.front.desk) (a.onShelf (a.newTip mk)) n
    have e₁:=(W).oldZone (a:=h.front.desk) (a.onShelf (a.newBud mk)) n
    exact e₀.trans (Eq.trans (Classical.byContradiction
      (fun p=>eq ((z.door kc nc).mp (Ne.symm p)))) e₁.symm)
  have outside : (B).zones n (D₀)=false := Bool.eq_false_iff.mpr
    (fun t=>Bool.false_ne_true ((oldEnds a mk).2.symm.trans (sub _ t)))
  have z:=alignedPair a pkt zero one site n nc
  rw [hit] at z
  have off : (B).zones n (copies (B) s₀ n)=false :=
    z.symm.trans ((color a mk d nc).trans (same.trans outside))
  have off' : (B).zones n (shadow (B) s₀ n)=false := by
    rw [←cast]
    exact Bool.eq_false_iff.mpr (fun t=>Bool.false_ne_true (old.symm.trans (sub _ t)))
  exact (splitMasks a.annotation mn s₀ (off.trans off'.symm)).elim

#print axioms firstCell
#print axioms budProjection
#print axioms terminalProjection
end PortChart.Exit.Boundary
