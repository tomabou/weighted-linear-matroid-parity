import BoardFluxBridge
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

variable (d:Child h.ledger l k) (e:Child h.ledger n k) (me:n∈h.board.new)
local notation "D₁" => bud h.ledger n
local notation "T" => tip (W) k

include a mk e in
theorem centerRhs (v:Nat→Lex P) :
    Rhs (B) v k (D₁) (amt (B) v (D₁)) [D₁] (fun _=>1) := by
  intro i mi _
  obtain rfl:=List.mem_singleton.mp mi
  exact ⟨(central a mk e (a.visitedFee mk).1).trans ((grove a).tip _ mk),by rw [noSpan];grind only⟩

include a pkt mk busy p both prior guarded c e me
theorem centerTip (hit:Raw (B) N (D₁) (T))
    (fee:(B).amount (D₁) (T)=amt (B) v (D₁)+amt (B) v (T)) :
    Slice.Lead (A₀) (W) k j := by
  have kc:=(a.visitedFee mk).1
  have ec:=(childrenContact a kc).mpr e
  obtain ⟨i,mi,xi,edge,tie,_⟩:=restoreAfter a pkt guarded.ret both me (externalTip a mk e)
    (tipSpare a busy p mk _ me) hit fee
  have ix : (W).sets n i=true:=(maskAxis _ _ ((rackAxes (B)).symm.subset mi)).trans xi
  have mt:=(rackAxes (B)).subset (currentTip a mk)
  exact Classical.byContradiction (fun no=>a.noTip busy p both prior mk c no ec ix
    (guarded.stable mi mt edge tie))

include d
theorem centerBridge (ne:l≠n)
    (xo:(B).zones l x=true) (x₀:Untipped h x) (hit:Raw (B) N x (D₁))
    (fee:(B).amount x (D₁)=amt (B) v x+amt (B) v (D₁)) :
    Slice.Lead (A₀) (W) k j := by
  have kc:=(a.visitedFee mk).1
  have dc:=(childrenContact a kc).mpr d
  have ec:=(childrenContact a kc).mpr e
  have old : (B).zones l (D₁)=false := (central a mk e d.key).trans (externalTip a mk d)
  obtain ⟨i,mi,xi,edge,tie⟩:=shifted a pkt both guarded.ret d.key xo old x₀ hit fee
  have side : (B).amount (D₁) i=amt (B) v (D₁)+amt (B) v i :=
    by rw [reflectSep,tie,AddCommMonoid.add_comm]
  have ix : (W).sets l i=true:=(maskAxis _ _ ((rackAxes (B)).symm.subset mi)).trans xi
  have diff : i≠bud (W) n := by
    rintro eq
    rw [eq] at ix
    exact Bool.false_ne_true ((childFree a.vault ec _ dc).symm.trans ix)
  obtain ⟨z,mz,zi,final,cost,_⟩:=restoreAfter a pkt guarded.ret both me
    (beside a e d ne.symm xi) diff edge.swap side
  have iz : (W).sets n z=true:=(maskAxis _ _ ((rackAxes (B)).symm.subset mz)).trans zi
  exact Classical.byContradiction (fun no=>a.noBridge busy p both prior mk c no ec dc ne.symm iz ix
    (guarded.stable mz mi final cost))
#print axioms centerTip

end Boundary


#print axioms Boundary.centerBridge
end PortChart.Exit
