import BoardFluxUnmask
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

include a
theorem beside (d:Child h.ledger l k) (e:Child h.ledger n k) (ne:l≠n)
    (on:(B).zones n y=true) : (B).zones l y=false := by
  exact Bool.eq_false_iff.mpr (fun v=>ne (d.unique a.cards.shape.lam e (i:=h.ledger.copied h.front.desk.vacant y) v on))

include pkt mk busy p both prior guarded c
theorem bridged (d:Child h.ledger l k) (e:Child h.ledger n k) (ne:l≠n)
    (xo:(B).zones l x=true) (yo:(B).zones n y=true)
    (x₀:Untipped h x) (y₀:Untipped h y)
    (hit:Raw (B) N x y)
    (fee:(B).amount x y=amt (B) v x+amt (B) v y) :
    Slice.Lead (A₀) (W) k j := by
  have kc:=(a.visitedFee mk).1
  have dc:=(childrenContact a kc).mpr d
  have ec:=(childrenContact a kc).mpr e
  obtain ⟨i,mi,xi,edge,tie⟩:=shifted a pkt both guarded.ret d.key xo (beside a d e ne yo) x₀ hit fee
  have side : (B).amount y i=amt (B) v y+amt (B) v i :=
    by rw [reflectSep,tie,AddCommMonoid.add_comm]
  obtain ⟨z,mz,zi,final,cost⟩:=shifted a pkt both guarded.ret e.key yo (beside a e d ne.symm xi)
    y₀ edge.swap side
  have ix : (W).sets l i=true:=(maskAxis _ _ ((rackAxes (B)).symm.subset mi)).trans xi
  have iz : (W).sets n z=true:=(maskAxis _ _ ((rackAxes (B)).symm.subset mz)).trans zi
  exact Classical.byContradiction (fun no=>a.noBridge busy p both prior mk c no ec dc ne.symm iz ix
    (guarded.stable mz mi final cost))

theorem tipped (d:Child h.ledger l k) (xo:(B).zones l x=true) (x₀:Untipped h x)
    (hit:Raw (B) N x (tip (W) k))
    (fee:(B).amount x (tip (W) k)=amt (B) v x+amt (B) v (tip (W) k)) :
    Slice.Lead (A₀) (W) k j := by
  have kc:=(a.visitedFee mk).1
  have dc:=(childrenContact a kc).mpr d
  obtain ⟨i,mi,xi,edge,tie⟩:=shifted a pkt both guarded.ret d.key xo (externalTip a mk d) x₀ hit fee
  have ix : (W).sets l i=true:=(maskAxis _ _ ((rackAxes (B)).symm.subset mi)).trans xi
  have mt:=(rackAxes (B)).subset (currentTip a mk)
  exact Classical.byContradiction (fun no=>a.noTip busy p both prior mk c no dc ix
    (guarded.stable mi mt edge tie))
#print axioms bridged

end Boundary


#print axioms Boundary.tipped
end PortChart.Exit
