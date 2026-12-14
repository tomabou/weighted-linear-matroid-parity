import BoardChronicleTicketBatch
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store)
open PortChart.Exit (Books)
open PortChart.Exit.Chronicle (dust AllSeats FullSeat AllChildren)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortController (grand)
open PortLedger (Record)
open PortBill (physical)
open PortPrefix (Book Extends size spent diff)
open PortPivotBook (held)
open TensorBlocks (Table)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u:Input F P} {w:Books P} {d e:Record} {M k N n i j a b c:Nat} {s:Store F}
  {V W:Book F P} {xs ys zs:List Ticket}


open PortChart.Exit (Station Cabinet)
open PortRoster (Roster)
open ForestLine.Executable (Frontline)
open Schur (parent gate)
open PortChart.Exit.Doorway (Counted)
open BoardWalk (Tiles)
variable {q:Tiles} {x y:Ctrl F P} {R S D p:Nat} {rows owners keys:List Nat}
  {t:Table} {X:Frontline F P} {rr:Roster} {sc:Scalars P}


/-- The post-reheader contact check is at a *different* cell and a
different row/column roster from the first probe after the pivot. -/
def checkCell (rr:Roster) (r p:Nat) : Ticket :=
  let cell:=Schur.target rr r p
  .field cell.1 cell.2

def closing (n:Nat) (V:Book F P) (rr:Roster) (r p:Nat) :=
  readBook n V [checkCell rr r p]

theorem closingQueries (u:Input F P) (V:Book F P) (s:Store F) (j:Nat)
    (keys:List Nat) (xs:List Ticket) (rr:Roster) (X:Frontline F P)
    (w:Books P) (k:Nat) (owners:List Nat) (rr':Roster) (r p:Nat) :
    (closing u.n (ledger u V s j keys xs rr X w k owners) rr' r p).log.queries =
      V.log.queries++(rail u keys xs rr X w k owners ++ [checkCell rr' r p]).map (Ticket.pack (physical u.n)) := by
  simp only [closing,readBook,ledgerQueries,List.map_append,List.append_assoc]

theorem closingReads (a:∀z∈xs,Ticket.valid (physical u.n) z)
    (h:(bit rr X w k).valid (physical u.n))
    {rr':Roster} {r p:Nat} (g:(checkCell rr' r p).valid (physical u.n)) :
    probes (physical u.n) ((rail u keys xs rr X w k owners++[checkCell rr' r p]).map (Ticket.pack (physical u.n)))=
      xs.filterMap Ticket.support ++ [Schur.target rr (parent X w k) (gate X w k),Schur.target rr' r p] := by
  have ok : ∀z∈rail u keys xs rr X w k owners++[checkCell rr' r p],Ticket.valid (physical u.n) z := by
    intro z m
    rcases List.mem_append.mp m with h₀|h₁
    · exact railValid a h _ h₀
    rw [List.mem_singleton.mp h₁];exact g
  rw [projection ok]
  simp only [rail,initialRail,List.filterMap_append,
    gridSilent Ticket.mask (fun _ _=>rfl),gridSilent Ticket.owner (fun _ _=>rfl),
    List.nil_append,List.append_assoc]
  rfl

theorem closingBudget {test:Nat→Bool}
    (leg:u.Legal) (p:Counted t s (physical u.n) S D R q rows x y xs)
    (low:q.units.length ≤ grand u)
    (used:dust e+q.units.length≤dust d)
    (mk:AllChildren w k d e) (cell:∀i∈w.cs,test i=true ↔ Child w i k)
    (sv:AllSeats u w k d e) (nd:owners.Nodup) (seats:∀i∈owners,FullSeat u w k i)
    (rr:Roster) (X:Frontline F P) :
    let m:=dust d-dust e
    let L:=w.cs.reverse.filter test
    dust e+m≤dust d ∧ (rail u L xs rr X w k owners).length+1≤42*physical u.n+10*m*physical u.n := by
  let L:=w.cs.reverse.filter test
  obtain ⟨pos,room⟩:=PortBill.dimensions leg.1 leg.2.1
  rw [←PortEpoch.dimension] at pos room
  have b:(grid Ticket.mask L (2*grand u)).length≤L.length*physical u.n := by
    rw [gridSize];exact Nat.mul_le_mul_left _ (by omega)
  have f:=combine (N:=physical u.n) used (mk test cell) (sv owners nd seats)
    (p.small leg low) b (Nat.le_of_eq (gridSize Ticket.owner owners (physical u.n)))
    (extra:=2) (by omega)
  simp only [gridSize,railCount,L] at f ⊢
  exact ⟨f.1,by omega⟩


#print axioms closingQueries
#print axioms closingReads
#print axioms closingBudget
end PortEpoch.Physical.Door
