import BoardChronicleStamp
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

def initialRail (u:Input F P) (keys:List Nat) (xs:List Ticket) :=
  grid Ticket.mask keys (2*grand u)++xs

def rail (u:Input F P) (keys:List Nat) (xs:List Ticket) (rr:Roster) (X:Frontline F P)
    (w:Books P) (k:Nat) (owners:List Nat) :=
  initialRail u keys xs ++ [bit rr X w k] ++ grid Ticket.owner owners (physical u.n)

def ledger (u:Input F P) (V:Book F P) (s:Store F) (j:Nat)
    (keys:List Nat) (xs:List Ticket) (rr:Roster) (X:Frontline F P)
    (w:Books P) (k:Nat) (owners:List Nat) :=
  let pos:=readBook u.n V (initialRail u keys xs)
  readBook u.n (stamped u.n pos s j rr X w k) (grid Ticket.owner owners (physical u.n))



theorem railCount (u:Input F P) (keys:List Nat) (xs:List Ticket) (rr:Roster) (X:Frontline F P)
    (w:Books P) (k:Nat) (owners:List Nat) :
    (rail u keys xs rr X w k owners).length=keys.length*(2*grand u)+xs.length+1+owners.length*physical u.n := by
  simp only [rail,initialRail,List.length_append,List.length_cons,List.length_nil,gridSize]

theorem railValid (p:∀z∈xs,Ticket.valid (physical u.n) z) (h:(bit rr X w k).valid (physical u.n)) :
    ∀z∈(rail u keys xs rr X w k owners),Ticket.valid (physical u.n) z := by
  intro z m
  rcases List.mem_append.mp m with a|b
  · rcases List.mem_append.mp a with a|a
    · rcases List.mem_append.mp a with a|a
      · exact gridValid (M:=physical u.n) Ticket.mask (fun _ _=>trivial) _ _ z a
      exact p z a
    rw [List.mem_singleton.mp a];exact h
  exact gridValid (M:=physical u.n) Ticket.owner (fun _ _=>trivial) _ _ z b

theorem railReads (p:∀z∈xs,Ticket.valid (physical u.n) z) (h:(bit rr X w k).valid (physical u.n)) :
    probes (physical u.n) ((rail u keys xs rr X w k owners).map (Ticket.pack (physical u.n)))=
      xs.filterMap Ticket.support ++ [Schur.target rr (parent X w k) (gate X w k)] := by
  rw [projection (railValid p h)]
  simp only [rail,initialRail,List.filterMap_append,
    gridSilent Ticket.mask (fun _ _=>rfl),gridSilent Ticket.owner (fun _ _=>rfl),
    List.append_nil,List.nil_append]
  rfl

theorem ledgerQueries (u:Input F P) (V:Book F P) (s:Store F) (j:Nat)
    (keys:List Nat) (xs:List Ticket) (rr:Roster) (X:Frontline F P)
    (w:Books P) (k:Nat) (owners:List Nat) :
    (ledger u V s j keys xs rr X w k owners).log.queries =
      V.log.queries++(rail u keys xs rr X w k owners).map (Ticket.pack (physical u.n)) := by
  simp only [ledger,rail,readBook,stamped,Schur.journal,List.map_append,List.append_assoc]

theorem railBudget {test:Nat→Bool}
    (leg:u.Legal) (p:Counted t s (physical u.n) S D R q rows x y xs)
    (low:q.units.length ≤ grand u)
    (used:dust e+q.units.length≤dust d)
    (mk:AllChildren w k d e) (cell:∀i∈w.cs,test i=true ↔ Child w i k)
    (sv:AllSeats u w k d e) (nd:owners.Nodup) (seats:∀i∈owners,FullSeat u w k i)
    (rr:Roster) (X:Frontline F P) :
    let m:=dust d-dust e
    let L:=w.cs.reverse.filter test
    dust e+m≤dust d ∧ (rail u L xs rr X w k owners).length≤42*physical u.n+10*m*physical u.n := by
  let L:=w.cs.reverse.filter test
  obtain ⟨pos,room⟩:=PortBill.dimensions leg.1 leg.2.1
  rw [←PortEpoch.dimension] at pos room
  have b:(grid Ticket.mask L (2*grand u)).length≤L.length*physical u.n := by
    rw [gridSize];exact Nat.mul_le_mul_left _ (by omega)
  have f:=combine (N:=physical u.n) used (mk test cell) (sv owners nd seats)
    (p.small leg low) b (Nat.le_of_eq (gridSize Ticket.owner owners (physical u.n)))
    (extra:=1) (by omega)
  simpa only [gridSize,railCount,L] using f

#print axioms railValid
#print axioms railReads
#print axioms ledgerQueries
#print axioms railBudget
end PortEpoch.Physical.Door

