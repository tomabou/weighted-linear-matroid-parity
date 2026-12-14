import BoardChronicleCapSite
import BoardChronicleCapForces
import BoardChronicleClosing
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}


open Selection (Owned Index)
open PortOwnerView (Fence Cached)
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortEpoch.Physical.Reader.Clean (Available stripe Dense)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

open PortChart.Exit.Chronicle (tileRequest dust AllChildren AllSeats Finished)
open PortChart.Exit.Station (forgetKey)
open PortController (grand)
open Physical.Reader (Valid)
open Selection (Secure)
variable {i k:Nat} {o:Ctrl F P} {ys:List Nat} {p:Pocket F P} {E:PortLedger.Record}
  {q:AwakeToll g y z e δ}

open PortEpoch.Physical.Door (Stamp closing readBook ledger grid Ticket initialRail checkCell)
open PortChart.Exit.Chronicle (reward Birth)
open PortEpoch.Physical.Schur (Trail)
open ForestLine.Executable (Frontline Cutout)
open RebuildRetire (retired)
variable {j r a:Nat} {s':Store F} {Y:Frontline F P} {c:Cutout}
local notation "X" => g.X.pre.line
local notation "W" => g.X.book

theorem AwakeToll.beforePivot (q:AwakeToll g y z e δ) (p:Resources g d label pts l xs) :
    Stamp u (X) (q.post l) e xs :=
  ⟨q.scan.held,q.scan.real,q.present p,q.scan.claims g.ready.state.mounted.st p.claims,q.scan.zero p.zero⟩

theorem ReleaseSite.hotCost (h:ReleaseSite q l o d i ys k p E)
    (prior:Secure g d label pts l (i::ys))
    (hot:p.result.spent=true)
    (born:Birth sc u Y (forgetKey (g.X.pre.shift δ).book k) c (2*i) (2*i+1) r)
    (book:p.result.book=(forgetKey (g.X.pre.shift δ).book k).folder Y.desk c (2*i) (2*i+1)) :
    reward d+1+2*(c.keys Y.desk.s.g.block).length+2≤reward E := by
  obtain ⟨_,_,_,_,a₀,_,_,_,_⟩:=g.ready.state.preparation prior.paid.active g.ready.shield q.closed
  have pl:=(a₀.pre h.release q.hit.event rfl).1.place
  exact h.done.honors hot pl born book

theorem ReleaseSite.coldCost (h:ReleaseSite q l o d i ys k p E)
    (cold:p.result.spent=false) : reward E=reward d+1 := by
  simpa only [Finished,cold,Bool.false_eq_true,ite_false] using h.done

theorem ReleaseSite.stamp (h:ReleaseSite q l o d i ys k p E)
    (prior:Secure g d label pts l (i::ys))
    (app:Turnstile sc u Y (forgetKey (g.X.pre.shift δ).book k))
    (B:Y.desk.shelf.B=(X).desk.shelf.B) (N:Y.desk.shelf.N=(X).desk.shelf.N)
    (Dt:Y.desk.shelf.D=RebuildRep.D
      (retired (q.reloaded.ready.state.mounted.st.shiftBoard δ) k h.release.mature.1).w)
    (Et:Y.desk.shelf.E=RebuildRep.E
      (retired (q.reloaded.ready.state.mounted.st.shiftBoard δ) k h.release.mature.1).w)
    (mat:Y.desk.shelf.M=(retired (q.reloaded.ready.state.mounted.st.shiftBoard δ) k h.release.mature.1).M)
    (keep:∀i b,owns (X).desk (X).mark i b→b≠(W).stalk k→owns Y.desk Y.mark i b)
    (path:Trail u.n e ((W).link k).1 ((W).link k).2 ((W).stalk k) s' j)
    (keys:List Nat) (tickets:List Ticket) (owners:List Nat) (rr':Roster) (r a:Nat) :
    Stamp u Y (closing u.n (Physical.Door.ledger u (q.post l) e j keys tickets g.r (X) (W) k owners) rr' r a)
      s' (i::ys) := by
  have one:=q.beforePivot prior.toResources
  have two:=one.extended (initialRail u keys tickets)
  have three:=two.enter (Y:=Y) (δ:=δ) q.reloaded.ready.state.mounted.st h.release.mature.1
    h.release.mature.2.1 B N Dt Et mat keep app.escrow.toNetwork path g.r
  exact (three.extended (grid Ticket.owner owners (physical u.n))).extended [checkCell rr' r a]

#print axioms AwakeToll.beforePivot
#print axioms ReleaseSite.hotCost
#print axioms ReleaseSite.coldCost
#print axioms ReleaseSite.stamp
end PortEpoch.Later
