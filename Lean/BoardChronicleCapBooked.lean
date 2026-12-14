import BoardChronicleCapLedger
import BoardChronicleCapSite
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

open PortEpoch.Physical.Door (Ticket rail closingBudget releaseBook Supplement)
open PortChart.Exit.Chronicle (Patch Surge FullSeat)
open PortChart.Exit.Doorway (Counted)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {ask:Nat→Bool} {w':Book F P} {rr':Roster} {j r v S D₀ A₀:Nat}
  {u₀ u₁ last:Ctrl F P} {rows owners:List Nat} {ticks:List Ticket}

def AwakeToll.debitBook (q:AwakeToll g y z e δ) (l:Log F P) (k:Nat)
    (ask:Nat→Bool) (j:Nat) (ticks:List Ticket) (owners:List Nat) (rr':Roster) (r v:Nat) :=
  releaseBook u (q.post l) e j (g.X.book.cs.reverse.filter ask) ticks g.r g.X.pre.line
    g.X.book k owners rr' r v

def AwakeToll.debitRail (_q:AwakeToll g y z e δ) (k:Nat)
    (ask:Nat→Bool) (ticks:List Ticket) (owners:List Nat) :=
  rail u (g.X.book.cs.reverse.filter ask) ticks g.r g.X.pre.line g.X.book k owners

local notation "TQ" => tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k

theorem ReleaseSite.deposited (h:ReleaseSite q l o d i ys k p E)
    (legal:u.Legal)
    (test:∀j∈g.X.book.cs,ask j=true↔Child g.X.book j k)
    (count:Counted t e (physical u.n) S D₀ A₀ (TQ) rows u₀ u₁ ticks)
    (nd:owners.Nodup) (seats:∀j∈owners,FullSeat u g.X.book k j)
    (supp:Supplement u.n d E (q.debitBook l k ask j ticks owners rr' r v) w') :
    Surge u.n (dust d-dust E) d E V w' ∧ w'.log.outer=(q.post l).log.outer ∧
      physical u.n+(q.debitRail k ask ticks owners).length+1≤(diff (spent u.n w') (spent u.n V)).scan ∧
      Extends (q.post l) w' ∧ V.resets+j≤w'.resets ∧ dust E+(dust d-dust E)≤dust d := by
  obtain ⟨rem,bill⟩:=closingBudget legal count h.size h.tiles h.all test h.seats nd seats g.r g.X.pre.line
  have sweep:=Patch.swept g.ready.state.mounted.st q.scan.plays
  have rise:V.log.outer.length<(q.post l).log.outer.length:=by
    change _ < (V.log.outer++[(q.timer l).shot.task]).length
    simp
  unfold AwakeToll.debitBook at supp
  obtain ⟨ext,heat,_⟩:=supp.total (V:=V) rfl rfl rise
  have charge:=supp.charged (N:=dust d-dust E) (V:=V) sweep rfl rfl rfl
    ⟨[(q.timer l).shot.task],rfl⟩ rfl rise bill
  exact ⟨charge.1,charge.2.1,charge.2.2,ext,heat,rem⟩

theorem ReleaseSite.booked (h:ReleaseSite q l o d i ys k p E)
    (prior:Secure g d label pts l (i::ys)) (legal:u.Legal)
    (test:∀j∈g.X.book.cs,ask j=true↔Child g.X.book j k)
    (count:Counted t e (physical u.n) S D₀ A₀ (TQ) rows u₀ u₁ ticks)
    (nd:owners.Nodup) (seats:∀j∈owners,FullSeat u g.X.book k j)
    (supp:Supplement u.n d E (q.debitBook l k ask j ticks owners rr' r v) w')
    (next:Awake t sc u w' last)
    (same:next.X=g.ready.spent q.closed (q.timer l).s δ (2*i) p) :
    ∃tag,AwakeBooked next E tag (pts++[q.timer l]) p.result.log ∧
      Account u.n w' ∧ Extends V w' ∧ PortPrefix.size V<PortPrefix.size w' ∧
      next.current.deficit=g.current.deficit := by
  obtain ⟨paid,outer,_,_,_,limit⟩:=h.deposited legal test count nd seats supp
  exact q.opened prior.paid legal h.release (fun _=>h.names) limit h.debit paid outer next same

#print axioms ReleaseSite.deposited
#print axioms ReleaseSite.booked
end PortEpoch.Later
