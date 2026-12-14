import BoardChronicleCapBooked
import BoardChronicleCapRange
import BoardChronicleBandHot
import PortOwnerRelease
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


open PortOwnerView (Paired)
open Selection (Band)
open PortEpoch.Physical.Door (Stamp)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)

local notation "TQ" => tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k

theorem pairedDone {w:Books P} {log:Log F P}
    {mark:Nat→Option Nat} {pool:Nat→ForestLine.Executable.Roster}
    {xs:BoardWalk.Legs} {kids:List Nat} (back:Paired w) :
    Paired (Settlement.done log mark pool w kids xs r v (2*i) (2*i+1)).book := by
  unfold Settlement.done
  split
  · exact Selection.pairFolder back _ _ i
  exact back

theorem ReleaseSite.pairing (h:ReleaseSite q l o d i ys k p E)
    (prior:Band g d label pts l (i::ys)) : Paired p.result.book := by
  have take:=h.release.cash
  simp only [Station.pull,h.release.selected,dite_eq_left h.release.mature.1,Option.some.injEq] at take
  have saved:Paired (g.X.pre.shift δ).book:=prior.pairing
  have back:=saved.after k
  rw [←take]
  unfold Station.withPages
  exact pairedDone back

theorem Numbered.banded (h:Numbered q l o d i ys k p E)
    (prior:Band g d label pts l (i::ys)) (legal:u.Legal)
    (test:∀j∈g.X.book.cs,ask j=true↔Child g.X.book j k)
    (count:Counted t e (physical u.n) S D₀ A₀ (TQ) rows u₀ u₁ ticks)
    (nd:owners.Nodup) (seats:∀j∈owners,FullSeat u g.X.book k j)
    (supp:Supplement u.n d E (q.debitBook l k ask j ticks owners rr' r v) w')
    (next:Awake t sc u w' last)
    (same:next.X=g.ready.spent q.closed (q.timer l).s δ (2*i) p)
    (stamp:Stamp u p.result.front w' next.s (remains p.result.spent i ys))
    (allocated:Stored t u last (remains p.result.spent i ys))
    (cache:Cached last (physical u.n) next.R (vault u.n next.R) p.result.book)
    (deep:PortDeep.Exact u.n next.R last p.result.front.desk p.result.book)
    (cold:Available t u next.R last p.result.book)
    (slot:Slotted u.n p.result.book next.num)
    (area:control t u.n+17≤next.R) (empty:last.result=[]) :
    ∃tag,Band next E tag (pts++[q.timer l]) p.result.log (remains p.result.spent i ys) ∧
      Account u.n w' ∧ Extends V w' ∧ PortPrefix.size V<PortPrefix.size w' ∧
      next.current.deficit=g.current.deficit := by
  obtain ⟨tag,ready,finish⟩:=h.booked prior.toSecure legal test count nd seats supp next same
  obtain ⟨stock,lim⟩:=h.stock prior.toSecure
  have line:next.X.line=p.result.front:=congrArg Sheet.line same
  have book:next.X.book=p.result.book:=congrArg Sheet.book same
  refine ⟨tag,⟨⟨⟨⟨ready,⟨next.file.plan.space,allocated,stock⟩,stamp.zero,?_,?_,?_,area,empty,?_,?_⟩,
    ?_⟩,?_⟩,?_⟩,finish⟩
  · rw [book]; exact slot
  · rw [line]; exact stamp.present
  · rw [line]; exact stamp.claims
  · rw [book]; exact cold
  · rw [line,book]; exact lim
  · unfold Selection.Index; rw [book]; exact cache
  · rw [line,book];exact deep
  rw [book]; exact h.pairing prior

#print axioms ReleaseSite.pairing
#print axioms Numbered.banded
end PortEpoch.Later

