import BoardChroniclePostBand
import BoardChronicleMirrorRelease
import PortChartRecutResident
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


open PortEpoch.Physical.Recut (Resident)
open PortEpoch.Physical.Door (releaseExt)
open PortChart.Exit.SignedSweep (calls)
variable {s':Store F}

theorem AwakeToll.priorBook (q:AwakeToll g y z e δ) (l:Log F P) (k:Nat)
    (ask:Nat→Bool) (j:Nat) (ticks:List Ticket) (owners:List Nat) (rr':Roster) (r v:Nat) :
    let next:=q.debitBook l k ask j ticks owners rr' r v
    Extends V next ∧ V.log.outer.length<next.log.outer.length ∧ V.resets≤next.resets := by
  have a:Extends V (sweptBook u g.X.line V):=(PortCue.grows V (calls u g.X.line)).1
  have b:Extends (sweptBook u g.X.line V) (q.post l):=
    (PortOuterDebit.more _ (q.timer l).shot).1
  have c:=releaseExt u (q.post l) e j (g.X.book.cs.reverse.filter ask) ticks
    g.r g.X.pre.line g.X.book k owners rr' r v
  refine ⟨⟨(a.same.trans b.same).trans c.same,(a.edits.trans b.edits).trans c.edits,
    (a.reads.trans b.reads).trans c.reads,(a.outer.trans b.outer).trans c.outer,
    (a.inner.trans b.inner).trans c.inner⟩,?_,?_⟩
  · change V.log.outer.length<(V.log.outer++[(q.timer l).shot.task]).length
    simp
  exact Nat.le_add_right V.resets j

theorem Numbered.reside (h:Numbered q l o d i ys k p E)
    (prior:Band g d label pts l (i::ys)) (legal:u.Legal)
    (test:∀j∈g.X.book.cs,ask j=true↔Child g.X.book j k)
    (count:Counted t e (physical u.n) S D₀ A₀ (TQ) rows u₀ u₁ ticks)
    (nd:owners.Nodup) (seats:∀j∈owners,FullSeat u g.X.book k j)
    (supp:Supplement u.n d E (q.debitBook l k ask j ticks owners rr' r v) w')
    (fresh:Resident t u g.R w' s' last (remains p.result.spent i ys) g.bid
      p.result.front p.result.book p.pages) :
    ∃(next:Awake t sc u w' last),∃tag,
      Band next E tag (pts++[q.timer l]) p.result.log (remains p.result.spent i ys) ∧
      Account u.n w' ∧ Extends V w' ∧ PortPrefix.size V<PortPrefix.size w' ∧
      next.current.deficit=g.current.deficit := by
  have mirror:=q.reloaded.mirror.release h.release q.hit.event rfl (fun _=>h.names)
  obtain ⟨m,same,_,_,stamp,stored,cache,deep,cold,slot,area,empty⟩:=
    fresh.awake h.debit.after mirror rfl rfl rfl
  have line:m.X.line=p.result.front:=congrArg Sheet.line same
  have book:m.X.book=p.result.book:=congrArg Sheet.book same
  rw [line] at stamp
  rw [line,book] at deep
  rw [book] at cache cold slot
  exact ⟨m,h.banded prior legal test count nd seats supp m same stamp stored cache deep cold slot area empty⟩

#print axioms AwakeToll.priorBook
#print axioms Numbered.reside
end PortEpoch.Later

