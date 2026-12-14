import PortEpochAwakeTerminal
import PortEpochDeep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

namespace Clean.Dawn
open PortRoster (Finger Encoded Shows)
open PortGauge.Reroll (Maps Rebuilt chart)
open PortFreshBank (top)
variable {U₁ U₂ : List Nat}


open PortGauge.Deck (key span)
open PortFreshBank (Space)
open PortGauge.Reroll (dimensions)

open PortGauge.Trim.Yard (under endBox fence)
open PortGauge.Trim.Yard.Files (mirror)
open PortSeat (Locked depot table handle)
variable {ms : Nat→Option Nat} {s₂ : FiveStore.Store F}

open PortEpoch.Later (Live)
open PortChart.Exit.RoundState (countAxes)
open PortChart.Exit.Chronicle (reset launch nd_map)
open PortBill (lines)
open PortFreshPairs (queue)
open PortFreshBank (Loaded Meter)
open PortBufferStart (blank)
open PortWalkPath (Prepared)
open PortChart.Exit.SignedSweep (Flags)
open PortBatchArchive (Banks)
open PortPivot (Bid)
open FiveStore (initial eval)
variable {bid : Bid} {labels₀ : Labels} {v : PortPrefix.Book F P} {label : Nat→Nat} {ev : PortLedger.Record}


open PortClipVacant (Pair)
open StencilClipSpec (fresh)
open PortGauge.Trim.Yard.Ink (Dormant)
variable {g₀ : PortEpoch.Later.Awake t sc u v x}

open PortEpoch.Physical.Reader.Dawn (AcceptX Offer)
open PortEpoch.Later (Awake)
open PortEpoch (mass)
open PortReplayAt (Installed invoke)
open PortController (step)
open ParityRectRun (Segment jump)
variable {prefixCode onset full : Program}

open PortEpoch.Later (FreshMove transaction)
open PortTracked (body)
open PortController (join)

theorem Ticket.meet {K fuel deg extra reject ret margin resume lag : Nat}
    {price₀ : Cmd} {middle gap tail site : Program}
    {recipe : RollKernel.Recipe .rect (2*K) (4*K+1)}
    {before : PortPrefix.Book F P}
    {running : PortEpoch.Later.Active recipe.tab sc u}
    (c : Survey recipe.tab sc u before y) (g : Awake recipe.tab sc u v x)
    (p : Ticket g i j ev label)
    (same : c.line=g.X.line) (purse : c.purse=g.X.book)
    (paths : c.routes=g.X.routes) (notes : c.notes=g.X.words) (id₀ : c.bid=g.bid)
    (wide : 128≤header recipe.tab)
    (inst : PortReplayAt.Installed (body recipe price₀ reject ret middle gap tail)
      (terminal recipe.tab) prefixCode (addr (transaction recipe price₀ reject ret middle gap site resume)))
    (pc : x.pc=addr prefixCode)
    (lead : Segment (step (body recipe price₀ reject ret middle gap tail) sc u) y x lag)
    (cost₀ : lag≤margin*mass u.n)
    (bound : margin+(StencilPivotBuild.price recipe.tab+7000)≤extra) :
    FreshMove recipe price₀ reject ret middle gap tail true site resume fuel deg extra running c := by
  obtain ⟨z,l,seg,cap,desk,hooks,loc⟩:=p.enter g wide inst pc
  have hn : 0<u.n:=by have h:=g.file.bank.space.nonzero;unfold physical at h;omega
  have paid:=terminalBound recipe.tab hn
  have large:=Nat.mul_le_mul_right (mass u.n) bound
  rw [Nat.add_mul] at large
  have eq : c.tag i j=g.current.tag i j := by
    unfold Survey.tag
    rw [same,purse,notes]
    rfl
  rw [←eq,←id₀] at desk
  rw [←paths,←purse] at hooks
  exact .meet (by rw [same];exact p.hit) (by rw [same];exact p.diff)
    (chron:=ev) (label:=label) (by rw [same,purse];exact p.active)
    (join lead seg) (by omega) desk hooks loc

#print axioms Ticket.meet
end Clean.Dawn
end PortEpoch.Physical.Reader
