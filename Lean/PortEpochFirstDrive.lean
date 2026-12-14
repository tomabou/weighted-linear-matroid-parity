import PortEpochOffer
import PortEpochFixedTarget
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! First-barrier theorem. No useful chart, walk, dual file, replay,
or area budget is assumed at the selector. The only downstream
premise in driver is the local step relation for later phases. -/
namespace PortEpoch.Physical.Fixed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}


open PortStrips.Boot (allowance crossing)
open PortReplayAt (Installed invoke)
open PortEpoch.Physical.Reader (prepare)
variable {entry : Program}

abbrev assembled (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (entry right : Program) :=
  PortStrips.Boot.linked a price (addr entry) right

def Wired (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (entry right gap tail pre₀ : Program) (no : Nat) :=
  let m := assembled a price entry right
  PortReplayAt.Installed (body a price reject ret m gap tail) (prepare a.tab) entry
    (addr (Later.transaction a price reject ret m gap pre₀ no))

theorem startPrepared (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : allowance a≤fuel) (room : 5532≤extra)
    (wire : Wired a price reject ret entry right gap tail pre₀ no)
    (st : PortTracked.Start a.tab price D x)
    (path : Reached (body a price reject ret (assembled a price entry right) gap tail) D.sc D.u x)
    (deg : Nat) :
    let middle := assembled a price entry right
    ∃ y j, Encounter a price D (body a price reject ret middle gap tail) (addr entry) fuel deg x y j ∧
    ∃ (receipt : Receipt a price D (addr entry) fuel deg y j) (z : Ctrl F P) (i : Nat),
      PortChart.Exit.Chronicle.carried D.u receipt.cycle.purse ∧
      Segment (step (body a price reject ret middle gap tail) D.sc D.u) y z i ∧
      i+331*mass D.u.n≤extra*mass D.u.n ∧
      Staged a.tab D.u receipt.event receipt.store receipt.base false
        (Later.transaction a price reject ret middle gap pre₀ no) y z ∧
      PortSeat.Hooks z D.u.n receipt.base receipt.cycle.purse receipt.routes ∧
      PortSeat.Locator z D.u.n receipt.base := by
  intro middle
  obtain ⟨v,y,p,b,s,r,l,k,j,run,time,hit,tied,stock,lane⟩ :=
    crossing a reject ret (addr entry) right gap tail ht wide hc deg st
  obtain ⟨routes,storage,f,past,accept,_,_,table,_,_⟩ := hit.toCross.accept stock
  let receipt : Receipt a price D (addr entry) fuel deg y j :=
    ⟨v,p,b,s,r,l,k,routes,storage,hit,table,time⟩
  have bound := lane.valid tied accept.contact
  have upper := accept.ready.bank.space.upper
  have low := accept.ready.bank.space.nonzero
  obtain ⟨w,paid,out⟩ := accept.prepareRun wide hit.ready.state.signed hit.ready.state.shape.board bound
    (fun _=>lane.idle accept.contact (by
      have e:=accept.ready.bank.space.aliases
      unfold PortGauge.Trim.Yard.roof
      have := (Reader.zone accept.ready.plan).large
      have := ((Reader.zone accept.ready.plan).roster)
      have := ((Reader.zone accept.ready.plan).pool)
      have := ((Reader.zone accept.ready.plan).start)
      omega))
  obtain ⟨i,go,cap⟩ := PortReplayAt.invoke wire hit.pc paid
  have event := out.jump (addr (Later.transaction a price reject ret middle gap pre₀ no))
  have charge:=Reader.pays D.positive room
  exact ⟨y,j,⟨path,st,run,hit.pc,⟨receipt⟩⟩,receipt,_,i,tied.forest,go,
    Nat.le_trans (Nat.add_le_add_right cap _) charge,
    event.place (lane.free accept.contact) (PortStrips.controlRoom p) rfl,event.hooks,event.loc⟩

def Future (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap tail : Program) (fuel deg extra : Nat) (pre₀ : Program) (no : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (x : Ctrl F P), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → PortTracked.Start a.tab price D x →
    Reached (body a price reject ret middle gap tail) D.sc D.u x →
    ∃ running : Later.Active a.tab D.sc D.u,
      Later.Local a price reject ret middle gap tail false pre₀ no fuel deg extra running

theorem driver (wide : 128≤header a.tab) (hc : allowance a≤fuel) (room : 5532≤extra)
    (wire : Wired a price reject ret entry right gap tail pre₀ no)
    (localRun : Future a price reject ret (assembled a price entry right) gap tail fuel deg extra pre₀ no) :
    Driver a price reject ret (addr entry) (assembled a price entry right) gap tail fuel deg extra false pre₀ no := by
  intro F P _ _ _ _ _ _ _ _ _ _ D x res ht st path
  obtain ⟨y,j,hit,receipt,z,i,a,b,c,d,e,f⟩:=startPrepared ht wide hc room wire st path deg
  exact ⟨y,j,hit,receipt,z,i,a,b,c,d,e,f,localRun F P D x res ht st path⟩

#print axioms startPrepared
#print axioms driver
end PortEpoch.Physical.Fixed

