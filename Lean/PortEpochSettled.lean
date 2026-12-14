import PortEpochActual
import PortEpochLocal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! First measured exchange reaches the same compact restart and controller as every later one. No unlogged flight or arbitrary post-state callback is used. -/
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


open PortChart.Exit.Chronicle (carried)
open PortEpoch.Later (Active Local Primed transaction)
variable {p : Program} {running : Active a.tab D.sc D.u}

theorem registered (legal : u.Legal) (ok : h.Contact sc u) (live : carried u h.ledger)
    (tags : Ready t u h d v s r q pool R copy onset x) :
    PaidSpace u v h ∧ ∃e,ExitData t u h d v s r q pool R copy onset x e := by
  obtain ⟨f,label,b,c⟩:=live
  obtain ⟨sched,past,_⟩:=tags.tickets
  have bound:=b.bound c ok.phase.base.escrow.unique
  rw [dimension u] at bound
  have ap:=PortCopyWalk.aperture legal ok bound
  exact ⟨⟨ap,ap.available legal sched⟩,_,past,tags.desk,tags.pos,tags.free,tags.arena,tags.floor,
    tags.selected,tags.columns⟩

theorem settle (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (stage : Census.Together a price reject ret middle gap tail copy p more resume)
    (r₀ : Receipt a price D cross fuel deg x elapsed)
    (live : carried D.u r₀.cycle.purse)
    (sel : Segment (step (body a price reject ret middle gap tail) D.sc D.u) x y i)
    (paid : i+331*mass D.u.n≤extra*mass D.u.n)
    (input : Staged a.tab D.u r₀.event r₀.store r₀.base copy
      (transaction a price reject ret middle gap p resume) x y)
    (hooks : PortSeat.Hooks y D.u.n r₀.base r₀.cycle.purse r₀.routes)
    (loc : PortSeat.Locator y D.u.n r₀.base)
    (later : Local a price reject ret middle gap tail copy p resume fuel deg extra running) :
    ∃ e : Engine a price reject ret middle gap tail D.sc D.u fuel deg extra,
      e.inside (D.u.m-4) r₀.cycle.ledger x := by
  have pr:=r₀.reload.restart
  have age : left r₀.event D.u r₀.routes+4=D.u.m:=r₀.history.remainder r₀.seen
  have old:=r₀.history.unused r₀.seen
  obtain ⟨room,d,tags⟩:=registered D.legal pr.contact live (input.ready old)
  have before:=Account.ofCertified D.legal.1 D.legal.2.1 r₀.seen.toNode.valid
  obtain ⟨w,z,j,actual,ext,_,last,pay,real,saved⟩:=
    finishMarked D.legal hc deg stage pr before room tags hooks loc
  obtain ⟨z₀,k,s,dual,cargo,pc,endRun,fee⟩:=Later.tested pr D.legal (Census.switchPlaced stage) real saved
  let c : Archive a.tab D.sc D.u z₀:=⟨r₀.event,D.d,r₀.routes,r₀.base,s,pr,dual⟩
  have m : Primed p c:=by
    refine ⟨?_,fun _=>live⟩
    intro high
    change 2≤left r₀.event D.u r₀.routes at high
    rw [if_neg (by omega)] at pc
    exact ⟨pc,cargo.region,cargo.arena,cargo.pin,cargo.log,cargo.hooks,cargo.locate,cargo.bound⟩
  let e := Later.engine D.legal wide hc stage later
  have bound : e.boundary (D.u.m-4) z₀:=by
    refine ⟨c,m,⟨r₀.storage,r₀.reload⟩,?_,?_⟩
    · change left r₀.event D.u r₀.routes=D.u.m-4
      omega
    intro small
    rw [if_pos (by omega)] at pc
    exact pc
  have cost₀:=Later.savedFee (fuel:=fuel) (deg:=deg) a
    (Nat.lt_of_lt_of_le D.legal.1 D.legal.2.1) paid
  have le:=monotone (PortPrefix.last (a:=spent D.u.n r₀.cycle.ledger) (PortPrefix.below D.u.n w))
    (tariff a fuel deg D.u.n)
  exact ⟨e.extend actual ext (join (join sel last) endRun) (by omega) bound,.inr ⟨rfl,rfl,rfl⟩⟩

#print axioms registered
#print axioms settle
end PortEpoch.Physical.Fixed

