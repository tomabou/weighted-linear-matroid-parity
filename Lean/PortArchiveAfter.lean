import PortArchiveFixed
import PortArchiveBond
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}
open PortBill (cost)
open PortResidual (tariff)
open PortController (step join)
open PortTracked (body front back)
open PortNativePC (beginAt codeSite)
open PortScanBoot (middle)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
variable {fuel deg reject ret cross : Nat} {left right gap tail : Program}
open PortSplitPC (chunk)
open PortCue (signedSite)
variable {a₀ : Recipe .rect (2*K) (4*K+1)}
open FiveStoreBudget (adds forced force credit)
open PortPulseRetire (edge ops)
open PortLedger (created absorbed expanded Outside)
open PortTrace (Schedule Annotation Ticket rankSlot stageSlot)
open PortChart.Exit.Sweeper.Evict (arity)
open FiveRoundsWork (Batch)
open PortPulse (book waiting pause discover)


open PortArchiveRoute (Stock Paper)

theorem Node.afterArchiveFixed (h : Node t D R d S s x r A rs E c i j)
    (charts:PortEpoch.Tied D c) (pool:c.pool=k::ys)
    (wide : 128≤header t) (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (held : x.index (scratch D.u.n R)=2*k)
    (bond : Bond t D R d S x r A rs E c i j k ys v out y)
    (old : c.ledger.log.outer=v.log.outer) (good : Good v (pending D.u (branchAt D.u c i j))) :
    ∃ z b i' j',Runs D.sc D.u (PortEpochRoute.resume t) y z (resumeFee t D v b.ledger) ∧
      Reach t D R d S out z (marked c i j k r) A rs E b v i' j' ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b ∧
      Stock t D R out z (marked c i j k r) b ∧ b.pool=ys ∧
      b.desk.shelf.axes=(rolled c i j k).desk.shelf.axes ∧ b.purse.cs=(tagged c i j k).cs ∧
      b.purse.link=(tagged c i j k).link := by
  obtain ⟨u,l,h₁,e,line,q,ar,purse,_,kept⟩ := h.followParked wide same held bond.prices
    bond.signed bond.fixed bond.returned old
  have moved := (bond.stock.adapt (b:=l) line purse).move kept e.ready.state
  have valid : Good l.ledger (l.now D) := by
    unfold Cycle.now
    rw [ar,e.paid]
    exact good
  have carried:PortEpoch.Tied D l:=by
    have m:=h.meeting same
    have st:=m.prepared.loaded.stock.toReady
    rw [pool] at st
    have fresh:=(st.fresh (c.desk.indexedFork i j)).1
    rw [m.session.desk] at fresh
    exact charts.physical m.phase m.clear h.hit same fresh line purse
  obtain ⟨z,b,i',j',h₂,fin,stable,chartFinal,ties,registry,ps,as₀,costs,links⟩ :=
    archiveDriveFixed wide e carried valid moved
  obtain ⟨g,h₃,w,flag,stay⟩ := fin.testParked wide
  have axes : l.desk.shelf.axes=(rolled c i j k).desk.shelf.axes := by
    change l.line.desk.shelf.axes=_
    rw [line]
  rw [purse] at costs links
  exact ⟨g,b,i',j',h₁.seq (h₂.seq h₃),⟨w,flag,fin.valid,fin.grows,fin.size,fin.whole,fin.edits,fin.queries⟩,stable,chartFinal,
    ties.move stay w.ready.state,ps.trans q,as₀.trans axes,costs,links⟩

#print axioms Node.afterArchiveFixed

end PortStrips
