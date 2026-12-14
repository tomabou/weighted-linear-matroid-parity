import PortEpochAwakeReceipt
import PortEpochAwakeLoad
import PortEpochFizzy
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

def terminal (t : TensorBlocks.Table) :=
  cleaned t ;;ₚ PortFreshBank.program t ;;ₚ prepare t

def terminalFee (t : TensorBlocks.Table) (n : Nat) :=
  price t n + (70*physical n+37) + fee n

structure Ticket (g : Awake t sc u v x) (i j : Nat) (ev : PortLedger.Record)
    (label : Nat→Nat) : Prop where
  active : PortChart.Exit.Chronicle.Active u g.X.line g.X.book ev label
  hit : g.X.line.desk.meet=some (i,j)
  diff : g.X.line.desk.ancestorAt i≠g.X.line.desk.ancestorAt j
  pair : (x.index 106,x.index 107)=(i,j)
  empty : x.result=[]
  dense : Available t u g.R x g.X.book
  valid : ∀k∈g.X.book.cs,k+g.X.line.desk.vacant<physical u.n/2
  floor : control t u.n+17≤g.R

theorem Ticket.run (g : Awake t sc u v x) (p : Ticket g i j ev label)
    (wide : 128≤header t) :
    ∃ y z,Runs sc u (terminal t) x z (terminalFee t u.n) ∧
      Prepared t u g.bid (initialLabels u g.X.line.desk.shelf.B)
        (blank (P:=P) (matrix g)) (initial (matrix g)) y g.r
        (BoardCalendar.init g.X.line.desk) (pool g) (massBook u ev) ∧
      PortEpoch.Physical.Reader.Dawn.Offer t u g.R y z (g.current.tag i j) (initial (matrix g)) g.X.routes := by
  have pr:=g.current.diary.restart g.current.present g.current.roots g.current.folios p.hit p.diff
  obtain ⟨y,run,c,b⟩:=cleanRun sc wide g.file.plan.space.toLayout g.file.plan.sides
    g.file.plan.encoded g.file.live
  rw [g.view.shelf] at b
  have fresh:=c.ready g.file b
  obtain ⟨z,load,w,h⟩:=loaded g p.active fresh
  have now:=Reload.ready w fresh
  have desk:=prepared g p.active c w h now p.empty
  have buds : ∀k∈g.X.book.cs,bud g.X.book k<physical u.n :=
    fun k m=>g.axes (PortGrowth.donor pr.contact.phase.base.escrow.layout (i:=k) m)
  obtain ⟨hooks,loc,board,signed,dense,row,col⟩:=transfer c w g.file.plan g.file.bank.space.nonzero
    buds g.locked.content g.loc g.strips g.signed p.dense
  have a : PortEpoch.Physical.Reader.Dawn.AcceptX t sc u g.R z (g.current.tag i j) (initial (matrix g)) g.r
      g.X.routes g.num g.past g.d g.ds :=
    ⟨pr.contact,pr.busy,⟨_,g.ready.state.prior.main,rfl⟩,g.view,now,hooks,loc,by rw [row,col];exact p.pair⟩
  obtain ⟨out,r,q⟩:=a.prepareRun wide signed board p.valid dense
  exact ⟨z,out,(run.seq (load.seq r)).mono (by unfold terminalFee;omega),desk,q⟩

theorem Ticket.enter (g : Awake t sc u v x) (p : Ticket g i j ev label)
    (wide : 128≤header t)
    (inst : PortReplayAt.Installed full (terminal t) prefixCode (addr onset))
    (pc : x.pc=addr prefixCode) :
    ∃ z k,Segment (step full sc u) x z k ∧ k≤1+terminalFee t u.n ∧
      ExitData t u (g.current.tag i j) g.bid (blank (P:=P) (matrix g)) (initial (matrix g)) g.r
        (BoardCalendar.init g.X.line.desk) (pool g) g.R true onset z (massBook u ev) ∧
      Hooks z u.n g.R g.X.book g.X.routes ∧ Locator z u.n g.R := by
  obtain ⟨y,z,run,desk,q⟩:=p.run g wide
  obtain ⟨k,seg,cap⟩:=invoke inst pc run
  have o:=q.jump (addr onset)
  exact ⟨_,k,seg,cap,⟨o.frame.move desk o.live,rfl,rfl,free g p.hit p.diff,o.arena,p.floor,
    o.slots,o.cash⟩,o.hooks,o.loc⟩

theorem terminalBound (t : TensorBlocks.Table) (hn : 0<n) :
    1+terminalFee t n+331*mass n ≤ (StencilPivotBuild.price t+7000)*mass n := by
  have w:=FiveBound.width_pos hn
  have low : 0<physical n:=Nat.mul_pos (by decide) hn
  have hi:=Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n) w)
  have top:=Nat.le_mul_of_pos_right (physical n) low
  unfold terminalFee fee price PortGauge.Reroll.cost mass
  rw [Nat.add_mul (StencilPivotBuild.price t) 7000,Nat.add_mul (StencilPivotBuild.price t) 516]
  omega

#print axioms Ticket.enter
#print axioms terminalBound
end Clean.Dawn
end PortEpoch.Physical.Reader

