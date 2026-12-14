import PortChartRecutHeated
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}



variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRole (CutSafe recut locateBothRun SetUp sweepRun clippedBound)
open PortArm (address addressRun room)

open PortDeep (Sprouted sprout)
open PortShadow (Signed)
open PortRefresh (Prices Freshened installPrices Plan)
open PortLaunch.Records (ptr)
open PortOwnerView (reshape)
open PortScanArena (location)

open PortChart.Exit.Sweeper (Match)
open PortChart.Exit.Sweeper.Evict (Stable Trace paired)
open PortClipVacant (Zero)
open PortOwnership (Owned)
open PortEpoch.Physical.Door (Stamp)
open PortChart.Exit (latch Turnstile)
variable {f:Frontline F P} {U:Units f.desk.s.g Nat} {V:PortPrefix.Book F P}

open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard.Files (rootCell)
open PortSeat (Locator table)
open PortGrowth (Trail fixed place)
variable {cur:Nat}

open PortRoster (Layout Slot)
open PortChart.Replay (Untouched)
open PortEpoch.Physical.Schur (inspect inspectRun inspectFee target Readback)
open PortChart.Exit.Sweeper (Realized)
open BoardCalendar (Log conduit)
open BoardWalk (Legs)

open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortOwnerView (Cached)
open PortOwnerView.Arm (Promoted)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortGauge.Reroll (control controlEq)
open PortChart.Exit.Station (forgetKey)
open PortChart.Exit.Reopen (bud)
open PortChart.Exit.SignedSweep (Flags)
open PortDeadlineMerge (key)
open PortPivot (Bid)
variable {num past:Nat→Nat} {legs:Legs} {γ:Nat} {bid:Bid}



open PortOwnerView (Paired)
open PortEpoch.Later.Selection (Drift drift)
open PortStrips.Recede (collapse collapseFee shrinkRun Changed)


open PortChart.Exit (Mirror Library)
open PortChart.Exit.RoundState.Rotor (Sheet)
open PortEpoch.Later (Awake)
variable {X:Sheet F P} {storage:Nat→Nat→List Nat}


structure Stationed (t:Table) (u:Input F P) (R:Nat) (V:PortPrefix.Book F P) (s:Store F)
    (x:Ctrl F P) (xs:List Nat) (bid:Bid) (f:Frontline F P) (w:Books P)
    (routes:Nat→List Nat) (rr:Roster) (num past:Nat→Nat) (d:Desk F P)
    (ds:Nat→Option Nat) : Prop where
  ready:PortGauge.Trim.Yard.Files.Repair.Ready t u R x s rr w d ds num past
  stored:Stored t u x xs
  loc:Locator x u.n R
  locked:Locked x u.n R w routes
  cached:Cached x (physical u.n) R (vault u.n R) w
  view:AwakeView f.desk d f.mark ds
  deep:PortDeep.Exact u.n R x f.desk w
  signed:Signed u.n R x d w
  cold:Available t u R x w
  empty:x.result=[]
  slotted:Slotted u.n w num
  strips:PortStrips.Board t u R d x
  flags:Flags t u bid f x
  stamp:Stamp u f V s xs
  area:control t u.n+17≤R

def Resident (t:Table) (u:Input F P) (R:Nat) (V:PortPrefix.Book F P) (s:Store F)
    (x:Ctrl F P) (xs:List Nat) (bid:Bid) (f:Frontline F P) (w:Books P)
    (routes:Nat→List Nat) : Prop :=
  ∃rr num past d ds, Stationed t u R V s x xs bid f w routes rr num past d ds

theorem Held.stationed (m:Held t u R r p xs rr s x w num past routes f d ds)
    (flags:Flags t u bid f x) (stamp:Stamp u f V s xs) (area:control t u.n+17≤R) :
    Stationed t u R V s x xs bid f w routes rr num past d ds :=
  ⟨m.ready,m.stored,m.loc,m.locked,m.cached,m.view,m.deep,m.signed,m.cold,m.empty,
    m.slotted,m.strips,flags,stamp,area⟩

theorem Held.resident (m:Held t u R r p xs rr s x w num past routes f d ds)
    (flags:Flags t u bid f x) (stamp:Stamp u f V s xs) (area:control t u.n+17≤R) :
    Resident t u R V s x xs bid f w routes :=
  ⟨_,_,_,_,_,m.stationed flags stamp area⟩

theorem Resident.awake (m:Resident t u R V s x xs bid f w routes)
    (h:PortChart.Exit.RoundState.Rotor.Ready sc u X)
    (mir:Mirror X.line X.book X.routes)
    (line:X.line=f) (book:X.book=w) (route:X.routes=routes) :
    ∃ g:Awake t sc u V x, g.X=X ∧ g.R=R ∧ g.s=s ∧ Stamp u g.X.line V g.s xs ∧
      Stored t u x xs ∧ Cached x (physical u.n) g.R (vault u.n g.R) g.X.book ∧
      PortDeep.Exact u.n g.R x g.X.line.desk g.X.book ∧ Available t u g.R x g.X.book ∧
      Slotted u.n g.X.book g.num ∧ control t u.n+17≤g.R ∧ x.result=[]:=by
  subst f w routes
  obtain ⟨rr,num,past,d,ds,a⟩:=m
  let g:Awake t sc u V x:={
    R:=R,s:=s,r:=rr,bid:=bid,X:=X,d:=d,ds:=ds,num:=num,past:=past,ready:=h,
    view:=a.view,file:=a.ready,signed:=a.signed,loc:=a.loc,locked:=a.locked,
    strips:=a.strips,flags:=a.flags,old:=a.stamp.real,prior:=a.stamp.stored,mirror:=mir }
  exact ⟨g,rfl,rfl,rfl,a.stamp,a.stored,a.cached,a.deep,a.cold,a.slotted,a.area,a.empty⟩

#print axioms Held.stationed
#print axioms Held.resident
#print axioms Resident.awake
end PortEpoch.Physical.Recut
