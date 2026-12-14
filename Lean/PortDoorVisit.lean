import PortDoorRear
import PortDoorClosed
import BoardChronicleCapCarry
import BoardChronicleCapLocate

namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open PortOwnerView (Reveal)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
local notation "pt" => Tiles.port (TQ) (J)

open PortEpoch.Physical.Reader.Bit (Mask visible)
open PortController (fullLabels totalColumns)
variable {x : Ctrl F P} {B C : Nat}

open PortDoorExec (Fade Soft fixed rodRun attachRun joinRun attach join)
open ParityMachine ParityRectRun PortChart
variable {M S U D A I G R E Z : Nat} {y z : Ctrl F P} {js : List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt slots masks)
open PortEpoch.Physical.Door (Tableau)
open PortEpoch.Physical.Reader.Bit (ownerRow)
open TensorBlocks (Table)
variable {tb:Table} {e₀:FiveStore.Store F} {rr:PortRoster.Roster}
  {d:Desk F P} {ds:Nat→Option Nat} {f past:Nat→Nat} {ask:Nat→Bool}
local notation "grid" => Tableau tb u R x e₀ rr s w routes storage d ds f past δ k ask
local notation "V₀" => vault u.n R
local notation "P₀" => queueBase tb u
local notation "A₀" => (V₀+8*(N₀*N₀))
local notation "F₀" => (A₀+4*N₀)
local notation "G₀" => PortSeat.handle u.n R
local notation "U₁" => (V₀+8*N₀)
local notation "D₁" => PortShadow.base u.n R
local notation "kids" => w.cs.reverse.filter ask

open PortScanArena (mark Arena Protected limit)
open PortEpoch.Physical.Reader (Valid zone)
open PortClip (Live)
open PortGauge.Trim.Yard.Files (links mirror rootCell)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open PortDoorExec (SliceFrame)
local notation "C₀" => (A₀+12*N₀)
local notation "B₀" => (A₀+6*N₀)
local notation "r₀" => Station.father s.desk (D₀)
local notation "Q₀" => Valid tb u R
variable {v b:Ctrl F P}

open PortEpoch.Physical.Door (Ticket)
open PortEpoch.Later.Selection (SetDown follow)
open PortEpoch.Physical
open PortOwnerView.Arm (Stated)
open PortDoorExec (Stored Rail Raw restore restoreRun tileAssign matchingRun beginWalk beginRun release releaseRun)
open PortController (step program)
variable {ticks : List Ticket} {full:Program} {n:Nat}

open PortArm.Stack (Keep)
open PortDoorExec (More)
local notation "MOVE₀" => Wall tb (A₀)
local notation "PRE₀" => Front x y (A₀) (N₀) (TQ) (r₀) (mark u.n R) s.desk.shelf rows cols
local notation "PEEL₀" => Counted tb e₀ (N₀) (width u.n) (directory tb u.n) (C₀) (TQ) rows y v ticks

open PortDoorExec (tailCode)

include c
theorem Sites.installed (full : Program) (h₀ : Nat) (site:SetDown (doorCode tb) full h₀)
    (z:grid) (pc:x.pc=h₀) (actual:Sweeper.Match s.desk e₀)
    (size:s.desk.shelf.axes.length≤32*u.n):
    ∃y j,∃tickets:List Ticket,Segment (PortController.step full sc u) x y j ∧
      y.pc=h₀+(doorCode tb h₀).length ∧
      j≤PortChart.Exit.Doorway.bill tb u.n (kids).length (TQ).units.length tickets.length ∧
      Staged tb u R x y e₀ rr s w routes storage d ds f past δ k tickets:=by
  unfold doorCode at site
  obtain ⟨start,next⟩:=site.split
  obtain ⟨middle,last⟩:=next.split
  obtain ⟨b,rs,cs,r₁,p⟩:=c.frontRun z
  obtain ⟨j₁,a₁,m₁⟩:=start.invoke pc r₁
  obtain ⟨v,j₂,tickets,a₂,eq,m₂,q⟩:=c.thin z p middle actual size
  obtain ⟨b₁,r₃,keep,loc,stated⟩:=c.play z p q actual
  obtain ⟨j₃,a₃,m₃⟩:=last.invoke eq r₃
  have seg:=PortController.join (PortController.join a₁ a₂) a₃
  have len:=Nat.le_trans c.lay.route.2.2 (cardBound z c)
  have bill₀:=Nat.le_trans (Nat.add_le_add (Nat.add_le_add m₁ m₂) m₃)
     (actualBill tb z.ready.bank.space.nonzero q.rowBound c.lay.route.2.2 _ _)
  refine ⟨_,_,tickets,seg,?_,by rw [←Nat.add_assoc,Nat.add_comm j₃ j₂,Nat.add_comm _ j₁,←Nat.add_assoc];exact bill₀,
     Stocked z p q keep loc stated len _⟩
  simp only [doorCode, follow, List.length_append,jump,Nat.add_assoc]

#print axioms Sites.installed
end PortChart.Exit.Doorway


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

open PortOwnerView.Arm (Parcel stable depart)
open PortOwnerView.Machine (Posted release)
open PortEpoch.Physical.Door (listCmd listFee ListFrame Tableau listRun)


open Selection (SetDown)
open PortController (step)
variable {full:Program} {a:Nat} {w o₁:Ctrl F P} {ask:Nat→Bool}


open PortOwnerView.Arm hiding stripe
open PortSeat (Locked)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)


open PortBatchArchive (Banks)
open ForestLine.Executable (Frontline)


open PortEpoch.Physical.Door (Ticket)
open PortChart.Exit.Doorway (Staged Sites sites)
open Selection (Band)
open PortOwnerView (Paired)

open PortChart.Exit.Doorway (doorCode)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)

def ReleaseSite.visitCode (t:Table) : Nat→Program :=
  Selection.follow (preDense t).emit (doorCode t)

theorem ReleaseSite.visit (r:ReleaseSite q l o d i ys k p E)
    (prior:Band g d label pts l (i::ys)) (legal:u.Legal)
    (frame:PortDeep.Frame y o g.R u.n) (wide:128≤header t)
    (bank:PortDeep.Exact u.n g.R o (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book)
    (site:SetDown (visitCode t) full a) (entry:o.pc=a):
    ∃ask v j,∃ticks:List Ticket,Segment (step full sc u) o v j ∧ v.pc=a+(visitCode t a).length ∧
      j≤DensePair.fee u.n+(1328*physical u.n+listFee u.n (g.X.book.cs.reverse.filter ask).length)+
         PortChart.Exit.Doorway.bill t u.n (g.X.book.cs.reverse.filter ask).length
           (tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length ticks.length ∧
      (∀j∈g.X.book.cs,ask j=true↔Child g.X.book j k) ∧ PortSeat.Locator v u.n g.R ∧
      ∃w,Banded q w k (i::ys) ask ∧ PortChart.Exit.Doorway.Staged t u g.R w v e g.r g.X.pre.line g.X.book
        g.X.routes g.X.pages (q.reloaded.d.bump δ) g.ds g.num g.past δ k ticks:=by
  unfold visitCode at site
  obtain ⟨prefix₀,suffix₀⟩:=site.split
  obtain ⟨ask,w,j,fst,pc,quote,b,loc⟩:=r.listedLocated prior.toSecure legal frame wide bank prefix₀ entry
  obtain ⟨_,_,en⟩:=b.opened
  obtain ⟨c,actual,small⟩:=r.supply prior legal
  obtain ⟨v,h₀,ticks,snd,pc',price,st⟩:=c.installed full _ suffix₀ en.panel pc actual small
  refine ⟨ask,v,_,ticks,PortController.join fst snd,?_,by rw [Nat.add_comm]; exact Nat.add_le_add quote price,
     en.panel.askFor,loc.transport ?_,w,b,st⟩
  · simpa only [visitCode, Selection.follow, List.length_append,Nat.add_assoc] using! pc'
  intro j ml mh
  have hz:PortEpoch.Physical.Reader.Zone t u g.R v:=PortEpoch.Physical.Reader.zone st.ready.plan
  have hlo:=hz.lo
  have hroom:=hz.room
  have hr:=hz.roster
  have hp:=hz.pool
  have base₀:=hz.start
  have high:=hz.ceiling
  have N:64≤physical u.n:=st.ready.bank.space.nonzero
  have sq:=Nat.mul_le_mul_left (physical u.n) (show 2≤physical u.n by omega)
  change vault u.n g.R+12*physical u.n≤j at ml
  change j<vault u.n g.R+13*physical u.n at mh
  have left:header t≤j:=by omega
  have right:j<vault u.n g.R+8*(physical u.n*physical u.n):=by omega
  exact st.stable _ left right

#print axioms ReleaseSite.visit
end PortEpoch.Later
