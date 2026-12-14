import BoardChronicleCapEnter
import BoardChronicleSetDown
import PortOwnerRefresh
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

theorem Enumerated.relocated (r:Enumerated q o o₁ w k xs ask) (a:Nat) :
    Enumerated q o o₁ (jump w a) k xs ask := by
  have q':ListFrame t u o₁ (jump w a):=
    ⟨⟨⟨r.list.field,r.list.res,r.list.prices⟩,fun j lo hi _ _=>r.list.keep j lo hi⟩,r.list.keep⟩
  have m:=r.panel
  refine ⟨r.posted,r.parcel,q',m.askFor,m.size,m.endAt,m.row,m.father,m.gate,m.tip,m.count,
    m.vaultAt,m.work,m.base,m.extentAt,m.handleAt,m.queue,m.markAt,m.block,m.mask,
    q'.toFrame.ready r.posted.ready,m.shelf,m.hooks,?_,m.door,m.deep,m.signed⟩
  exact ⟨⟨m.cache.start,m.cache.rows⟩,m.cache.cells⟩

theorem Enumerated.supplied (r:Enumerated q o o₁ w k xs ask) :
    Parcel t u g.R k w (g.X.pre.shift δ).book (q.reloaded.d.bump δ) g.ds
      g.X.routes g.num g.past xs :=
  r.parcel.reprice r.panel.ready (fun _ h=>r.list.stableIx _ h)

theorem ReleaseSite.listed (r:ReleaseSite q l o d i ys k p E)
    (frame:PortDeep.Frame y o g.R u.n) (wide:128≤header t)
    (bank:PortDeep.Exact u.n g.R o (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book)
    (atTop:SetDown (preDoor t).emit full a) (entry:o.pc=a) :
    ∃ask o₁ w j,Segment (step full sc u) o w j ∧ w.pc=a+((preDoor t).emit a).length ∧
      j≤1328*physical u.n+listFee u.n (g.X.book.cs.reverse.filter ask).length ∧
      Enumerated q o o₁ w k (i::ys) ask := by
  obtain ⟨ask,o₁,next,h,ok⟩:=r.enumerate frame wide bank
  obtain ⟨j,run,price⟩:=atTop.invoke entry h
  exact ⟨ask,o₁,_,j,run,rfl,price,ok.relocated _⟩

#print axioms Enumerated.relocated
#print axioms Enumerated.supplied
#print axioms ReleaseSite.listed
end PortEpoch.Later
