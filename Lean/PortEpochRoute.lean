import PortStripsRound
import PortArchiveStock
/-! Place the physical stashing prefix, historical birth, cap append
and next encounter jump in one common program. -/
namespace PortEpochRoute
open PortStrips (Node Reach scratch stash stashRun mount resumeFee startFee)
open PortGrowth (Steady Shift)
open PortSeat (Locator Locked)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard (vault)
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
open PortCue (archiveSite)
variable {a₀ : Recipe .rect (2*K) (4*K+1)}


open PortGauge.Trim.Yard.Files.Repair (advanceOnly)
open PortStrips (screen color)
open PortArchiveRoute (Stock)
def select (t : Table) := screen t ;;ₚ
  (fork (.le 92 1) ((PortShadow.world t ;;ₚ advanceOnly t) ;;ₚ screen t) skip ;;ₚ color t)
def steps (t : Table) := PortRole.rise t ;;ₚ select t
def chase (t : Table) := loop (.le 36 37) (steps t)
def drive (t : Table) := select t ;;ₚ chase t
def resume (t : Table) := mount t ;;ₚ drive t ;;ₚ roots t
def minimum (a : Recipe .rect (2*K) (4*K+1)) :=
  max (PortStrips.minimum a) (PortCue.archiveMinimum a 4000)
def attach (t : Table) := PortGauge.Trim.Yard.Files.Repair.Rise.cmd t

def press (a : Recipe .rect (2*K) (4*K+1)) :=
  (PortShadow.pressFiles a ;;ₚ PortScrub.cmd a.tab) ;;ₚ attach a.tab

section Geometry
variable (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (left : Program)
    (cross : Nat) (right : Program)

def inlet := beginAt a price left
def second := inlet a price left+(stash a.tab).size+1
def third := second a price left+(press a).size+1
def firstCode := codeSite (inlet a price left) (stash a.tab) (second a price left)
def secondCode := codeSite (second a price left) (press a) (third a price left)
def thirdCode := chunk (third a price left) (resume a.tab) (.le 18 11) cross (inlet a price left)
def more := firstCode a price left ++ secondCode a price left ++ thirdCode a price left cross ++ right
def junction := middle a price (left ++ more a price left cross right)
def heading := left ++ firstCode a price left
def readyAt := heading a price left ++ secondCode a price left

theorem headingEq : beginAt a price (heading a price left)=second a price left := by
  simp only [heading,firstCode,inlet,second,codeSite,beginAt,List.length_append,
    Cmd.length,List.length_singleton,Nat.add_assoc]

theorem resumeEq : beginAt a price (readyAt a price left)=third a price left := by
  have := headingEq a price left
  simp only [readyAt,secondCode,third,codeSite,beginAt,List.length_append,
    Cmd.length,List.length_singleton] at *
  omega

theorem firstEq : PortNativePC.install a price left (stash a.tab) (second a price left)
    (secondCode a price left ++ thirdCode a price left cross ++ right)=
    junction a price left cross right := by
  simp only [PortNativePC.install,junction,more,firstCode,inlet,List.append_assoc]

theorem secondEq : archiveSite a price (heading a price left) (third a price left)
    (thirdCode a price left cross ++ right) (PortScrub.cmd a.tab) (attach a.tab)=
    junction a price left cross right := by
  rw [archiveSite,PortNativePC.install,headingEq]
  simp only [heading,junction,more,secondCode,press,List.append_assoc]

theorem thirdEq : PortSplitPC.install a price (readyAt a price left)
    (resume a.tab) (.le 18 11) cross (inlet a price left) right=
    junction a price left cross right := by
  rw [PortSplitPC.install,resumeEq]
  simp only [readyAt,heading,junction,more,thirdCode,List.append_assoc]

def here (reject ret : Nat) (gap tail : Program) :=
  body a price reject ret (junction a price left cross right) gap tail

#print axioms headingEq
#print axioms resumeEq
#print axioms firstEq
#print axioms secondEq
#print axioms thirdEq

end Geometry

def land (f : Frontline F P) (i j same cross : Nat) :=
  if f.desk.ancestorAt i=f.desk.ancestorAt j then same else cross

theorem enterPC (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (left : Program) (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    (h : Node a.tab D R d S s x r A rs E c i j) (wide : 128≤header a.tab)
    (pc : x.pc=inlet a price left) :
    ∃ y j₀,Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x y j₀ ∧
      j₀≤startFee D+1 ∧ y.pc=beginAt a price (heading a price left) ∧
      Node a.tab D R d S s y r A rs E c i j ∧ Steady x y D.u.n R ∧
      ∀ k ys,c.pool=k::ys→y.index (scratch D.u.n R)=2*k := by
  obtain ⟨v,g,keep,stay,e⟩ := stashRun D.sc h.ready.state.shape.panel wide
    h.ready.state.circuit.prepared.loaded.stored
  have f:=h.copy wide keep stay
  have m : Steady x v D.u.n R:=by
    have pos:=D.positive
    exact ⟨fun i p _=>keep.keep i (by unfold physical at p;omega)
      (by unfold PortStrips.stop;omega),fun i _=>congrFun keep.val i⟩
  obtain ⟨z,w,b⟩ := PortNativePC.segment a price reject ret (second a price left) left
    (secondCode a price left ++ thirdCode a price left cross ++ right) gap tail g pc
  rw [firstEq] at w
  exact ⟨_,_,w,b,(headingEq a price left).symm,f.relocate wide _,m.jump _,e⟩

theorem leavePC (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (left : Program) (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    (runs : Runs D.sc D.u (resume a.tab) x y (resumeFee a.tab D v c.ledger))
    (h : Reach a.tab D R d S s y r A rs E c v i j) (wide : 128≤header a.tab)
    (pc : x.pc=third a price left) (st : Stock a.tab D R s y r c) :
    ∃ z j₀,Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x z j₀ ∧
      j₀≤resumeFee a.tab D v c.ledger+2 ∧ z.pc=land c.line i j (inlet a price left) cross ∧
      Node a.tab D R d S s z r A rs E c i j ∧ Stock a.tab D R s z r c := by
  have yes : test y (.le 18 11) → land c.line i j (inlet a price left) cross=cross :=
    fun e=>ite_eq_right (h.flag.mp e)
  have no : ¬test y (.le 18 11) → land c.line i j (inlet a price left) cross=inlet a price left :=
    fun e=>ite_eq_left (Decidable.of_not_not (mt h.flag.mpr e))
  obtain ⟨n,j,n₀⟩ := PortSplitPC.segment a price reject ret cross (inlet a price left)
    (readyAt a price left) right gap tail (.le 18 11) runs
    (pc.trans (resumeEq a price left).symm) _ yes no
  rw [thirdEq] at j
  exact ⟨_,_,j,n₀,rfl,h.node.relocate wide _,st.jump _⟩

#print axioms enterPC
#print axioms leavePC

end PortEpochRoute
