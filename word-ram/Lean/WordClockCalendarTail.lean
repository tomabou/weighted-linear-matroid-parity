import WordHighQuotes
import WordClockFullDeck
import WordClockShift
import WordAuditRate
import WordFieldCapHold
import WordClockTransientCommit
import WordClockTrigger
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀



open StencilPort (header)
variable {tab:TensorBlocks.Table}


open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)

def capCost (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P)
    (x:Sheet F P) (t₀ w:Nat) (inv:Invoice F P):=
  clockBank a u (missFee u t₀ w) x+schedule a u x inv t₀ w+inspect a u.n+
    clockPrice a u (missFee u t₀ w)*eventSlots inv

def ticket (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P)
    (x:Sheet F P) (n t₀ w:Nat) (inv:Invoice F P):=
  Repair.Reseat.reserve a u (seedHeap x.pre) (n+Carousel.calendar u x.pre t₀ w+8)+
    (capCost a u x t₀ w inv+24)+Transient.cost (physical u.n)

theorem calendarTail
    (pre:Start prog J.u (pack B X front.length) n)
    (cap:Small b (n+(1428*J.N+348)))
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x L)
    (book:Quoted sc J.u x A H₀ mapping m t₀ w K sh₃ sz₃ V M L₀ R₀)
    (view:Atlas (Ordinary.lower b C (pack B X front.length)) D₃ J.N (grand J.u))
    (ptr:X.ix (head₃+5)+sz₃=D₃) (cuts:x.pre.book.cs.length≤2*grand J.u)
    (hi:D₃+105*sz₃≤X.ix (head₃+1))
    (prefixRun:
    ∃υ Y j,Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X front.length))
      (.step ⟨υ,Y⟩) j ∧ j+Transient.cost sz₃+24≤Carousel.calendar J.u x.pre t₀ w ∧
      Dock a C J.u prog S B X sc x.pre mapping num₃ t₀ w K (vv) (mm) A.name top
        (startAt D₃ sz₃) (Repair.Reseat.SeedStage.spanLen x.pre) D₃ terminal (terminal+9) (n+j) υ Y ∧
      Large.receipt sc J.u x.pre υ mapping (num₃) (vv) (mm) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₃) ∧ atReg Y.env .hit m ∧
      Transient.Vault υ D₃ sz₃ (grand J.u) ∧
      OnHeader υ X D₃ sz₃ ∧
      (∀i,41≤i→i≤50→index υ i=X.ix i) ∧
      (∀i,D₃+63*sz₃≤i→i<D₃+63*sz₃+2→index υ i=X.ix i) ∧
      changedOnly H Y ∧ Campus.Location a b terminal done alt prog (Origin.upgrade++(Campus.exit a done++extra)) ∧ done+16+35≤n ∧ alt≤n)
    (inv:Invoice F P) {W₀:Nat} (input:WordSize.Axis.Integers sc J.u W₀)
    (main:WordSize.maxPrice J.u W₀≤K) (advance:ac.step=some y)
    (space:Linear.RoomFor b 4 1 K w 1 1)
    (priceFit:m≤sh₃) (blk:w=blockWidth (grand J.u))
    (room:Small b (ticket a J.u x n t₀ w inv)):
    ∃h Z V' M' τ Y,Run C (FieldCPU.env C J.u weights) prog
        (FieldCPU.state C H (pack B X front.length)) (.step ⟨τ,Z⟩) h ∧
      TripleTable Z V' M' (m+1) t₀ w K ∧ Origin.ReadyAt Z (m+1) ∧ Const Z.env ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get H.main .gram p i j) ∧
      get Z.main .gram 13 0 1=m ∧
      Bias.Focused sc J.u y V' M' mapping (m+1) m ∧
      Stitch.Resident sc (Ground J.u) V' M' mapping (m+1) m (WordClockMin.o y) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) ∧
      τ.pc.val=done+16+35+551 ∧
      Buffer a.tab S sz₃ (FiveBound.width J.u.n) D₃ Y ∧
      Start prog J.u (pack B Y τ.pc.val) (ticket a J.u x n t₀ w inv) ∧
      Ordinary.lower b C (pack B Y τ.pc.val)=τ ∧ Atlas τ D₃ sz₃ (grand J.u) ∧
      Selected sc x.pre τ (-WordClockMin.o y) ∧ x.pre.time sc=some (WordClockMin.o x.pre-WordClockMin.o y) ∧
      At (done+16+35+551) extra prog ∧ sameAxis X Y D₃ sz₃ ∧
      h+owed a J.u x t₀ w inv+clockBank a J.u (missFee J.u t₀ w) y ≤
        capCost a J.u x t₀ w inv:=by
  have yes:0<grand J.u:=view.okay
  have small:32*grand J.u≤sz₃:=view.small
  have addr:D₃=head₃+8+3*sz₃:=rfl
  have max:Small b (D₃+105*sz₃):=cap.down (Nat.le_trans hi (Nat.le_trans
    (pre.moves.2 _) (Nat.le_add_right _ _)))
  have numPos:=Large.ceiling a.tab
  obtain ⟨υ,Y,j,prior,pay,dock,stamp,reg,atRow,stored,on,slots,archive,stable,loc,_,_⟩:=
    prefixRun
  have read:Ready sc J.u x.pre:=by
    cases step.event with
    | edit | join | rise =>contradiction
    | pulse c _ _ _ | release c _ _ _ _ _ _ _ _ =>exact ac.before c
  have endCell:=(roomAt en.legal read cuts (max.down (show D₃+53*sz₃≤_ by omega))).2
  have wBound:w≤4*grand J.u:=by
    rw [blk]
    have e:=WordAudit.blockDims (show 1≤grand J.u by omega)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ e.1) e.2.2.2
  have slope:m≤52*sz₃:=Nat.le_trans priceFit (Agenda.separate D₃ sz₃ (by omega)).2.1
  have covers:WordRoll.Covers mapping (grand J.u):=fun c j e=>List.mem_range.mp ((book.equipped true true).covers c j e)
  obtain ⟨h,t,q,Z,V',M',τ,Q,run,table,ready,constants,data,origin,focus,res,old,here,buf',startAt,
    eq,atlas,sel,after,keep,bill⟩:=dock.committed loc reg atRow (by unfold startAt;omega) stamp
      en step track ticks inv input main advance covers space (max.down (by omega)) (max.down (by omega))
      slope wBound (by omega) addr ptr hi rfl endCell
      (room.down (by unfold ticket Repair.Reseat.reserve capCost;omega)) max stored
      prior pay slots on archive stable
  have am:=chosenExact step ticks sel
  refine ⟨_,Z,V',M',τ,Q,run,table,ready,constants,data,origin,focus,res,old,here,buf',
    increase startAt ?_,eq,atlas,am.1,am.2,after,keep,bill⟩
  unfold ticket Repair.Reseat.reserve capCost;omega

#print axioms calendarTail
end WordAudit.Clock.Bind
