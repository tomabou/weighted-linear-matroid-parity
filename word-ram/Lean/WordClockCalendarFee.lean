import WordClockCalendarTail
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


/-- A unit *fee parameter*, never used as a logical trace or a certificate. -/
def unitFee (x:Sheet F P):Invoice F P:=⟨⟨[],[],0⟩,WordAudit.bare x,0⟩

theorem unitSlots (x:Sheet F P):eventSlots (unitFee x)=1:=rfl

def service (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P) (r w:Nat):=
  128*grand u*missFee u r w+inspect a u.n+clockPrice a u (missFee u r w)

theorem billed {u:Input F P} {x y:Sheet F P} {r w h:Nat}
    (cost:h+owed a u x r w (unitFee x)+clockBank a u (missFee u r w) y≤capCost a u x r w (unitFee x)):
    h+clockBank a u (missFee u r w) y≤clockBank a u (missFee u r w) x+service a u r w:=by
  unfold capCost schedule at cost
  rw [unitSlots,Nat.mul_one,Nat.mul_one] at cost
  unfold owed at cost
  unfold service
  omega

/-- Only a finite-address envelope: unlike service, the quadratic bank
never recurs as an instruction allowance. -/
def headroom (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P) (r w:Nat):=
  2*clockBoundary a u (missFee u r w)+Fine.quote a u r w+service a u r w+32

theorem seedCeiling {u:Input F P} {x:Sheet F P}
    (lim:(WordClockMin.task x).xs.length≤6*grand u) (a:RollKernel.Recipe .rect (2*k) (4*k+1))
    (r w:Nat):
    remaining (seedHeap x)*(StencilRawRead.cost a.tab (FiveBound.width u.n)+24)
      ≤clockBoundary a u (missFee u r w):=by
  have len:remaining (seedHeap x)≤36*(grand u)^2:=by
    let z:=WordClockMin.task x
    have le:remaining (seedHeap x)≤z.xs.length*z.xs.length:=by
      unfold remaining seedHeap
      rw [FiveScanFast.sameOrder,(FiveScan.order_perm _).length_eq,←FiveScan.extent]
      exact List.length_filter_le _ _
    apply Nat.le_trans le
    rw [show 36*(grand u)^2=(6*grand u)*(6*grand u) by ring]
    exact Nat.mul_le_mul lim lim
  apply Nat.mul_le_mul len
  have one:1≤FiveIndexCost.depth (6*grand u):=by unfold FiveIndexCost.depth;omega
  have ge:128≤missFee u r w:=by
    unfold missFee;exact Nat.le_trans (Nat.le_mul_of_pos_right _ one)
      (Nat.le_mul_of_pos_right _ (by omega))
  unfold FieldCPU.inspect
  omega

theorem ticket_le {u:Input F P} {x y:Sheet F P} {L G:PortLedger.Record} {v:Ready sc u x}
    (en:Enabled a.tab sc u x) (step:Debit v L y G bill)
    (ticks:bill.ticks=1) (track:Tracked u x L) (n r w:Nat) (small:w≤4*grand u):
    ticket a u x n r w (unitFee x)≤n+headroom a u r w:=by
  have ready:ReadyClock sc u x.pre:=by
    have pre:=WordRelative.Signed.reached en.big en.even en.legal en.reached
    cases step.event with
    | edit | join | rise => contradiction
    | pulse c trail _ _ =>exact ⟨v.before c,pre.sweep trail⟩
    | release c trail _ _ _ _ _ _ _ =>exact ⟨v.before c,pre.sweep trail⟩
  have lim:(WordClockMin.task x.pre).xs.length≤6*grand u:=
    ((WordClockMin.law step).size ticks).trans_le (WordClockMin.length v track).1
  have before:=clockCovered (a:=a) (tax:=missFee u r w) v track
  have work:=Fine.debit en.legal track v a (unitFee x) r w
  rw [unitSlots,Nat.mul_one] at work
  have seed:=seedCeiling lim a r w
  have prep:=Carousel.calendarBound ready en.legal lim r w 0 (Nat.zero_le _) small
  change Carousel.calendar u x.pre r w+Origin.fee r w 0≤64*grand u*missFee u r w at prep
  have pad:Transient.cost (physical u.n)≤Carousel.calendar u x.pre r w:=by
    dsimp only [Carousel.calendar,Transient.cost];omega
  unfold ticket headroom capCost Repair.Reseat.reserve service
  rw [unitSlots,Nat.mul_one,Nat.mul_assoc 128]
  rw [Nat.mul_assoc 64] at prep
  omega

#print axioms ticket_le
#print axioms billed
end WordAudit.Clock.Bind
