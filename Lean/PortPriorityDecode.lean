import PortPriorityFirst
import PortArmCapture
/-! Read both labels through the actual endpoint addresses. Only low
scratch words 106--109 are permitted to change; payload, chart and
session are retained for the wake transition. -/
namespace PortPriorityDecode
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk Hold Checked)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}

open PortClockPositive (First effort rest)
open PortLaunch (initialLog)
open PortPrefix (Book Certified Extends size diff spent)
open PortScanTariff (unit)
open PortBill (cost physical)
open PortOuterDebit (put)
open PortResidual (tariff)
open PortLaneActual (task)
open PortScanRecovered (pool)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open BoardCalendar (Sample)
open ParityPrice (Lex)


open PortZeroBill (note log strict saved normal immediate)

open PortClockShift (Silent Ticking Active chosenTime)
open PortZero (pulse)
open PortScanRecovered (labels roster)
open PortWalkPath (Prepared)
open PortScanArena (Arena)
open PortLaunch.Records (ptr base)
open ForestLine.Executable (Frontline Desk)
open PortLaunch (frontline)
variable {δ : Lex P} {i j : Nat}

open PortPriorityWitness (Seen tickZero shiftZero debit)
open PortClockPositive (Contact)
open PortRecordStart (Payload)
open PortZero (moved)
variable {v : Ctrl F P} {wake done : Nat} {e : Nat×Nat}

open PortPriorityFirst (Encoded current)
open PortClockShift (Stable pair)
open PortScanArena (Protected)
open PortClip (capture captureRun)

structure Captured (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (x : Ctrl F P)
    (i j : Nat) : Prop where
  seen : Seen prior δ x i j
  pair : PortClockShift.pair x=(i,j)
  payload : Payload x (base t D) (z.index 2) (moved prior δ).shot.task

theorem carry (wide : 128≤header t) (h : Seen prior δ x i j) (f : Stable x y) :
    Seen prior δ y i j := by
  have p : Protected t D.u (z.index 2) x y :=
    ⟨fun _ a _ _=>f.keep _ (by omega),fun _ _=>congrFun f.field _,
     fun _ _ _=>congrFun f.val _,f.res⟩
  exact ⟨p.prepared h.arena h.prepared,p.session h.arena h.session,p.arena h.arena,
    p.signed h.arena h.signed,h.silent,h.timed,h.date,h.live,h.noMeet,h.discover,h.zero,
    (f.keep 97 (by decide)).trans h.high⟩

theorem decode (wide : 128≤header t) (h : Encoded prior δ x i j) :
    ∃ y,Runs D.sc D.u capture x y 6 ∧ Stable x y ∧ Captured prior δ y i j := by
  obtain ⟨l,r,idx,jdx⟩ := h.answer
  obtain ⟨y,run,st,g⟩ := captureRun D.sc D.u l r
  rw [idx,jdx] at g
  refine ⟨y,run,st,carry wide h.toSeen st,g,h.payload.small,?_⟩
  intro a m
  have low := PortLaunch.Records.apart t D
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have p : 128≤ptr (base t D) a := by unfold ptr base;omega
  unfold PortLaunch.Records.Item
  rw [st.keep _ (by omega),st.keep _ (by omega),st.val]
  exact h.payload.read a m

theorem both (wide : 128≤header t) (h : First prior trees v x wake done) :
    (x.pc=wake ∨ x.pc=done) ∧ ∃ y δ i j,Runs D.sc D.u capture x y 6 ∧
      Stable x y ∧ Captured prior δ y i j := by
  obtain ⟨δ,i,j,s,pc⟩ := current h
  obtain ⟨y,r,m,e⟩ := decode wide s
  exact ⟨pc,_,_,_,_,r,m,e⟩

#print axioms both
end PortPriorityDecode
