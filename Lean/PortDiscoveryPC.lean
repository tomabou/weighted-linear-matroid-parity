import PortPriorityDecode
/-! Actual control-flow join after the discovery. Both branches land
at one literal capture site. No dynamic return address and no AOT
knowledge of the winning label pair is used. -/
namespace PortDiscoveryPC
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

open PortClockPositive (First effort)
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

open PortPriorityDecode (Captured)
open PortClip (capture)
open PortNativePC (codeSite)
variable {reject ret : Nat} {right gap tail : Program}

def replay (t : Table) := PortClockShift.fire t ;;ₚ PortZero.positiveCmd t

def atCapture (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  PortZeroPC.site a price+1+(replay a.tab).size+1

def lead (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  let p := atCapture a price
  PortZeroPC.prefixCode a price p ++ codeSite (PortZeroPC.next a price p) (replay a.tab) p

def localCode (c : Cmd) := capture ;;ₚ c

def site (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) (done : Nat) :=
  codeSite (atCapture a price) (localCode c) done

def rest (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) (done : Nat)
    (right : Program) := lead a price ++ site a price c done ++ right

theorem address (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :
    cursor a price+(lead a price).length=atCapture a price := by
  let p := atCapture a price
  change cursor a price+(_ ++ codeSite _ (replay a.tab) p).length=_
  rw [List.length_append,codeSite,List.length_append,List.length_singleton,
    Cmd.length,←Nat.add_assoc,←Nat.add_assoc]
  change PortZeroPC.next a price p+_+_=_
  rw [←PortZeroPC.advance];rfl

theorem assembled (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) (done : Nat)
    (right : Program) :
    PortClockPositive.rest a price (atCapture a price) (atCapture a price)
      (site a price c done ++ right)=rest a price c done right := by
  simp only [PortClockPositive.rest,PortClockRelay.rest,PortClockRelay.site,
    rest,lead,replay,List.append_assoc]

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret done : Nat) (c : Cmd) (right gap tail : Program) (pc : x.pc=cursor a price)
    {fee : Nat} {Q : Ctrl F P → Prop}
    (install : ∀ {v δ i j},Captured prior δ v i j →
      ∃ w,Runs D.sc D.u c v w fee ∧ Q (jump w done)) :
    ∃ w j, Segment (step (body a price reject ret (middle a price
      (rest a price c done right)) gap tail) D.sc D.u) x w j ∧
      j≤effort prior+(6+fee+1) ∧ w.pc=done ∧ Q w := by
  obtain ⟨u,y,j,exec,cap,b⟩ := PortClockPositive.run a h wide reject ret
    (atCapture a price) (atCapture a price) (site a price c done ++ right) gap tail pc
  rw [assembled] at exec
  obtain ⟨both,v,δ,i,l,code,_,s⟩ := PortPriorityDecode.both wide b
  have here : y.pc=cursor a price+(lead a price).length := by
    rw [address];exact both.elim id id
  obtain ⟨w,follow,out⟩ := install s
  obtain ⟨m,more,lim⟩ := PortLaneColdPC.segment a price reject ret done
    (lead a price) right gap tail (code.seq follow) here
  rw [address] at more
  exact ⟨_,_,join exec more,by omega,rfl,out⟩

#print axioms run
end PortDiscoveryPC
