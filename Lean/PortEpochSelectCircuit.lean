import PortEpochSelectRelay
/-! An input-independent PI / PP-unary / meeting / priority-loop block.
Jumps use offsets certified from code size, never a computation on input. -/

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)
open PortUnary.Signed (prefixAt)
open PortEpoch.Physical.Reader.Clean.Dawn (terminal)
variable {ppStart:Program} {fuse:Nat}
open PortUnary.Signed (programAt probe)
open PortReplayAt (place)
variable {back:Program} {tx dest:Nat}

def toUnary (t:Table) (pre:Program) (dest:Nat) :=
  place (PortRouse.cmd t) pre dest

def toMeet (t:Table) (pre:Program) (fuse dest:Nat) :=
  programAt t (toUnary t pre dest) fuse dest

def toStart (t:Table) (pre:Program) (tx fuse dest:Nat) :=
  place (terminal t) (toMeet t pre fuse dest) tx

def whereStart (t:Table) (pre:Program) := addr (toStart t pre 0 0 0)

def headAt (t:Table) (pre:Program) (tx fuse:Nat) :=
  toStart t pre tx fuse (whereStart t pre)

def fragment (t:Table) (pre:Program) (tx quiet fuse:Nat) :=
  let s:=headAt t pre tx fuse
  let dest:=whereStart t pre
  track t s quiet (addr pre)
    (addr (prefixAt t (toUnary t pre dest) dest)) (addr (toMeet t pre fuse dest))

theorem startPC (t:Table) (pre:Program) (tx fuse:Nat) :
    addr (headAt t pre tx fuse)=whereStart t pre := by
  simp only [headAt,whereStart,toStart,toMeet,programAt,prefixAt,toUnary,place,chunk,addr,
    List.length_append,List.length_cons,List.length_nil,Cmd.length]

theorem byteSize (t:Table) (p q:Program) (h:p.length=q.length)
    (tx quiet fuse:Nat) :
    (fragment t p tx quiet fuse).length=(fragment t q 0 0 0).length := by
  simp only [fragment,headAt,track,switch,ending,middle,toStart,toMeet,programAt,
    prefixAt,toUnary,place,chunk,List.length_append,List.length_cons,List.length_nil,Cmd.length,h]

theorem afterCode (t:Table) (pre:Program) (tx quiet fuse:Nat) :
    ∃ tail,fragment t pre tx quiet fuse=pre++tail := by
  simp only [fragment,headAt,track,switch,ending,middle,toStart,toMeet,programAt,
    prefixAt,toUnary,place,List.append_assoc]
  exact ⟨_,rfl⟩

theorem Placed.realize (pre:Program)
    (ok:body a₀ price reject ret mid gap tail=
      fragment a₀.tab pre (addr (transaction a₀ price reject ret mid gap site final)) quiet fuse++back) :
    Placed a₀ price reject ret mid gap tail site final
      (headAt a₀.tab pre (addr (transaction a₀ price reject ret mid gap site final)) fuse) quiet fuse := by
  let d:=whereStart a₀.tab pre
  refine ⟨pre, toUnary a₀.tab pre d,
    toMeet a₀.tab pre fuse d,?_,?_,?_,?_⟩
  · rw [startPC]
    exact ⟨back,ok⟩
  · rw [startPC]
    unfold PortReplayAt.Installed
    rw [ok]
    simp only [fragment,headAt,track,switch,ending,middle,toStart,toMeet,programAt,prefixAt,toUnary,
      place,List.append_assoc]
    exact ⟨_,rfl⟩
  · rw [startPC]
    unfold PortUnary.Signed.Site
    rw [ok]
    simp only [fragment,headAt,track,switch,ending,middle,toStart,place,List.append_assoc,d]
    exact ⟨_,rfl⟩
  · unfold PortReplayAt.Installed
    rw [ok]
    simp only [fragment,headAt,track,switch,ending,middle,toStart,List.append_assoc,d]
    exact ⟨_,rfl⟩

#print axioms Placed.realize
#print axioms byteSize
end PortEpoch.Later.Selection
