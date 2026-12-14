import PortOrderReceipt
/-! Decode a captured receiver from the durable role bank, without a
unit-cost computed-address assumption. The full unary address calculation
is paid. Registers 36 and 37 hold the role code and the comparison one. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

open PortLaunch (orderedR orderedC canonicalAxes)
open PortRecordBank (start)
open PortDeadlineMerge (key)
open PortZero (Account Encoding)
open BoardCalendar (Sample)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
variable [DecidableEq P] {s : Store F}

open PortRole (Primed afterDesk)
open PortDiscoveryWake (Lit)
open ParityRectRun
open PortPrimePC (Landed)
open ParityPrice (Lex)
open PortScanArena (mark)
variable {price : Cmd} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
  {δ : Lex P}
open PortClip (risingDesk risingBook born purse Circuit pending)
open PortRisenCalendar (Second)
open PortScanRecovered (labels roster pool)
open PortOuterDebit (put)
open PortZeroBill (log)
open PortChart.Exit.Sweeper (Clear)
open PortZero (post)
open PortClockShift (pair Stable)

def seek : List Word := [.mov 36 97,.lit 37 1,.plus 36 1 256,.plus 36 107 1]
def look := commands seek ;;ₚ block [.get 36 36]

structure Foot (x y : Ctrl F P) : Prop where
  keep : ∀ i,i≠11 → i≠36 → i≠37 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem Foot.safe (f : Foot x y) (n R : Nat) : PortRole.Safe n R x y :=
  ⟨fun _ _ _=>f.keep _ (by omega) (by omega) (by omega),f.val,f.field,f.res⟩

theorem Foot.add (f : Foot x y) (a : Nat) (ok : i=11 ∨ i=36 ∨ i=37) :
    Foot x (setI y i a) :=
  ⟨fun _ d e g=>(set_ne _ _ (by omega)).trans (f.keep _ d e g),f.val,f.field,f.res⟩

theorem Foot.pairEq (f : Foot x y) : pair y=pair x := by
  unfold PortClockShift.pair
  rw [f.keep _ (by decide) (by decide) (by decide),f.keep 107 (by decide) (by decide) (by decide)]

theorem Foot.protect (f : Foot x y) (wide : 128≤header t) (u : Input F P) (R : Nat) :
    Protected t u R x y := (f.safe u.n R).protect wide

theorem lookRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=physical u.n)
    (high : x.index 97=R+24*physical u.n) (lo : 128≤R) (valid : x.index 107<physical u.n) :
    ∃ y,Runs sc u look x y (263*physical u.n+7) ∧ Foot x y ∧
      y.index 36=x.index (bank u.n R+x.index 107) ∧ y.index 37=1 := by
  let z := endAt x seek
  have g : Foot x z := by
    simp only [z,seek,endAt,Word.eval,jumped]
    repeat' apply Foot.add (ok:=by decide)
    exact ⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩
  have a : z.index 36=bank u.n R+x.index 107 := by
    change x.index 97+x.index 1*256+x.index 107*1=_
    unfold bank;omega
  have b : z.index 37=1 := rfl
  have step := (commandsRun sc u x seek (by decide)).seq (straight sc u z [.get 36 36])
  refine ⟨_,step.mono ?_,g.add _ (by decide),?_,b⟩
  · change 1+(1+(x.index 1*259+2+(x.index 107*4+2+0)))+1≤_
    omega
  change z.index (z.index 36)=_
  rw [a]
  exact g.keep _ (by unfold bank;omega) (by unfold bank;omega) (by unfold bank;omega)

#print axioms lookRun
end PortOrder
