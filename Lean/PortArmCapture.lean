import PortArmCircuit
import PortClockCopy
import PortZeroPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Both search mechanisms return the same raw two-register snapshot.
The immediate zero rails return record pointers, so use their +1 words;
the positive heap already supplies the same oriented names. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}
open PortClockShift (Stable pair)
open PortLaunch.Records (ptr)
open PortScanArena (Protected Stays)

def capture := block [.mov 106 92,.inc 106,.get 106 106,.mov 107 42,.inc 107,.get 107 107]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq P] in
theorem captureRun (sc : Scalars P) (u : Input F P) (l : 128≤x.index 92)
    (r : 128≤x.index 42) :
    ∃ y,Runs sc u capture x y 6 ∧ Stable x y ∧
      pair y=(x.index (x.index 92+1),x.index (x.index 42+1)) := by
  let y := after sc x [.mov 106 92,.inc 106,.get 106 106,.mov 107 42,.inc 107,.get 107 107]
  refine ⟨y,straight sc u _ _,⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro j h;simp only [y,after,PortChart.act];repeat rw [set_ne _ _ (by omega)]
  simp [PortClockShift.pair,y,after,PortChart.act,setI,put,show x.index 92+1≠106 by omega,
    show x.index 42+1≠106 by omega,show x.index 42+1≠107 by omega]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem Circuit.snapshot (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (m : Stable x y) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have p : Protected t u R x y :=
    ⟨fun _ a _ _=>m.keep _ (by omega),fun _ _=>congrFun m.field _,
     fun _ _ _=>congrFun m.val _,m.res⟩
  have high : 0<physical u.n := Nat.lt_of_lt_of_le h.prepared.resident.buffer.live.positive
    h.prepared.resident.buffer.live.narrow
  have e : Stays u.n R x y := fun _ l _=>m.keep _ (by unfold mark at l;omega)
  exact h.stays p e

theorem Circuit.captured (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (low : 128≤p) (win : PortZero.answer x=some (ptr p i,ptr p j))
    (l : x.index (ptr p i+1)=i) (r' : x.index (ptr p j+1)=j) :
    ∃ y,Runs sc u capture x y 6 ∧ Stable x y ∧ pair y=(i,j) ∧
      Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have e : (x.index 92,x.index 42)=(ptr p i,ptr p j) := by
    unfold PortZero.answer PortZero.pair at win
    split at win
    · contradiction
    exact Option.some.inj win
  have a : x.index 92=ptr p i := congrArg Prod.fst e
  have b : x.index 42=ptr p j := congrArg Prod.snd e
  obtain ⟨y,exec,m,g⟩ := captureRun sc u (x:=x)
    (by rw [a];unfold ptr;omega) (by rw [b];unfold ptr;omega)
  exact ⟨y,exec,m,by rw [g,a,b,l,r'],h.snapshot wide m⟩

theorem Circuit.immediate (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (m : PortZero.Hold x y) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have high : 0<physical u.n := Nat.lt_of_lt_of_le h.prepared.resident.buffer.live.positive
    h.prepared.resident.buffer.live.narrow
  have e : Stays u.n R x y := fun _ l _=>m.above (by unfold mark at l;omega)
  exact h.stays (m.protect wide) e

#print axioms captureRun
#print axioms Circuit.captured
#print axioms Circuit.immediate
end PortClip
