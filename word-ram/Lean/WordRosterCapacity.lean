import WordRosterNext
import WordRollMeter
namespace WordRAM.FieldCPU.Gift
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Native.Low32.Salary.Carry.Switch.Residual (Dues Outside grant sizeGrant)
variable {σ : State b f} {I : InputROM b f}



open Native.Low32
open WordRelative.Source (contactAt after)
open PortController (span)
open WordOrbit.Address (axes)
variable {c : Cursor sc u} {r : Nat} {dir : Nat→Nat}

open WordGram
open Consult.Roster (Slot)
variable {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int} {dec : Coord→Option Nat}

open Roster.Previous (decodeAt addr decodeLen decodeRun)


open WordRoll.Buckets (Job cuts)
open WordSize (maxPrice)
open Carry (remaining)
open Native.Linear (RoomFor)
variable {W : Nat}

theorem two (a : RoomFor b 3 1 K w 1 1) : RoomFor b 2 1 K w 1 1 :=by
  exact ⟨a.terms.down (by decide),a.coef,a.scalar,a.divisor,a.square,
    a.primary.down (by omega),a.slot,a.digit,a.bulk,a.sums.digitSum.down (by decide),
    a.sums.gramSum.down (by omega),a.sums.quadSum.down (by omega)⟩

theorem available (h : Closed T sc u (contactAt c).x X H name Q V M m R w K t)
    (src : AtContact H sc u (contactAt c).x D₀ L₀ V M m R w)
    (busy : 0<(after c).debt u)
    (input : WordSize.Axis.Integers sc u W)
    (room : grand u*(maxPrice u W+maxPrice u W)≤K)
    (safe : RoomFor b 3 1 K w 1 1) (sp : Small b (40*u.n)) :
    let a:=(contactAt c).x.harvest
    Job T c L₀ (desc w (grand u)) b W K w ∧ maxPrice u W≤K ∧
      Small b (remaining a u+1+grand u+cuts a+remaining a u+1):=by
  obtain ⟨en,_⟩:=h.roster
  have re:=en.reached.renew busy
  obtain ⟨ready,_,_,_,_,act⟩:=re.authorized
  have dim : (axes (after c)).length≤6*grand u:=(ready.state.bounded act).2
  have legal:=en.legal
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have countSz : ParityPriceDigits.count u≤u.n:=by have:=legal.2.1;unfold ParityPriceDigits.count Input.n at *;omega
  have g : grand u≤2*u.n:=by have:=legal.2.1;unfold grand;omega
  have ng : 1≤grand u:=by have:=en.big;unfold grand;omega
  have k : maxPrice u W+maxPrice u W≤K:=
    Nat.le_trans (by simpa using Nat.mul_le_mul_right (maxPrice u W+maxPrice u W) ng) room
  have m:=Carry.lengths c
  have z : cuts (contactAt c).x.harvest≤remaining (contactAt c).x.harvest u:=by
    unfold cuts remaining;omega
  exact ⟨⟨en,re,input,src.raw,room,by intro t j e;unfold desc at e;split at e <;>simp only [Option.some.injEq,reduceCtorEq] at e; omega,
    safe,sp.down (by omega)⟩,by omega,sp.down (by omega)⟩

#print axioms available
end WordRAM.FieldCPU.Gift

