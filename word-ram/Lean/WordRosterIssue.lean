import WordRosterLoaded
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


theorem loadedIssue (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u (contactAt c).x X H name Q V M m R w K t)
    (src : SourceRows H sc u (contactAt c).x D₀ L₀ V M m R w)
    (pre : Start (loaded T front back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n+56)) (busy : 0<(after c).debt u) :
    ∃(A L G B : File b) (Y : Tape F) (i : Nat),
      Native.Run C (env C u weights) (loaded T front back) (state C H (pack x X front.length))
        (.step (state C B (pack x Y (highFront T (leadLow front)).length))) i ∧
      i≤68000*(u.n*u.n)+(112+Repack.Active.fee R ((axes (after c)).length+1) w) ∧
      Start (loaded T front back) u (pack x Y (highFront T (leadLow front)).length) (n+8484*u.n+56) ∧
      Roster.Previous.Frame H.main A.main ∧ Received A L Q u sc (contactAt c).x V M m R w K ∧
      Roster.Done L G c (addr u (contactAt c).x) ∧
      Roster.PackedRoll G B c D₀ L₀ (desc w (grand u)) V M R w K ∧
      Debt.Frame X Y ∧ Y.ix 14=(contactAt c).x.debt u ∧ Y.ix 15=2 ∧
      Directory b t (directory T u.n) (physical u.n) Y (contactAt c).x.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y :=by
  obtain ⟨A,k,e,le,next,a,frame,cash,old⟩:=loadAt C weights h src pre (space.down (by omega))
  obtain ⟨L,G,B,Y,j,z,cost,ready,post⟩:=highIssue (front:=leadLow front) (back:=back)
    C weights a cash old next (space.down (by omega)) busy
  rw [show n+29+8484*u.n+27=n+8484*u.n+56 by omega] at ready
  exact ⟨A,L,G,B,Y,_,e.append z,by omega,ready,frame,post⟩

theorem loadedFinish (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (src : SourceRows H sc u s D₀ L₀ V M m R w)
    (empty : x.result=[])
    (pre : Start (loaded T front back) u (pack x X front.length) n)
    (space : Small b (n+14400*(u.n*u.n)+29)) (done : (s.reenter sc u).debt u=0) :
    ∃o j, Native.Run C (env C u weights) (loaded T front back)
      (state C H (pack x X front.length)) (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤22400*(u.n*u.n) ∧ u.right (reveal o) :=by
  have pos:=h.limits.2.1
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n pos
  obtain ⟨A,k,e,le,next,a,_,_⟩:=loadAt C weights h src pre (space.down (by omega))
  obtain ⟨o,j,t,z,lim,valid⟩:=finish (front:=leadLow front) (no:=landing T (leadLow front))
    (back:=Roster.resume++(Roster.rollAt (endPC T (leadLow front))++back))
    C weights a empty next (space.down (by omega)) done
  exact ⟨o,_,e.append t,z,by omega,valid⟩

#print axioms loadedIssue
#print axioms loadedFinish
end WordRAM.FieldCPU.Gift

