import WordRosterFlow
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

theorem expense (u : Input F P) (k l : Nat) (pos : 1≤u.n) (g : grand u≤2*u.n)
    (size : PortController.span u≤4*u.n) (cuts : k≤4*u.n) (axes : l≤12*u.n) :
    8484*u.n+Roster.tariff u k l≤60000*(u.n*u.n) := by
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n pos
  have mul {a b c d n : Nat} (x : a≤c*n) (y : b≤d*n) : a*b≤(c*d)*(n*n):=by
    apply Nat.le_trans (Nat.mul_le_mul x y)
    rw [Nat.mul_assoc, Nat.mul_left_comm n,←Nat.mul_assoc]
  have v₁:=mul (show 180+265*PortController.span u≤1240*u.n by omega) cuts
  have v₂:=mul (show 177+544*PortController.span u≤2353*u.n by omega) cuts
  have v₃:=mul (show 7+196*(grand u+1)≤595*u.n by omega) (show l+1≤13*u.n by omega)
  have v₄:=mul cuts (show 4+l*77+3≤931*u.n by omega)
  unfold Roster.tariff Roster.charge Carry.Switch.Residual.fee Carry.fee Ingest.charge Ingest.fee Ingest.cost
  rw [show 1+2*4+1+(1+2*1+1+1)+58+1+3=77 from rfl]
  omega

theorem upper (en : Enabled T sc u (contactAt c).x) (busy : 0<(after c).debt u) :
    8484*u.n+Roster.tariff u (after c).book.cs.length (axes (after c)).length≤60000*(u.n*u.n) := by
  have valid:=en.reached.renew busy
  obtain ⟨ok,_,_,_,_,act⟩:=valid.authorized
  have dim : (axes (after c)).length≤6*grand u:=(ok.state.bounded act).2
  have eq:=PortController.totalColumns u en.even
  have card:=(Roster.dims c).2
  have legal:=en.legal
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have cnt : ParityPriceDigits.count u≤u.n:=by have:=legal.2.1;unfold ParityPriceDigits.count Input.n at *;omega
  have g : grand u≤2*u.n:=by have:=legal.2.1;unfold grand;omega
  exact expense _ _ _ pos g (by omega) (by omega) (by omega)

theorem coldPrefix (T : TensorBlocks.Table) (front back : List Code) :
    ∃ suffix,cycleAt T front back=front++suffix := by
  obtain ⟨tail,h⟩:=prep T front (landing T front) (Roster.resume++back)
  rw [cycleAt,h,lead]
  exact ⟨args++(grant (front++args).length++tail),by simp only [List.append_assoc]⟩

def restarted (T : TensorBlocks.Table) (front : List Code) := prefixAt T front++Roster.resume

theorem endEq (T : TensorBlocks.Table) (front : List Code) :
    (restarted T front).length=endPC T front := by
  rw [restarted,List.length_append,Roster.resumeLength,prefixLen];rfl

theorem tailEq (T : TensorBlocks.Table) (front back : List Code) :
    cycleAt T front back=restarted T front++back:=cycleEq T front back

#print axioms upper
#print axioms coldPrefix
#print axioms endEq
end WordRAM.FieldCPU.Gift

