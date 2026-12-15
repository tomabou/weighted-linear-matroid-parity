import WordGaugeBitmapRepaint
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)

namespace Recover

def offset (slot:Bool):Nat:=if slot then 66 else 12
def stem (T:TensorBlocks.Table) (slot:Bool):Nat:=header T+8+if slot then 1 else 3
def atCell (T:TensorBlocks.Table) (slot:Bool) (u:Input F P):=stem T slot+offset slot*physical u.n
def addrE:=Expr.add (.reg .seen) (.mul (.reg .inner) (.reg .terms))
def grandE:=Expr.add (.mul (lit 3) (.reg .seen))
  (.mul (.reg .scale) (.quot (.reg .terms) (.mul (lit 8) (lit 8))))
variable {slot:Bool}

theorem normal (T:TensorBlocks.Table) (u:Input F P):
    atCell T false u=StencilPivotCursor.key (directory T u.n) (physical u.n)+3:=by
  rw [←regEq];simp [atCell,stem,offset,register];omega
theorem sealed (T:TensorBlocks.Table) (u:Input F P):
    atCell T true u=Seal.slot (directory T u.n) (physical u.n)+1:=by
  simp only [atCell,stem,offset,ite_true,Seal.slot,directory,physical];omega

theorem target (p:atReg ρ .seen (stem T slot)) (e:atReg ρ .inner (offset slot))
    (l:atReg ρ .terms (physical u.n)) (j:Small b (atCell T slot u)):
    Eval h ρ addrE (atCell T slot u) 5:=by
  unfold Small atCell at j
  rw [atCell,Int.natCast_add,Int.natCast_mul]
  exact .add (var_read p) (.mul (var_read e) (var_read l)
    (by rw [←Int.natCast_mul];exact nat_fits (show Small b (offset slot*physical u.n) by unfold Small;omega)))
      (by rw [←Int.natCast_mul,←Int.natCast_add];exact nat_fits j)

theorem dimensions (legal:u.Legal) (even:u.m%2=0) (a:Const ρ)
    (z:atReg ρ .seen (nodes u)) (t:atReg ρ .terms (physical u.n)):
    Eval h ρ grandE (grand u) 49:=by
  have le:=legal.2.1
  have gt:=legal.1
  have m:=t.small
  unfold Small physical at m
  have g:=Eval.mul (h:=h) (a.literal 3 (by decide)) (var_read z)
    (by unfold Fits ParityPriceDigits.count;unfold Input.n at *;omega)
  have d:=Eval.mul (h:=h) (a.literal 8 (by decide)) (a.literal 8 (by decide)) (a.fits (by decide))
  have n:Eval h ρ (.quot (.reg .terms) (.mul (lit 8) (lit 8))) u.n 37:=.quot (var_read t) d
    (by decide) (by unfold physical;omega) (nat_fits (t.small.down (by unfold physical;omega)))
  have y:=Eval.mul (var_read a.neg) n (by unfold Fits;omega)
  have x:=Eval.add g y (by unfold Fits ParityPriceDigits.count;unfold Input.n at *;omega)
  rw [show (3:Int)*↑(nodes u)+(-1)*↑u.n=↑(grand u) by unfold grand ParityPriceDigits.count Input.n;omega] at x
  exact x

def pro (T:TensorBlocks.Table) (slot:Bool):List Code:=[.capture .terms (.reg (header T)),
   .compute false .outer (.reg .hit),.lit .seen (stem T slot),.lit .inner (offset slot),.compute false .hit .zero]
def step (e:Expr) (n:Nat):List Code:=cmds [(16,e)] n
def code (T:TensorBlocks.Table) (slot:Bool) (n:Nat):List Code:=pro T slot ++ (step addrE (n+5)++
    ([.capture .seen (.ptr 16)] ++ (step grandE (n+12) ++ [.compute false .hit (.reg .outer)])))

theorem readSlot (a:Small b p) (sm:Small b 16) (lo:16<p):
    labelAt (WordBootCursor.write σ 16 p) (.ptr 16)=read σ p:=by
  have e:(WordBootCursor.write σ 16 p).ix (idx b 16)=idx b p:=
    Fin.ext ((write_read _ _ a).trans (idx_eq a).symm)
  simp only [labelAt,socket,e]
  exact write_other _ _ sm a (by omega)
#print axioms dimensions
end Recover

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
