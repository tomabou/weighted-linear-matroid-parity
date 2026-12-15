import WordRosterLookup
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}
open WordGram
open Repack.Active (sources)
variable {M : Nat→Int} {V : Store} {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int}
  {dec : Coord→Option Nat} {R width K : Nat} {G A out : File b}

namespace Previous

open Gather (desc)
open Consult.Roster (Slot)
variable {m₀ : Nat}

open WordBootGate (captureAt captured)
open WordBootWeightInit (litAt)

def openAt : List Code := [.lit .labels 1,.lit .scale (-1),.capture .ti (.reg 16)]
def closeAt : List Code := [.execute false listOld,.compute false .tj (read0 8),
  .capture .ti (.reg 16),.lit .inner 0]
def launch : List Code := openAt++prepare++closeAt
theorem launchLen : launch.length=11:=rfl

theorem prime (front tail : List Code) (space : Small b (front.length+2))
    (rank : atReg file.env .hit u.m) (cnt : labelAt σ (.reg 16)=grand u)
    (idx : Journal.Placed file.main x) (valid : Small b 66)
    (room : Small b (2*span u+2*x.book.cs.length+1)) :
    ∃g,Run C I (front++openAt++tail)
       (atPC σ file front.length) (.step (atPC σ g (front.length+3))) 5 ∧
       g.main=file.main ∧ g.aux=file.aux ∧ g.env .blocks=file.env .blocks ∧
       g.env .width=file.env .width ∧ Cold g x.harvest u := by
  let A:=save file .labels 1
  let B:=save A .scale (-1)
  let D:=save B .ti (grand u)
  have one : Fits b 1:=valid.down (by decide)
  have neg : Fits b (-1):=valid.down (by decide)
  have es (i : Nat) (lt : i<3) := WordBootCell.embedded front openAt tail i lt
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=file) (dst:=.labels)
    (space.down (show front.length+0≤front.length+2 by omega)) (es 0 (by decide)) one
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (space.down (show front.length+1≤front.length+2 by omega)) (es 1 (by decide)) neg
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.ti) (a:=.reg 16)
    space (es 2 (by decide))
  rw [cnt] at t₂
  exact ⟨D,.more t₀ (.more t₁ (.one t₂)),rfl,rfl,rfl,rfl,
    ⟨ownEnv file .labels one,ownEnv A .scale neg,valid⟩,
    rank,ownEnv B .ti (cnt ▸ captured σ (.reg 16)),idx.count,room⟩

theorem bindOld (front tail : List Code) (space : Small b (front.length+3))
    (a : Registers file.env x.harvest u) (r : Ready sc u x)
    (src : Journal.Placed file.main x) (v : Chrono.Index file.main N x.book)
    (rank : atReg file.env .hit u.m) (cnt : labelAt σ (.reg 16)=grand u)
    (br : atReg file.env .blocks R) (bw : atReg file.env .width width)
    (room : Small b (8*grand u+(axes x).length+1)) (dim : (axes x).length≤6*grand u) :
    ∃g fee,Run C I (front++closeAt++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+4))) fee ∧
      fee≤88+168*span u+358*x.book.cs.length ∧ Same file.main g.main 5 8 1 ∧
      g.aux=file.aux ∧ Tape g.main 8 (axes x) ∧
      Header g.env (grand u) (axes x).length u.m R width 0 := by
  obtain ⟨Y,t,e,le,s,tape⟩:=all a r src v
  let A:={file with main:=Y}
  let B:=save A .tj (axes x).length
  let D:=save B .ti (grand u)
  let E:=save D .inner 0
  have es (i : Nat) (lt : i<4) := WordBootCell.embedded front closeAt tail i lt
  have t₀:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=file) (cmd:=listOld)
    (space.down (show front.length+0≤front.length+3 by omega)) (es 0 (by decide)) e
  have size:=nat_fits (room.down (show (axes x).length≤8*grand u+(axes x).length+1 by omega))
  have t₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.tj)
    (space.down (show front.length+1≤front.length+3 by omega)) (es 1 (by decide))
    (read a.toConst (by decide) tape) size
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.ti) (a:=.reg 16)
    (space.down (show front.length+2≤front.length+3 by omega)) (es 2 (by decide))
  rw [cnt] at t₂
  have t₃:=litAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.inner) space (es 3 (by decide)) fits_zero
  exact ⟨E,_,.more t₀ (.more t₁ (.more t₂ (.one t₃))),by omega,s,rfl,tape,
    ⟨a.one,a.neg,a.space⟩,ownEnv B .ti (cnt ▸ captured σ (.reg 16)),ownEnv A .tj size,
    rank,br,bw,ownEnv D .inner fits_zero,room,dim⟩

#print axioms prime
#print axioms bindOld

end Previous

end Roster
end Salary
end WordRAM.Native.Low32

