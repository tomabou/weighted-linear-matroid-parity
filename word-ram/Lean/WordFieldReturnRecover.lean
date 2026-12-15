import WordFieldReturnPair
import WordGaugeAlumni
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat → Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}


open WordRelative.Source

variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}



open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {R L:Nat} {H B:File b}



open Tint.Alumni (vacantE vacant)
variable {v d₀:Nat} {xs:List Nat}

/-- Exact three signed cells of Sweep.Pocket.Stored, without a dependency
on the rest of the sweep code. -/
structure SavedDims (h:Mem b) (R L n:Nat):Prop where
  first:get h .gram 29 0 0=R
  next:get h .gram 29 0 1=L
  last:get h .gram 29 0 2=n

def storedAt (k:Nat):Expr:=.load .gram (lit 29) .zero (lit k)

theorem carried (s:SavedDims h R L n) (c:Small b 66)
    (e:Tint.Entry.Delta h out):SavedDims out R L n:=by
  have f:=e.gr 29 (c.down (by decide)) 0 small_zero (.inl (by decide))
  exact ⟨(f _).trans s.first,(f _).trans s.next,(f _).trans s.last⟩

def resume:List Code:=[
 .compute false .blk (.reg .tj),.compute false .dig (.reg .tj),.compute false .hit (.reg .width),
 .compute false .tj vacantE,
 .compute false .blocks (storedAt 0),
 .compute false .width (storedAt 1)]

theorem resumeAt (front tail:List Code) (room:Small b (front.length+5))
    (a:Trail.Args H.env N v r p) (pr:Present H.main N xs) (cover:∀i∈xs,i<N)
    (poc:SavedDims H.main R L n):
    ∃Y cost,Run codec I (front++resume++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+6))) cost ∧ cost≤145+34*N ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ Const Y.env ∧
      atReg Y.env .blocks R ∧ atReg Y.env .width L ∧ atReg Y.env .blk r ∧ atReg Y.env .hit p ∧
      atReg Y.env .dig r ∧ atReg Y.env .tj (Desk.spare xs) ∧ atReg Y.env .terms N:=by
  have entry (t:Nat) (mt:t<6):=WordBootCell.embedded front resume tail t mt
  have space (t:Nat) (mt:t<6):=room.down (show front.length+t≤front.length+5 by omega)
  let A:=save H .blk r
  let B:=save A .dig r
  let C:=save B .hit p
  let D:=save C .tj (Desk.spare xs)
  let E:=save D .blocks R
  let Y:=save E .width L
  have c:Const C.env:=⟨a.one,a.neg,a.space⟩
  have d:Const D.env:=⟨a.one,a.neg,a.space⟩
  have e:Const E.env:=⟨a.one,a.neg,a.space⟩
  obtain ⟨q,f,lim⟩:=vacant c (show atReg C.env .terms N from a.len) pr cover
  have ss:Small b (Desk.spare xs):=a.len.small.down (WordOrbit.Packed.spare cover)
  have g:Eval D.main D.env (storedAt 0) R 62:=by
    rw [←poc.first]
    exact .load (d.literal _ (by decide)) .zero (d.literal _ (by decide))
  have h:Eval E.main E.env (storedAt 1) L 64:=by
    rw [←poc.next]
    exact .load (e.literal _ (by decide)) .zero (e.literal _ (by decide))
  have fs:Fits b R:=by rw [←poc.first];exact Subtype.property _
  have ft:Fits b L:=by rw [←poc.next];exact Subtype.property _
  have r0:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=H) (r:=.blk) (space 0 (by decide))
    (entry 0 (by decide)) (var_read a.sender) a.sender.fit
  have r1:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (r:=.dig) (space 1 (by decide))
    (entry 1 (by decide)) (var_read a.sender) a.sender.fit
  have r2:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=B) (r:=.hit) (space 2 (by decide))
    (entry 2 (by decide)) (var_read a.stop) a.stop.fit
  have r3:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=C) (r:=.tj) (space 3 (by decide))
    (entry 3 (by decide)) f (nat_fits ss)
  have r4:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=D) (r:=.blocks) (space 4 (by decide))
    (entry 4 (by decide)) g fs
  have r5:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=E) (r:=.width) (space 5 (by decide))
    (entry 5 (by decide)) h ft
  exact ⟨Y,_,.more r0 (.more r1 (.more r2 (.more r3 (.more r4 (.one r5))))),by omega,rfl,rfl,
    ⟨a.one,a.neg,a.space⟩,ownEnv D .blocks fs,ownEnv E .width ft,ownEnv H .blk a.sender.fit,
    ownEnv B .hit a.stop.fit,ownEnv A .dig a.sender.fit,ownEnv C .tj (nat_fits ss),a.len⟩

#print axioms carried
#print axioms resumeAt
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
