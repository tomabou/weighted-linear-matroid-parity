import WordGaugeBitmapWalk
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


def matchAt (c:Cursor sc u) (name:Nat→Nat) (col:Bool) (l i:Nat):=
  decide (name i=l) && decide (Decode.side (src c).front i=col.toNat)
def left (c:Cursor sc u) (name:Nat→Nat) (col:Bool) (l i:Nat):=
  turns (src c) i && matchAt c name col l i
def used (c:Cursor sc u) (name:Nat→Nat) (col:Bool) (l j:Nat) (z:Bool):=
  matchAt c name col l (prior c (side c j z))
def right (c:Cursor sc u) (name:Nat→Nat) (col:Bool) (l j:Nat):=
  decide (baseRow c j≠0) && (used c name col l j false || used c name col l j true)

theorem answer (c:Cursor sc u) (name:Nat→Nat) (col:Bool) (l:Nat):
    l∈(axes (src c) col).map name ↔
    (∃i<span u,left c name col l i=true) ∨ ∃j<totalC c,right c name col l j=true:=by
  have ok:(src c).Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  have pred (j:Nat):right c name col l j=true ↔ baseRow c j≠0 ∧
      ∃ z:Bool,name (prior c (side c j z))=l ∧
        Decode.side (src c).front (prior c (side c j z))=col.toNat:=by
    simp [right,used,matchAt,Bool.exists_bool]
  rw [List.mem_map]
  simp only [oriented ok,walk c,pred,left,Bool.and_eq_true,matchAt,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨(⟨hi,g⟩|⟨j,mj,hit,z,eq⟩),sd⟩,nm⟩
    · exact .inl ⟨i,hi,g,nm,sd⟩
    exact .inr ⟨j,mj,hit,z,by rw [eq];exact ⟨nm,sd⟩⟩
  rintro (⟨i,hi,g,nm,sd⟩|⟨j,mj,hit,z,nm,sd⟩)
  · exact ⟨i,⟨.inl ⟨hi,g⟩,sd⟩,nm⟩
  exact ⟨_,⟨.inr ⟨j,mj,hit,z,rfl⟩,sd⟩,nm⟩
#print axioms answer

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
