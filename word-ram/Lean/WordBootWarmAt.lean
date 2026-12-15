import WordBootWarmCode

/-! Link the warm phase to a symbolic code prefix before instantiating it
with the large generated stencil. This keeps definitional equality from
having to normalize the startup instruction list. -/
namespace WordBootWarmAt
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Salary.Opening (warm charge free dirAt)
open WordRelative.Source (boot seed Good)
open WordAudit (blockWidth)
open PortController (grand)
open TensorBlocks (Table)

set_option maxRecDepth 4000
set_option maxHeartbeats 500000

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] {u : Input F P} {sc : Scalars P} {T : Table} {C : Codec F f}
  {I : InputROM b f}

theorem segment (head tail q : List Code) (p : Nat)
    (len : head.length=p) (same : q=head++warm p++tail)
    {x : Ctrl F P} {Y : Tape F} {H : File b} (pc : Small b (p+54))
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W K : Nat}
    (base : WordBootBasis.Ready ok w K H) (correct : WordBootWeightSpec.weightsOK u sc w)
    (bounded : ∀j<u.g,(w j).natAbs≤W) (cap : 3*(2*(u.g*W)+2)≤K)
    (room : Small b (9*grand u)) (space : Small b 66)
    (safe : Linear.RoomFor b 7 4 K (blockWidth (grand u)) 2 1) :
    ∃ D j, Run C I q (state C H (pack x Y p)) (.step (state C D (pack x Y (p+55)))) j ∧
      j≤charge u ∧ Birth.First ok w K D ∧
      WordRAM.Native.Low32.Salary.Cash.Live sc D.main (grand u) (free u) (seed ok).x (dirAt u) := by
  subst q
  subst p
  let σ := lower b C (pack x Y head.length)
  obtain ⟨D,j,s,h,go,live⟩ := WordRAM.Native.Low32.Salary.Opening.full
    (C:=C) (I:=I) (σ:=σ) head tail pc ok base correct bounded cap room space safe
  have e : atPC σ H head.length = state C H (pack x Y head.length) := rfl
  have f : atPC σ D (head.length+55) = state C D (pack x Y (head.length+55)) := rfl
  rw [e,f] at s
  exact ⟨D,j,s,h,go,live⟩

#print axioms segment
end WordBootWarmAt
