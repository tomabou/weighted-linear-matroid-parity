import WordRepackFirst

namespace WordBootRosterAt
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordRAM.FieldCPU (Start state)
open WordRAM.Native.Repack.Active (Directory firstCode)
open WordRelative.Source (Good boot seed)
open RollCode (pack Tape)
open PortController (grand span)
open TensorBlocks (Table)

set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] {u : Input F P} {sc : Scalars P} {T : Table} {C : Codec F f} {I : InputROM b f}

def slot : Code := .execute false firstCode

theorem segment (head back prog : List Code) (p : Nat) (len : head.length=p)
    (code : prog=head++[slot]++back) {x : Ctrl F P} {Y : Tape F} {H : File b}
    (pc : Small b p) (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {K j : Nat} {S : Nat→Nat}
    (ready : Birth.First ok w K H)
    (cash : Low32.Salary.Cash.Live sc H.main (grand u) j (seed ok).x S) :
    ∃ B, Run C I prog (state C H (pack x Y p)) (.step (state C B (pack x Y (p+1)))) (5+(span u+1)*49) ∧
      Birth.First ok w K B ∧ Low32.Salary.Cash.Live sc B.main (grand u) j (seed ok).x S ∧
      Directory B.main (fun i=>Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (Birth.shift (grand u)+grand u+span u) := by
  subst prog
  subst p
  let σ := lower b C (pack x Y head.length)
  obtain ⟨B,r,first,live,dir,_,_,_⟩ := Repack.Active.first (C:=C) (I:=I) (σ:=σ)
    head back pc ok ready cash
  have e : atPC σ H head.length = state C H (pack x Y head.length) := rfl
  have f : atPC σ B (head.length+1) = state C B (pack x Y (head.length+1)) := rfl
  rw [e,f] at r
  exact ⟨B,r,first,live,dir⟩

theorem Start.next {prog : List Code} {x : Ctrl F P} {Y : Tape F} {pc B : Nat}
    (pre : Start prog u (pack x Y pc) B) :
    Start prog u (pack x Y (pc+1)) (B+1) :=
  ⟨⟨Nat.add_le_add_right pre.moves.1 _,fun i=>Nat.le_succ_of_le (pre.moves.2 i)⟩,
    Nat.le_succ_of_le pre.prog,Nat.le_succ_of_le pre.rows,Nat.le_succ_of_le pre.pairs,
    Nat.le_succ_of_le pre.columns⟩

#print axioms segment
end WordBootRosterAt
