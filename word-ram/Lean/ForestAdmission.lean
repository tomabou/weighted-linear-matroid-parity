import ForestDecision

/-!
A single external record for *every* successful augmentation. The record
contains only the ordered axis, gate, table and dual arrays. Correctness
of a matching, inverse and prepared prices is not assumed in its
admission test. Those witnesses follow from the previous trace.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBridge ParityPad
  ParityDefect ParityCollision ParityLoop ParityInvariant
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {B D : List Nat}

namespace Proposal
variable {a : Proposal F (Lex P)}

def Admitted (u : Input F P) (sc : Scalars P) (a : Proposal F (Lex P)) :=
  ∃ B D, ∃ z : Collision u B D (Lex P), a = extract z ∧
    Basis (matrix u) u.rows B ∧ Trace u sc (drop P) z

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem admitBoard {z : Collision u B D (Lex P)} (h : a = extract z)
    (base : Basis (matrix u) u.rows B) (trace : Trace u sc (drop P) z) :
    Admitted u sc a := ⟨B,D,z,h,base,trace⟩

#print axioms admitBoard

namespace Admitted
variable (h : Admitted u sc a)
include h

omit [LT P] [Std.LawfulOrderLT P] in
theorem updates :
    Basis (matrix u) u.rows a.B' ∧
    defect a.B (lines u) = defect a.B' (lines u) + 2 := by
  obtain ⟨_,_,z,rfl,b,_⟩ := h
  exact ⟨(update z b).1.1,(update z b).2.2⟩

omit [LT P] [Std.LawfulOrderLT P] in
theorem follows :
    ∃ z : Collision u a.B a.B' (Lex P), a = extract z ∧
      Trace u sc (drop P) z ∧ After z ∧ Carried z ∧
      Nonempty (ParityInvariantCarry.Follow u sc (drop P) z) := by
  obtain ⟨_,_,z,rfl,b,t⟩ := h
  exact ⟨z,rfl,t,(update z b).1,preserve z b (guarded t),ParityInvariantCarry.next t b⟩

theorem terminal (done : defect a.B' (lines u) = 0) :
    Approved u (result u sc a.B') ∧ u.right (result u sc a.B') := by
  obtain ⟨_,_,z,rfl,b,t⟩ := h
  exact ParityLoop.exit sc (drop P) _ (ParityInvariant.close t done) b done

#print axioms updates
#print axioms follows
#print axioms terminal

end Admitted
end Proposal

variable {e : Ticket F P}

theorem Crossed.admitted (cert : Certified u sc e) (d : Crossed u sc e) :
    Proposal.Admitted u sc (e.board u) := by
  obtain ⟨z,h,_,t,_⟩ := d.real
  exact Proposal.admitBoard h cert.pending.1.basis t

#print axioms Crossed.admitted

end ForestLine.Executable
