import BoardOrigin
import ForestAdmission

/-! Strengthening of the external pre-exchange predicate. It preserves
the same raw proposal type, with no assigned output state or prices. -/
namespace BoardScope
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityPad ParityPrice
  ParityInvariant ForestLine.Executable BoardOrigin
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] {u : Input F P} {sc : Scalars P}
  {a : Proposal F (Lex P)} {B D : List Nat}

def Concrete (u : Input F P) (sc : Scalars P) (a : Proposal F (Lex P)) :=
  ∃ B D, ∃ z : Collision u B D (Lex P), a = Proposal.extract z ∧
    Basis (matrix u) u.rows B ∧ Trace u sc (drop P) z ∧ Scope z

theorem admitted (h : Concrete u sc a) : Proposal.Admitted u sc a := by
  obtain ⟨_,_,z,t,b,p,_⟩ := h
  exact Proposal.admitBoard t b p

theorem introBoard {z : Collision u B D (Lex P)} (same : a = Proposal.extract z)
    (base : Basis (matrix u) u.rows B) (tr : Trace u sc (drop P) z)
    (scope : Scope z) : Concrete u sc a :=
  ⟨_,_,z,same,base,tr,scope⟩

#print axioms admitted
#print axioms introBoard
end BoardScope
