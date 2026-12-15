import PortChartEscrowResolve

/-! Each live maximal bud is anchored in its own block. This is enough for a disjoint coefficient-slot oracle, without referring to a future contact. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
variable {w : Books P} {δ : Lex P}

def owns (a : Desk F P) (mark : Nat→Option Nat) (i d : Nat) :=
  i≠d ∧ mark (a.s.g.block i)=some d

namespace owns

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem unique (i e f : Nat) (x : owns a mark i e) (y : owns a mark i f) : e=f :=
  Option.some.inj (x.2.symm.trans y.2)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem donor (h : Network u a mark w) (x : owns a mark i d) (e : Nat) :
    ¬owns a mark d e := by
  intro y
  have key := (h.marks _ _ x.2).2.1
  exact y.1 (Option.some.inj (x.2.symm.trans ((congrArg mark key.symm).trans y.2)))

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem anchored (h : Network u a mark w) (x : mark k=some d) (e : Nat) :
    ¬owns a mark d e := by
  intro y
  have key := (h.marks _ _ x).2.1
  exact y.1 (Option.some.inj (x.symm.trans ((congrArg mark key.symm).trans y.2)))

#print axioms donor
#print axioms anchored
end owns
end Exit
end PortChart
