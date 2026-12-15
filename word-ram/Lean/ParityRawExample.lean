import ParityRaw
import ParityRapidExample

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ParityRawExample
open ParityRapidExample ParityRaw ParityCode ParityBeginning
def small (wrap : Bool) : Input Rat Rat :=
  ⟨4,4,fun i j => if i = (if j < 2 then j else if j < 6 then 1+j/2 else if wrap then 3 else j-4)
    then 1 else 0,fun j => if j=0 then -1 else j⟩
def bigger : Input Rat Rat :=
  ⟨4,4,fun i j => if i = (if j%2=0 then j/2 else if j=3 then 0 else if j=7 then 2 else j/2)
    then 1 else 0,fun j => if j=0 then -1 else j⟩

open ParityBud
theorem legal (wrap : Bool) : (small wrap).Legal := by
  refine ⟨by change 0 < 4; decide,by change 4 ≤ 8; decide,ends [(0,1),(2,4)],?_,?_⟩
  · intro i hi
    simp [ends] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> change _ ∈ ends (List.range 4 |>.map ParityCode.pair) <;> decide
  · apply ParityNo.identity_basis _ _ _ rfl (by decide)
    intro i hi
    simp [ends] at hi
    refine ⟨if i < 2 then i else 1+i/2,?_,?_⟩
    · change _ ∈ List.range 4
      rcases hi with rfl|rfl|rfl|rfl <;> decide
    · intro j hj
      simp [ends] at hj
      cases wrap <;> rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
        decide +kernel

def inspect (u : Input Rat Rat) : Option (List Nat × List Nat × Nat × Nat) := do
  let t ← first u half
  let z ← ParityGrowthSolve.run u half t
  return (route u z,basis u z t,base u z.forest z.x,base u z.forest z.y)

set_option maxRecDepth 20000
theorem counter : inspect (small true) = some ([4,4,6,7],[0,1,2,6,7],2,2) := by decide +kernel
theorem longer : inspect (small false) = some ([2,4,7,6],[0,1,6,7],1,2) := by decide +kernel
theorem not_basis : ¬ ParityBridge.Basis (ParityPad.matrix (small true))
    (small true).rows [0,1,2,6,7] := by
  intro h
  exact (by decide : ¬ [0,1,2,6,7].length = 4) h.1

#print axioms legal
#print axioms counter
#print axioms longer
#print axioms not_basis
end ParityRawExample
