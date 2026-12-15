import BoardDisburse
/-! The inner face of every named gate in a normalized physical shelf. -/
namespace PortChart.Exit
open Lean.Grind ForestLine.Executable
open ForestLine (Touch)
variable {F P : Type} [Field F] {a : Desk F P} {w : Books P}
  {mark : Nat→Option Nat}

def Double (g : ForestLine.Executable.Shelf F) (w : Books P) :=
  ∀ k∈w.cs,∀ i,w.sets k i=true → Touch g.M (w.stalk k) i → i=w.tip k

theorem Double.reserve (v : Double a.shelf w) : Reserve a mark w :=
  fun k m _ _ _ => v k m

theorem Double.empty {g : ForestLine.Executable.Shelf F} (e : w.cs=[]) : Double g w := by simp [Double,e]

#print axioms Double.reserve
#print axioms Double.empty
end PortChart.Exit
