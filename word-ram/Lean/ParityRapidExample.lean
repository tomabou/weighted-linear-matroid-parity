import ParityBeginning

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ParityRapidExample
open Lean.Grind ParityCode ParityBeginning ParityCollision
def half : Scalars Rat := ⟨1,fun r => r/2,by decide,by intro r; grind⟩
def u : Input Rat Rat := ⟨4,3,fun i j =>
  if i = (if j<3 then j else if j=3 then 2 else 3) ∨ (j=5 ∧ i=2) then 1 else 0,
  fun n => if n=0 then -1 else if n=1 then 1 else 3⟩
def out (u : Input Rat Rat) : Option Answer := match run u half with
  | .solved a => some a
  | _ => none
def stats (u : Input Rat Rat) := (first u half).map (fun t => (t.B,
   ParityDefect.defect t.B (lines u),ParityPriceMotion.cuts u t,
   (ParityPriceRun.step u half t).map (fun x => (x.main,x.aux,ParityRapid.choose u half t x))))
set_option maxRecDepth 20000
def expected (u : Input Rat Rat) : Bool :=
  match stats u with
  | some (B,k,cuts,some (p,q,some (i,j))) => decide (B=[0,1,2,4]) && decide (k=2) &&
    decide (cuts=[1,2]) && decide (p=1/2) && decide (q=248) && decide (i=2) && decide (j=5)
  | _ => false
theorem path : expected u = true := by decide +kernel

theorem picked : out u = some (some [(0,1),(4,5)]) := by decide +kernel

theorem optimum : u.right (some [(0,1),(4,5)]) := by
  have a := picked
  unfold out at a
  cases e : run u half <;> simp [e] at a
  exact (ParityBeginning.sound u half (a ▸ e)).2

#print axioms path
#print axioms picked
#print axioms optimum
end ParityRapidExample
