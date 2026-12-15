import PortChartPositioned
import PortPriceClass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! No-carry argument for a putative tie of two falling buds.
A wheel digit is at most 4 in absolute value, a forest digit at most
2. Hence this integer code comparison has residual at most 16 in
each place, strictly smaller than its radix 32. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


namespace Deadlines
open ParityPriceRead (Enc)
open ParityRoute (code small)
open PortChart.Street
variable {a₁ a₂ f g σ : Nat→Int} {ls : List Nat}

theorem readDifference (h : small σ) (m : Wheel.Packed σ a₁)
    (n : Wheel.Packed σ a₂) (mf : small f) (mg : small g)
    (eq : code a₁ ls - code a₂ ls = 2 * (code f ls - code g ls)) (mem : i∈ls) :
    a₁ i - a₂ i = 2 * (f i - g i) := by
  induction ls with
  | nil => contradiction
  | cons j l ih =>
    rw [ParityRoute.code,ParityRoute.code,ParityRoute.code,ParityRoute.code] at eq
    have bound := h j
    have pos := m j
    have neg := n j
    have near : -4≤a₁ j ∧ a₁ j≤4 ∧ -4≤a₂ j ∧ a₂ j≤4 := by omega
    have low := mf j
    have high := mg j
    rcases List.mem_cons.mp mem with rfl|mem
    · omega
    exact ih (by omega) mem

theorem eraseOrigin {x y τ : Lex P} {A B X Y : Int}
    (a : Enc sc (x+x) A) (b : Enc sc (y+y) B)
    (f : Enc sc (x-τ) X) (g : Enc sc (y-τ) Y) :
    A-B=2*(X-Y) := by
  have p := ParityPriceRead.add sc a (ParityPriceRead.neg sc b)
  have q := ParityPriceRead.add sc f (ParityPriceRead.neg sc g)
  have r := ParityPriceRead.add sc q q
  rw [show (x-τ + -(y-τ)) + (x-τ + -(y-τ))=(x+x)+ -(y+y) by grind] at r
  have := (ParityPriceRead.decode sc p).symm.trans (ParityPriceRead.decode sc r)
  omega

theorem noCommonDigit {x y τ : Lex P} {B : List Nat}
    (m : Wheel.Packed (ForestLine.coeff B) a₁) (n : Wheel.Packed (ForestLine.coeff B) a₂)
    (mf : small f) (mg : small g)
    (a : Enc sc (x+x) (code a₁ ls)) (b : Enc sc (y+y) (code a₂ ls))
    (p : Enc sc (x-τ) (code f ls)) (q : Enc sc (y-τ) (code g ls))
    (mem : i∈ls)
    (once : a₁ i=ForestLine.coeff B i) (silent : a₂ i=0)
    (normal : f i=0 ∨ f i=ForestLine.coeff B i) (absent : g i=0) : False := by
  have size : small (ForestLine.coeff B) := by
    intro j
    unfold ForestLine.coeff ParityGrowth.sign
    split<;>decide
  have eq := readDifference size m n mf mg (eraseOrigin a b p q) mem
  have live : ForestLine.coeff B i≠0 := by
    unfold ForestLine.coeff ParityGrowth.sign
    split<;>decide
  omega

#print axioms readDifference
#print axioms eraseOrigin
#print axioms noCommonDigit
end Deadlines
end PortChart.Exit
