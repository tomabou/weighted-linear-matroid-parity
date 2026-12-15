import ParityPriceDigits

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An observer of the price registers, not a machine instruction. When the
doubled auxiliary coordinate is an integer multiple of the unit, return
its unique coefficient. Outside that domain the value defaults to zero.
-/
namespace ParityPriceRead
open Lean.Grind ParityCode ParityPrice ParityPriceDigits ParityDecode

variable {P F : Type} [IntModule P] [LE P] (u : Input F P) (sc : Scalars P)

def Enc (x : Lex P) (z : Int) := (x+x).aux = z • sc.unitW

noncomputable def read (x : Lex P) : Int := by
  classical
  exact if h : ∃ z, Enc sc x z then Classical.choose h else 0

theorem neg {x : Lex P} {z : Int} (h : Enc sc x z) : Enc sc (-x) (-z) := by
  change x.aux+x.aux = _ at h
  change -x.aux + -x.aux = _
  rw [IntModule.neg_zsmul,←h]
  grind

theorem add {x y : Lex P} {z w : Int} (hx : Enc sc x z) (hy : Enc sc y w) :
    Enc sc (x+y) (z+w) := by
  change x.aux+x.aux = _ at hx
  change y.aux+y.aux = _ at hy
  change (x.aux+y.aux)+(x.aux+y.aux) = _
  rw [IntModule.add_zsmul,←hx,←hy]
  grind

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem decode {x : Lex P} {z : Int} (h : Enc sc x z) : read sc x = z := by
  rw [read,dif_pos (show ∃ n, Enc sc x n from ⟨_,h⟩)]
  exact inject sc _ _ ((Classical.choose_spec (show ∃ n, Enc sc x n from ⟨_,h⟩)).symm.trans h)

theorem negative (x : Lex P) : read sc (-x) = -read sc x := by
  by_cases h : ∃ z, Enc sc x z
  · obtain ⟨z,hz⟩ := h
    rw [decode sc hz,decode sc (neg sc hz)]
  have g : ¬∃ z, Enc sc (-x) z := by
    rintro ⟨z,hz⟩
    have := neg sc hz
    rw [show - -x = x by grind] at this
    exact h ⟨_,this⟩
  rw [read,read,dif_neg h,dif_neg g]
  rfl

theorem shift {x y μ : Lex P} {z w : Int}
    (hx : Enc sc (x+μ) z) (hy : Enc sc (y+μ) w) (tight : x+y=0) :
    read sc (x+μ) + read sc (y+μ) = read sc (μ+μ) := by
  have h := add sc hx hy
  rw [show (x+μ)+(y+μ)=μ+μ by grind] at h
  rw [decode sc hx,decode sc hy,decode sc h]

variable [DecidableLE P]
theorem value (x : Nat) (h : x/2 ∈ List.range (u.g+u.m/2)) :
    read sc (cost (weight u sc) (half sc) x) =
      ParityRoute.code (fun i => if i=x/2 then 1 else 0) (List.range (u.g+u.m/2)) := by
  have d := digit _ _ 0 1 (List.mem_range.mp h)
  rw [Nat.zero_add,Int.one_mul,←List.range_eq_range'] at d
  rw [d]
  apply decode
  change (cost (weight u sc) (half sc) x).aux + (cost (weight u sc) (half sc) x).aux = _
  rw [tag_cost,sc.halves]
  rfl

theorem source (B : List Nat) (x : Nat) (h : x/2 < count u) :
    read sc ((initial u sc B).h x) =
      ParityRoute.code (digits B x) (List.range (count u)) := by
  rw [digit_code u h]
  exact decode sc (encoded u sc B x)

#print axioms neg
#print axioms add
#print axioms decode
#print axioms negative
#print axioms shift
#print axioms value
#print axioms source
end ParityPriceRead
