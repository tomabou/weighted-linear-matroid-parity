import ParityPrice
import ParityProgressStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The signed perturbation digits of every split line at initialization. -/
namespace ParityPriceDigits
open Lean.Grind ParityCode ParityPrice ParityPad ParityCollision ParityDefect
  ParityGuard ParityDecode ParityBud

variable {P F : Type} (u : Input F P)

def count := u.g + u.m/2

theorem listed : lines u = (List.range (count u)).map pair := by
  rw [lines,Input.G,extra,←List.map_append,List.range_eq_range',List.range_eq_range']
  have := List.range'_append_1 (s:=0) (m:=u.g) (n:=u.m/2)
  rw [Nat.zero_add] at this
  rw [this]; rfl

theorem paired (e : Nat × Nat) (h : e ∈ lines u) :
    ∃ i, i < count u ∧ e = pair i := by
  rw [listed] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp hi,rfl⟩

theorem axis (j : Nat) (h : j ∈ ends (lines u)) : j/2 < count u := by
  rw [listed,List.range_eq_range',labels] at h
  obtain ⟨i,_,_⟩ := List.mem_range'.mp h
  omega

def role (B : List Nat) (j : Nat) : Role :=
  if j/2 < count u ∧ single B (pair (j/2)) = true then .plus else .idle

theorem active {B : List Nat} {j : Nat} :
    role u B j = .plus ↔ j/2 < count u ∧ single B (pair (j/2)) = true := by
  simp [role]

def sign (B : List Nat) (j : Nat) : Int := if j ∈ B then -1 else 1

def digits (B : List Nat) (j i : Nat) := if i = j/2 then sign B j else (0 : Int)

theorem digit (i n k : Nat) (a : Int) (hi : i < n) :
    ParityRoute.code (fun l => if l=k+i then a else 0) (List.range' k n) =
      a * 32^i := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ,ParityRoute.code]
    cases i with
    | zero =>
      rw [Nat.add_zero,if_pos rfl,ParityChain.code_zero _ _ (by
        intro j hj
        obtain ⟨_,_,_⟩ := List.mem_range'.mp hj
        rw [if_neg (by omega)])]
      simp
    | succ i =>
      rw [if_neg (by omega),show k+i.succ=k+1+i by omega,ih i (k+1) (by omega),Int.pow_succ]
      simp only [Int.zero_add,Int.mul_comm,Int.mul_left_comm]

theorem digit_code {B : List Nat} {j : Nat} (hj : j/2 < count u) :
    ParityRoute.code (digits B j) (List.range (count u)) = sign B j * 32^(j/2) := by
  rw [List.range_eq_range']
  have d := digit _ _ 0 (sign B j) hj
  rw [Nat.zero_add] at d
  exact d

variable [IntModule P] [LE P] (sc : Scalars P)

section Positive
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem pos (n : Nat) : 0 < ((n : Int)+1) • sc.unitW := by
  have p := sc.positive
  induction n with
  | zero => rw [Int.ofNat_zero,Int.zero_add,IntModule.one_zsmul]; grind
  | succ n ih =>
    rw [Int.natCast_succ,IntModule.add_zsmul,IntModule.one_zsmul]; grind

theorem monotone (a b : Int) (h : a < b) : a • sc.unitW < b • sc.unitW := by
  have q := pos sc (b-a-1).toNat
  rw [show ((b-a-1).toNat : Int)+1=b-a by omega,IntModule.sub_zsmul] at q
  grind

theorem inject (a b : Int) (h : a • sc.unitW = b • sc.unitW) : a = b := by
  by_cases e : a < b
  · have := monotone sc a b e; grind
  by_cases f : b < a
  · have := monotone sc b a f; grind
  omega

theorem tag_eq {i j : Nat} (h : tag sc i = tag sc j) : i = j := by
  have e := inject sc _ _ h
  by_cases l : i < j
  · have k := Int.pow_lt_pow_of_lt (a:=32) (by decide) l
    omega
  by_cases r : j < i
  · have k := Int.pow_lt_pow_of_lt (a:=32) (by decide) r
    omega
  omega
end Positive

variable [DecidableLE P]

def initial (B : List Nat) : Frame Nat Nat (Lex P) :=
  ⟨fun j => j/2,fun j => decide (j ∈ B),role u B,signed B (cost (weight u sc) (half sc))⟩

theorem tag_cost (j : Nat) :
    (cost (weight u sc) (half sc) j).aux = sc.half (tag sc (j/2)) := by
  change sc.half (tag sc (2*(j/2)/2)) = _
  rw [show 2*(j/2)/2=j/2 by omega]

theorem encoded (B : List Nat) (j : Nat) :
    ((initial u sc B).h j + (initial u sc B).h j).aux =
      (sign B j * 32^(j/2)) • sc.unitW := by
  let a := cost (weight u sc) (half sc) j
  have h : a.aux + a.aux = tag sc (j/2) := by
    rw [show a.aux = _ from tag_cost u sc j]; exact sc.halves _
  change (signed B (cost (weight u sc) (half sc)) j).aux + (signed B (cost (weight u sc) (half sc)) j).aux = _
  rw [signed,sign]
  split
  · rw [Int.neg_mul,Int.one_mul,IntModule.neg_zsmul]
    change -a.aux + -a.aux = -tag sc (j/2)
    grind
  · rw [Int.one_mul]
    exact h

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem strict_pair {i j : Nat}
    (h : cost (weight u sc) (half sc) i = cost (weight u sc) (half sc) j) : i/2 = j/2 := by
  have e := congrArg Lex.aux h
  rw [tag_cost,tag_cost] at e
  apply tag_eq sc
  exact (sc.halves _).symm.trans ((congrArg (fun v => v+v) e).trans (sc.halves _))

theorem separate {B : List Nat} {i j : Nat} (hi : i ∈ B) (hj : j ∉ B)
    (e : (initial u sc B).h i + (initial u sc B).h j = 0) : i/2 = j/2 := by
  simp only [initial,signed,if_pos hi,if_neg hj] at e
  exact strict_pair u sc (by grind)

#print axioms listed
#print axioms paired
#print axioms axis
#print axioms active
#print axioms digit
#print axioms digit_code
#print axioms pos
#print axioms monotone
#print axioms inject
#print axioms tag_eq
#print axioms tag_cost
#print axioms encoded
#print axioms strict_pair
#print axioms separate
end ParityPriceDigits
