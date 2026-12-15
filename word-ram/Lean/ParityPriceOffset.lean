import ParityPriceEvent

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The common translation at the first event. A leading zero digit
lets us use an integral observer even for a half-integral event. -/
namespace ParityPriceOffset
open Lean.Grind ParityCode ParityPrice ParityPriceDigits ParityPriceRead
  ParityGuard ParityPriceEvent

variable {P F : Type} [IntModule P] [LE P] (u : Input F P) (sc : Scalars P)
  (sc' : Scalars P)

section Refine
variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]

def refineUnit (sc : Scalars P) : Scalars P where
  unitW := sc.half sc.unitW
  half := sc.half
  positive := by
    intro h
    apply sc.positive
    have e := sc.halves sc.unitW
    grind
  halves := sc.halves

def tiny (sc : Scalars P) : Scalars P :=
  refineUnit (refineUnit (refineUnit (refineUnit (refineUnit sc))))

theorem scaled : sc.unitW = (32 : Int) • (tiny sc).unitW := by
  let a := sc.half sc.unitW
  let b := sc.half a
  let c := sc.half b
  let d := sc.half c
  change sc.unitW = (32:Int) • sc.half d
  have ea : a+a = sc.unitW := sc.halves _
  have eb : b+b = a := sc.halves _
  have ec : c+c = b := sc.halves _
  have ed : d+d = c := sc.halves _
  have ee := sc.halves d
  grind

end Refine

variable [DecidableLE P]

theorem origin (scaled : sc.unitW = (32:Int) • sc'.unitW) (B : List Nat) (x : Nat) :
    Enc sc' ((initial u sc B).h x) (32 * (sign B x * 32^(x/2))) := by
  unfold Enc
  rw [encoded,scaled,←IntModule.mul_zsmul,Int.mul_comm _ 32]

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] [Field F] [DecidableEq F]
  {t : ParityInit.Table Nat F} {δ : Lex P}

theorem time (e : Event u sc t δ) (sc' : Scalars P)
    (scaled : sc.unitW = (32 : Int) • sc'.unitW) : ∃ z, Enc sc' δ z := by
  obtain ⟨i,j,_,h,_⟩ := e.first.1.resolve_left (by simp [ParityProgressNext.limit])
  let x := (initial u sc t.B).h i + (initial u sc t.B).h j
  obtain ⟨z,hz⟩ : ∃ z, Enc sc x z :=
    ⟨_,ParityPriceRead.add sc (encoded u sc _ _) (encoded u sc _ _)⟩
  have ht : ∃ k, Enc sc (δ+δ) k := by
    unfold deadline at h
    dsimp only at h
    split at h
    · exact ⟨z,by rw [←h]; exact hz⟩
    · exact ⟨z+z,by rw [←h]; exact ParityPriceRead.add sc hz hz⟩
  obtain ⟨k,hk⟩ := ht
  refine ⟨k*16,?_⟩
  change (δ.aux+δ.aux)+(δ.aux+δ.aux) = k • sc.unitW at hk
  have m : k • sc.unitW = (k*16) • sc'.unitW + (k*16) • sc'.unitW := by
    rw [scaled,←IntModule.mul_zsmul,←IntModule.add_zsmul]
    congr 1
    omega
  rw [m] at hk
  change δ.aux+δ.aux = _
  grind

#print axioms scaled
#print axioms origin
#print axioms time
end ParityPriceOffset
