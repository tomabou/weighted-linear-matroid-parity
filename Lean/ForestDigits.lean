import ParityPriceRead

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Recover a sum of two sender signatures from a sum of prices. Only the
auxiliary component matters. A common offset may be arbitrary, including
an unmarked root with no dedicated digit. The list of places need not be
sorted or duplicate-free. For statements about every place, digits outside
the list must vanish.
-/
namespace ForestDigits
open Lean.Grind ParityCode ParityPrice ParityRoute

variable {V D P : Type} {ls : List D} {f g u v : D → Int}

theorem sumCode (hf : small f) (hg : small g) (hu : small u) (hv : small v)
    (h : code f ls + code g ls = code u ls + code v ls) :
    ∀ i ∈ ls, f i + g i = u i + v i := by
  intro i hi
  have e := recover hf hu hv hg ls (by omega) i hi
  omega

variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)

/-- A common translation of a half-integral signature. -/
def aux (root : P) (ls : List D) (f : D → Int) : P :=
  root + sc.half (code f ls • sc.unitW)

theorem shifted {root : P} {x : Lex P} :
    ParityPriceRead.Enc sc (x - ⟨0,root⟩) (code f ls) ↔ x.aux = aux sc root ls f := by
  change (x.aux - root) + (x.aux - root) = code f ls • sc.unitW ↔ _
  unfold aux
  have hr := sc.halves (code f ls • sc.unitW)
  grind

theorem sumAux {root : P} (hf : small f) (hg : small g) (hu : small u) (hv : small v)
    (h : aux sc root ls f + aux sc root ls g = aux sc root ls u + aux sc root ls v) :
    ∀ i ∈ ls, f i + g i = u i + v i := by
  apply sumCode hf hg hu hv
  apply ParityPriceDigits.inject sc
  rw [IntModule.add_zsmul, IntModule.add_zsmul]
  unfold aux at h
  have h₁ := sc.halves (code f ls • sc.unitW)
  have h₂ := sc.halves (code g ls • sc.unitW)
  have h₃ := sc.halves (code u ls • sc.unitW)
  have h₄ := sc.halves (code v ls • sc.unitW)
  grind

/-- Signatures and prices indexed by the same set of senders. -/
structure Data (sc : Scalars P) (digit : V → D → Int) (price : V → Lex P) where
  ls : List D
  root : P
  bound : ∀ x, small (digit x)
  support : ∀ x i, i ∉ ls → digit x i = 0
  height : ∀ x, (price x).aux = aux sc root ls (digit x)

namespace Data
variable {sc : Scalars P} {digit : V → D → Int} {price : V → Lex P}
    (d : Data sc digit price) {a b c e : V}
include d

theorem pairAux (h : (price a).aux + (price b).aux = (price c).aux + (price e).aux) :
    ∀ i, digit a i + digit b i = digit c i + digit e i := by
  rw [d.height a, d.height b, d.height c, d.height e] at h
  intro i
  by_cases hi : i ∈ d.ls
  · exact sumAux sc (d.bound a) (d.bound b) (d.bound c) (d.bound e) h i hi
  · rw [d.support a i hi, d.support b i hi, d.support c i hi, d.support e i hi]

theorem pair (h : price a + price b = price c + price e) :
    ∀ i, digit a i + digit b i = digit c i + digit e i :=
  d.pairAux (congrArg Lex.aux h)

theorem singleAux (h : (price a).aux = (price b).aux) : ∀ i, digit a i = digit b i := by
  intro i
  have he := d.pairAux (a := a) (b := a) (c := b) (e := a) (by rw [h]) i
  omega

theorem single (h : price a = price b) : ∀ i, digit a i = digit b i :=
  d.singleAux (congrArg Lex.aux h)


#print axioms sumCode
#print axioms shifted
#print axioms sumAux
#print axioms pairAux
#print axioms pair
#print axioms singleAux
#print axioms single
end Data
end ForestDigits
