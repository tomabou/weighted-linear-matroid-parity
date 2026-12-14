import ParityGrowthSolve

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! In the singleton forest a pair of consecutive parent links has
strictly positive total change of height. The contribution is twice
the initial slack on the second parent edge. -/
namespace ParityPriceRise
open Lean.Grind ParityCode ParityGuard ParityGrowth ParityGrowthSolve
  ParityPriceEvent ParityPricePlain ParityGrowthEvent

variable {F P : Type} (u : Input F P)
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P}
  (v : Valid u sc t)

omit [Field F] [DecidableEq F] [DecidableEq P] in
theorem same (B : List Nat) (l r : Nat)
    (parent : l/2 = r/2) (norm : source B (l/2) = false) :
    (l ∈ B ↔ r ∈ B) ∧ (base u sc B).h l = (base u sc B).h r := by
  have mem : l ∈ B ↔ r ∈ B := by
    by_cases e : l = r
    · rw [e]
    have pair : pair (l/2) = (l,r) ∨ pair (l/2) = (r,l) := by
      rcases other (x:=l) rfl parent.symm e with ⟨a,b⟩|⟨a,b⟩
      · left; exact Prod.ext a.symm b.symm
      · right; exact Prod.ext a.symm b.symm
    unfold source at norm
    rcases pair with eq|eq <;> rw [eq] at norm <;>
      by_cases a : l ∈ B <;> by_cases b : r ∈ B <;> simp_all [ParityDefect.single]
  exact ⟨mem,by simp [base,ParityPriceDigits.initial,ParityDecode.signed,ParityDecode.cost,mem,parent]⟩

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] (w : Certificate u sc t z)
include w in

theorem gate (j k : Nat) (sk : (frame u t.B z.h z.forest).role k = .plus)
    (pjk : z.forest.parent (k/2) = some j) :
    let a := z.forest.gate (k/2)
    (k ∈ t.B ↔ a ∈ t.B) ∧
    (base u sc t.B).h k = (base u sc t.B).h a ∧
    z.h k + z.h a = (base u sc t.B).h k + (base u sc t.B).h a ∧
    z.h j + z.h a = 0 ∧
    j/2 ≠ a/2 ∧ ParityNonzero.edge t.M t.B t.N j a := by
  obtain ⟨hk,norm,g,edge,_,d⟩ := w.law.ok _ _ pjk
  let a := z.forest.gate (k/2)
  have ne : j/2 ≠ a/2 := by
    intro e
    have eq := e.trans g
    rw [eq] at d
    omega
  obtain ⟨nz,tight⟩ := (crossing u ne).mp edge
  obtain ⟨mem,eq⟩ := same u sc t.B k _ g.symm norm
  refine ⟨mem,eq,?_,tight,ne,nz⟩
  have neq : k ≠ a :=
    (((plus u t.B z.h z.forest k).mp sk).2.resolve_left (by rw [norm]; decide)).2
  have h := w.form.ordinary _ hk norm
  change z.h k + z.h a = _
  rcases other (x:=k) (y:=a) rfl g neq with ⟨x,y⟩|⟨x,y⟩
  · rw [←y,←x] at h
    exact h
  · rw [←y,←x] at h
    rw [AddCommMonoid.add_comm,AddCommMonoid.add_comm ((base u sc t.B).h k)]
    exact h

include v w in
theorem link (j k : Nat) (sk : (frame u t.B z.h z.forest).role k = .plus)
    (pjk : z.forest.parent (k/2) = some j) :
    (j ∈ t.B ↔ k ∉ t.B) ∧ z.h j + z.h (z.forest.gate (k/2)) = 0 := by
  obtain ⟨mem,_,_,tight,_,nz⟩ := gate u sc w j k sk pjk
  refine ⟨?_,tight⟩
  rw [mem]
  rcases nz with ⟨_,_,h⟩|⟨_,_,h⟩
  · obtain ⟨r,c,_⟩ := ParityPriceEvent.split u sc v _ _ h
    exact iff_of_true r c
  · obtain ⟨r,c,_⟩ := ParityPriceEvent.split u sc v _ _ h
    exact iff_of_false c (fun e => e r)


include v in
omit [DecidableEq F] [DecidableEq P] in
theorem slack (i j : Nat) (ne : i/2 ≠ j/2) (nz : t.M i j ≠ 0) :
    0 < (base u sc t.B).h i + (base u sc t.B).h j := by
  have nn := feasible u sc v _ _ nz
  obtain ⟨l,r,_⟩ := ParityPriceEvent.split u sc v _ _ nz
  have strict : (base u sc t.B).h i + (base u sc t.B).h j ≠ 0 :=
    fun eq => ne (ParityPriceDigits.separate u sc l r eq)
  unfold base at *
  grind

include v w in
theorem rise (i j k : Nat)
    (sj : (frame u t.B z.h z.forest).role j = .plus)
    (sk : (frame u t.B z.h z.forest).role k = .plus)
    (pij : z.forest.parent (j/2) = some i) (pjk : z.forest.parent (k/2) = some j) :
    z.h i < z.h k := by
  obtain ⟨_,left,pm,eq,_,_⟩ := gate u sc w i j sj pij
  obtain ⟨_,right,qm,ep,ne,nz⟩ := gate u sc w j k sk pjk
  have positive : 0 < (base u sc t.B).h j + (base u sc t.B).h (z.forest.gate (k/2)) := by
    rcases nz with ⟨_,_,a⟩|⟨_,_,a⟩
    · exact slack u sc v _ _ ne a
    · rw [AddCommMonoid.add_comm]; exact slack u sc v _ _ ne.symm a
  grind

#print axioms same
#print axioms gate
#print axioms link
#print axioms slack
#print axioms rise
end ParityPriceRise
