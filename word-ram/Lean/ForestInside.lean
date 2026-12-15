import ForestChosen

namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityInsert ParityProjection ForestErasure ForestChain
namespace Border
variable {F : Type} [Field F] {M : Nat → Nat → F} {U : Nat → Bool} {r g t d x y : Nat}

theorem inner (hx : U x = true) (xt : x ≠ t) (yd : y ≠ d) :
    create false U U M r g t d x y = M x y := by
  simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right xt,ite_eq_right yd,external,hx]
  grind

theorem tipCopy (hx : U x = true) (xt : x ≠ t) (xd : x ≠ d) (td : t ≠ d)
    (piv : M r g ≠ 0)
    (nt : M x t = 0) (nr : M x r = 0) :
    Touch (create false U U M r g t d) t x ↔ Touch M r x := by
  have rev := inner (M:=M) (r:=r) (g:=g) hx xt td
  rw [Touch,rev,nt,Touch,nr]
  have ft : create false U U M r g t d t x = M r x / M r g := by
    simp [create,border,xd,alpha,hx]
  rw [ft]
  have := Field.mul_inv_cancel piv
  rw [Field.div_eq_mul_inv]
  constructor
  · rintro (a|a)
    · exact .inl (fun e => a (by rw [e]; grind))
    contradiction
  rintro (a|a)
  · left; intro hz
    have := congrArg (fun w => w * M r g) hz
    grind
  contradiction
#print axioms inner
#print axioms tipCopy

end Border

namespace Post
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y : Nat} {r : Axis u t z}
  (q : Post w)

theorem internal (hx : q.lines (x/2)) (hy : q.lines (y/2)) : q.table x y = t.M x y := by
  have fx := fresh (q.reached _ hx).1
  have fy := fresh (q.reached _ hy).1
  rcases q.pivot with ⟨pr,_⟩|⟨r,g,pr,pg,_⟩
  · simp [table,pr]
  by_cases row : r.val ∈ t.B
  · simp only [table,pr,pg,ite_eq_left row]
    exact Border.inner (inside hx) fx.1 fy.2
  simp only [table,pr,pg,ite_eq_right row,transpose]
  exact Border.inner (M:=turn t.M) (inside hy) fy.1 fx.2

theorem tipCopy (v : ParityPriceEvent.Valid u sc t) (pr : q.parent = some r)
    (hx : q.lines (x/2)) : Touch q.table (tip u) x ↔ Touch t.M r.val x := by
  have fx := fresh (q.reached _ hx).1
  have td : tip u ≠ bud u := by unfold bud; omega
  rcases q.pivot with ⟨pn,_⟩|⟨b,g,pb,pg,_,_,nz⟩
  · rw [pr] at pn; contradiction
  rw [pr] at pb
  cases pb
  rcases nz with ⟨row,_,piv⟩|⟨_,_,piv⟩
  · simp only [table,pr,pg,ite_eq_left row]
    exact Border.tipCopy (inside hx) fx.1 fx.2 td piv
      (Classical.byContradiction (fun e => (fresh (real v (.inl e)).2).1 rfl))
      (Classical.byContradiction (fun e => (ParityPriceEvent.split u sc v _ _ e).2.1 row))
  have col := (ParityPriceEvent.split u sc v _ _ piv).2.1
  have eq := Border.tipCopy (M:=turn t.M) (inside hx) fx.1 fx.2 td piv
    (Classical.byContradiction (fun e => (fresh (real v (.inl e)).1).1 rfl))
    (Classical.byContradiction (fun e => col (ParityPriceEvent.split u sc v _ _ e).1))
  simp only [table,pr,pg,ite_eq_right col,Touch,transpose]
  exact ⟨fun e => (eq.mp e.symm).symm,fun e => (eq.mpr e.symm).symm⟩
#print axioms internal
#print axioms tipCopy

end Post
end ForestLine
