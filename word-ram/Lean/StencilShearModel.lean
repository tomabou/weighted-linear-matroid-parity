import StencilBufferIO

/-!
A single shear changes one selector and one length-w stream. The
formulas include inactive, padded factor slots, so the charged primitive
can run for exactly w iterations irrespective of the current rank.
-/
namespace StencilShearModel
open Lean.Grind FiveStore StencilModel StencilFactors

variable {F : Type} [Field F] [DecidableEq F]
  {s z : Store F} {d r i j k : Nat} {col : Bool}

def entry (s : Store F) (col : Bool) (i r : Nat) :=
  if col then eval s r i else eval s i r

def gain (s : Store F) (col : Bool) (d r i : Nat) :=
  -entry s col i r / entry s col d r

def unit (i : Nat) (v : F) : Vec F := fun j => if j=i then v else 0
def transform (s : Store F) (col : Bool) (d i : Nat) (v : F) :=
  if col then cols s d [i] (unit i v) else rows s d [i] (unit i v)

def one (F : Type) (col : Bool) (d r i : Nat) : Op F :=
  if col then .col d r [i] else .row d r [i]

structure Guard (s : Store F) (col : Bool) (d r i : Nat) : Prop where
  distinct : d≠i
  source : StencilPullBank.side s col d=none
  pivot : entry s col d r≠0

theorem success (h : FiveStore.step s (one F col d r i)=some z) :
    Guard s col d r i ∧ z=transform s col d i (gain s col d r i) := by
  cases col
  · change FiveStore.step s (.row d r [i])=some z at h
    rw [FiveStore.step] at h
    split at h
    next ok =>
      cases h
      refine ⟨⟨by simpa using ok.1.2.1,ok.1.1,ok.2⟩,?_⟩
      have f : rowCoeff (eval s) d r [i]=unit i (gain s false d r i) := by
        funext j
        by_cases e : j=i
        · subst j; simp [rowCoeff,unit,gain,entry]
        simp [rowCoeff,unit,e]
      rw [f]
      rfl
    contradiction
  change FiveStore.step s (.col d r [i])=some z at h
  rw [FiveStore.step] at h
  split at h
  next ok =>
    cases h
    refine ⟨⟨by simpa using ok.1.2.1,ok.1.1,ok.2⟩,?_⟩
    have f : colCoeff (eval s) d r [i]=unit i (gain s true d r i) := by
      funext j
      by_cases e : j=i
      · subst j; simp [colCoeff,unit,gain,entry]
      simp [colCoeff,unit,e]
    rw [f]
    rfl
  contradiction

omit [DecidableEq F] in
theorem owner (m : Sparse F) (d i j : Nat) (v : F) :
    src (push m d [i] (unit i v)) j=if j=i then d else src m j := by
  by_cases e : j=i <;> simp [src,push,e]

omit [DecidableEq F] in
theorem weight (m : Sparse F) (d i j : Nat) (v : F) :
    wt (push m d [i] (unit i v)) j=if j=i then wt m i+v else wt m j := by
  by_cases e : j=i <;> simp [wt,push,unit,e]

omit [DecidableEq F] in
theorem used (s : Store F) (col : Bool) (d i : Nat) (v : F) :
    width (transform s col d i v)=width s := by
  cases col <;> simp [transform,width,rows,cols]

omit [DecidableEq F] in
theorem factorLeft (s : Store F) (d i k j : Nat) (v : F) :
    arrays (transform s false d i v) (false,j,k)=
      if j=i then arrays s (false,i,k)+v*arrays s (false,d,k)
      else arrays s (false,j,k) := by
  simp only [arrays,transform,Bool.false_eq_true,ite_false,rows,data,atSlot,
    ←List.map_reverse,List.getElem?_map]
  cases h : s.uv.reverse[k]? with
  | none => simp [Semiring.mul_zero,Semiring.add_zero]
  | some p =>
    by_cases e : j=i <;> simp [shift,unit,e,Semiring.zero_mul,Semiring.add_zero]

omit [DecidableEq F] in
theorem factorRight (s : Store F) (d i k j : Nat) (v : F) :
    arrays (transform s true d i v) (true,k,j)=
      if j=i then arrays s (true,k,i)+v*arrays s (true,k,d)
      else arrays s (true,k,j) := by
  simp only [arrays,transform,ite_true,cols,data,atSlot,←List.map_reverse,List.getElem?_map]
  cases h : s.uv.reverse[k]? with
  | none => simp [Semiring.mul_zero,Semiring.add_zero]
  | some p =>
    by_cases e : j=i <;> simp [shift,unit,e,Semiring.zero_mul,Semiring.add_zero]

omit [DecidableEq F] in
theorem keepRight (s : Store F) (d i k j : Nat) (v : F) :
    arrays (transform s false d i v) (true,k,j)=arrays s (true,k,j) := by
  simp only [arrays,transform,Bool.false_eq_true,ite_false,rows,data,atSlot,
    ←List.map_reverse,List.getElem?_map]
  cases h : s.uv.reverse[k]? <;> rfl

omit [DecidableEq F] in
theorem keepLeft (s : Store F) (d i k j : Nat) (v : F) :
    arrays (transform s true d i v) (false,j,k)=arrays s (false,j,k) := by
  simp only [arrays,transform,ite_true,cols,data,atSlot,←List.map_reverse,List.getElem?_map]
  cases h : s.uv.reverse[k]? <;> rfl

#print axioms success
#print axioms factorLeft
#print axioms factorRight
end StencilShearModel
