import PortChartTracks

namespace PortChart.Street
open Lean.Grind ForestChain PortChartRebase ParityRoute
variable {ls : List Nat} {A : Nat→Prop} {σ τ f g p q : Nat→Int}
  {c : Wheel} {i j k m n l : Nat} {b d e : Bool}


namespace Wheel

/-- Exchange the two faces of each selected old constituent. This
modifies only external addresses: the closed word and physical ownership
map are invariant. No restriction on the number of reverse children. -/
def pivot (χ : Nat→Bool) (i : Nat) (b : Bool) : Bool := if χ i then !b else b
def flip (c : Wheel) (χ : Nat→Bool) : Wheel :=
  { c with side := fun i b=>c.side i (pivot χ i b) }

variable {χ : Nat→Bool}

theorem pivotNot (χ : Nat→Bool) (i : Nat) (b : Bool) :
    pivot χ i (!b) = !(pivot χ i b) := by
  unfold pivot
  split <;> simp

theorem pivotTwice (χ : Nat→Bool) (i : Nat) (b : Bool) :
    pivot χ i (pivot χ i b) = b := by
  unfold pivot
  split <;> simp

theorem Simple.flip (a : c.Simple A σ i) (χ : Nat→Bool) : (c.flip χ).Simple A σ i :=
  ⟨a.clean,fun j m n d=>a.views j m n (pivot χ j d)⟩

theorem Polar.flip (a : c.Polar ls σ A) (χ : Nat→Bool) : (c.flip χ).Polar ls σ A := by
  refine ⟨a.active,a.scope,fun i m b=>a.digits i m (pivot χ i b),
    fun i m b=>a.blanks i m (pivot χ i b),?_,a.silent,a.odd,?_,?_⟩
  · intro i m b l n
    simp only [Wheel.flip,pivotNot]
    exact a.sum i m _ l n
  · intro i j k u v w ik jk b d
    simp only [Wheel.flip,pivotNot]
    exact a.binary i j k u v w ik jk _ _
  intro i j k u v w ij ik jk b d e z
  exact a.triangle i j k u v w ij ik jk (pivot χ i b) (pivot χ j d) (pivot χ k e) z

theorem Start.flip (a : c.Start A σ i true) (χ : Nat→Bool)
    (safe : χ i=true → c.Simple A σ i) : (c.flip χ).Start A σ i (pivot χ i true) := by
  refine ⟨a.key,?_,?_⟩
  · intro l
    rw [Wheel.flip]
    simp only [pivotTwice]
    exact a.zero _
  intro eq
  exact (safe (by unfold pivot at eq;split at eq <;> first | assumption | contradiction)).flip _

theorem Chart.flip (a : c.Chart ls σ A) (χ : Nat→Bool) (origin : c.Start A σ i true)
    (safe : χ i=true → c.Simple A σ i) : (c.flip χ).Chart ls σ A :=
  ⟨a.rule.flip _,⟨_,_,origin.flip χ safe⟩,a.span,a.signs⟩

theorem Tracks.Law.solid {v : Tracks} (a : v.Law ls σ A) 
    (nil : ∀l,v.frame.Slot A i l→v.hi l=0) : v.frame.Simple A σ i := by
  refine ⟨?_,?_⟩
  · intro l m nz
    change v.lo l+v.hi l≠0 at nz
    change v.lo l+v.hi l=σ l
    rw [nil l m,Int.add_zero] at nz ⊢
    exact (a.left _ nz).2.2
  intro j _ ne b
  by_cases q : v.pick j b i=true
  · apply Or.inr
    intro l m
    rw [Tracks.look m.2 ne,ite_eq_left q]
    change v.lo l=v.lo l+v.hi l
    rw [nil l m,Int.add_zero]
  apply Or.inl
  intro l m
  rw [Tracks.look m.2 ne,ite_eq_right q,nil l m]

open ParityPrice ParityPriceRead ParityCode

variable {P : Type} [IntModule P] [LE P] {sc : Scalars P} {x y r : Lex P}

theorem Polar.decompose (a : c.Polar ls σ A) (u : c.use i)
    (fok : Good ls σ (c.Slot A i) f) (same : c.Agree A i c.total f) :
    code (c.side i false) ls=code c.total ls - (code (c.side i true) ls+code f ls) := by
  have split (l : Nat) :
      c.side i false l=c.total l-(c.side i true l+f l) := by
    by_cases m : c.own l=i
    · by_cases p : A l
      · have t : c.Slot A i l := ⟨p,m⟩
        have h := a.blanks i u false l t
        have z := a.blanks i u true l t
        rw [h,z,same _ t]
        change (0:Int)=f l-(0+f l)
        omega
      have quiet (b : Bool) : c.side i b l=0 := Classical.byContradiction
        (fun nz=>p (a.digits i u b l nz).1)
      rw [quiet,quiet,a.silent _ p,fok.zero (fun q=>p q.1)]
      rfl
    rw [fok.zero (fun q=>m q.2)]
    have e : c.side i false l+c.side i true l=c.total l := a.sum i u false l m
    omega
  have h : c.side i false=fun l=>c.total l-(c.side i true l+f l) := funext split
  rw [h,PortChartRebase.codeMinus,ParityChain.code_add _ _ (c.side i true) f (fun _ _=>rfl)]

/-- At a reversed old unit x is the old interior entrance and y is its
outgoing bud. The entrance word contains only the private coordinates of
this unit. It is deleted from the opposite exterior address. -/
theorem Polar.reverseFee (a : c.Polar ls σ A) (u : c.use i)
    (fok : Good ls σ (c.Slot A i) f) (same : c.Agree A i c.total f)
    (out : Enc sc (-(r+r)) (code c.total ls))
    (side : Enc sc (-x-r) (code (c.side i true) ls))
    (localFee : Enc sc (y+x) (code f ls)) :
    Enc sc (-y-r) (code (c.side i false) ls) := by
  rw [a.decompose u fok same,Int.sub_eq_add_neg,show -y-r= -(r+r)+-((-x-r)+(y+x)) by grind only]
  exact add sc out (neg sc (add sc side localFee))

#print axioms pivotNot
#print axioms pivotTwice
#print axioms Simple.flip
#print axioms Polar.flip
#print axioms Start.flip
#print axioms Chart.flip
#print axioms Tracks.Law.solid
#print axioms Polar.decompose
#print axioms Polar.reverseFee
end Wheel
end PortChart.Street
