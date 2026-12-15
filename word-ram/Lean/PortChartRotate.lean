import PortChartCorner

namespace PortChart.Street
open Lean.Grind ForestChain PortChartRebase ParityRoute
variable {ls : List Nat} {A : Nat→Prop} {σ τ f g p q : Nat→Int}
  {c : Wheel} {i j k m n l : Nat} {b d e : Bool}


namespace Wheel

/-- Change the chart's origin by the selected real subset. A child's
own digits shift in its internal clock; each exterior address changes
by exactly the remaining selected digits. -/
def moved (c : Wheel) (g : Nat→Int) : Wheel where
  use := c.use
  own := c.own
  side i b l := c.side i b l - (if c.own l=i then 0 else g l)
  total l := c.total l - 2*g l

theorem moved_agree (c : Wheel) (g : Nat→Int) (ik : i≠k) (jk : j≠k) :
    (c.moved g).Agree A k ((c.moved g).side i b) ((c.moved g).side j d) ↔
    c.Agree A k (c.side i b) (c.side j d) := by
  have eq (l : Nat) (h : c.Slot A k l) :
      (c.moved g).side i b l=(c.moved g).side j d l ↔ c.side i b l=c.side j d l := by
    simp only [moved,h.2,ite_eq_right ik.symm,ite_eq_right jk.symm]
    omega
  exact ⟨fun a l h=>(eq _ h).mp (a l h),fun a l h=>(eq _ h).mpr (a l h)⟩

theorem Polar.moved (ok : c.Polar ls σ A) (pay : Thin ls σ A g)
    (flip : ∀ l,A l → τ l=if g l=0 then σ l else -σ l) :
    (c.moved g).Polar ls τ A := by
  refine ⟨ok.active,ok.scope,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i u b l nz
    change c.side i b l - (if c.own l=i then 0 else g l) ≠ 0 at nz
    by_cases on : c.own l=i
    · rw [ite_eq_left on,Int.sub_zero] at nz
      exact False.elim (nz (ok.blanks _ u b l ⟨(ok.digits _ u _ _ nz).1,on⟩))
    rw [ite_eq_right on] at nz
    change _ ∧ _ ∧ c.side i b l - (if c.own l=i then 0 else g l) = _
    rw [ite_eq_right on]
    by_cases z : g l=0
    · rw [z,Int.sub_zero] at nz ⊢
      obtain ⟨a,m,v⟩ := ok.digits _ u _ _ nz
      rw [flip _ a,ite_eq_left z]
      exact ⟨a,m,v⟩
    obtain ⟨a,m,q⟩ := pay _ z
    have h : c.side i b l=0 := by
      apply Classical.byContradiction
      intro no
      have s := (ok.digits _ u _ _ no).2.2
      omega
    rw [flip _ a,ite_eq_right z,h,Int.zero_sub,q]
    exact ⟨a,m,rfl⟩
  · intro i u b l m
    change c.Slot A i l at m
    change c.side i b l - (if c.own l=i then 0 else g l) = 0
    rw [ite_eq_left m.2,Int.sub_zero,ok.blanks _ u b l m]
  · intro i u b l off
    change c.own l≠i at off
    simp only [Wheel.moved,ite_eq_right off]
    have := ok.sum _ u b l off
    omega
  · intro l m
    have z : g l=0 := Classical.byContradiction (fun n=>m (pay l n).1)
    simp [Wheel.moved,z,ok.silent l m]
  · intro i u
    obtain ⟨l,m,z,nz⟩ := ok.odd i u
    refine ⟨l,m,?_⟩
    change c.total l - 2*g l=τ l ∧ τ l≠0
    rw [flip _ m.1]
    by_cases y : g l=0
    · rw [ite_eq_left y];omega
    rw [ite_eq_right y]
    have := (pay _ y).2.2
    omega
  · intro i j k a b d ik jk v w
    exact (ok.binary i j k a b d ik jk v w).imp
      (moved_agree _ _ ik jk).mpr (moved_agree _ _ ik jk).mpr
  intro i j k a b d ij ik jk v w x t
  exact (ok.triangle i j k a b d ij ik jk v w x ((moved_agree _ _ ik jk).mp t)).imp
    (moved_agree _ _ ij jk.symm).mpr (moved_agree _ _ ij.symm ik.symm).mpr

theorem Simple.moved (simple : c.Simple A σ i)
    (p : c.Trace ls σ A i false g)
    (flip : ∀ l,A l → τ l=if g l=0 then σ l else -σ l) :
    (c.moved g).Simple A τ i := by
  have m (l : Nat) (u : c.Slot A i l) : (c.moved g).total l= -c.total l := by
    change c.total l-2*g l= -c.total l
    rw [p.internal rfl l u]
    omega
  constructor
  · intro l u nz
    rw [m l u] at nz ⊢
    have no : c.total l≠0 := by omega
    rw [flip _ u.1,p.internal rfl l u,ite_eq_right no,simple.clean _ u no]
  intro j v ne b
  rcases simple.views j v ne b with zero|full
  · right
    intro l u
    rw [m l u]
    change c.side j b l - (if c.own l=j then 0 else g l) = _
    rw [ite_eq_right (fun h=>ne (h.symm.trans u.2)),p.internal rfl l u,zero l u]
    simp
  left
  intro l u
  change c.side j b l - (if c.own l=j then 0 else g l) = 0
  rw [ite_eq_right (fun h=>ne (h.symm.trans u.2)),p.internal rfl l u,full l u,Int.sub_self]

theorem Trace.beginning (ok : c.Polar ls σ A) (p : c.Trace ls σ A i b g)
    (safe : b=false → c.Simple A σ i)
    (flip : ∀ l,A l → τ l=if g l=0 then σ l else -σ l) :
    (c.moved g).Start A τ i b := by
  refine ⟨p.member,?_,?_⟩
  · intro l
    change c.side i b l - (if c.own l=i then 0 else g l) = 0
    by_cases h : c.own l=i
    · have off : c.side i b l=0 := by
        apply Classical.byContradiction
        intro nz
        exact nz (ok.blanks _ p.member b l ⟨(ok.digits _ p.member b l nz).1,h⟩)
      rw [ite_eq_left h,off,Int.sub_zero]
    rw [ite_eq_right h,p.external _ h,Int.sub_self]
  intro r
  subst b
  exact (safe rfl).moved p flip

#print axioms moved_agree
#print axioms Polar.moved
#print axioms Simple.moved
#print axioms Trace.beginning
end Wheel
end PortChart.Street
