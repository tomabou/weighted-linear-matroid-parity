import PortChartRotate

namespace PortChart.Street
open Lean.Grind ForestChain PortChartRebase ParityRoute
variable {ls : List Nat} {A : Nat→Prop} {σ τ f g p q : Nat→Int}
  {c : Wheel} {i j k m n l : Nat} {b d e : Bool}


namespace Wheel

open ParityPrice ParityPriceRead ParityCode

def Packed (σ f : Nat→Int) := ∀ i,f i=0 ∨ f i=σ i ∨ f i=σ i+σ i

structure Chart (c : Wheel) (ls : List Nat) (σ : Nat→Int) (A : Nat→Prop) : Prop where
  rule : c.Polar ls σ A
  origin : ∃ k e,c.Start A σ k e
  span : Packed σ c.total
  signs : small σ

theorem Chart.rotate (h : c.Chart ls σ A) (p : c.Trace ls σ A i b g)
    (safe : b=false → c.Simple A σ i)
    (flip : ∀ l,A l → τ l=if g l=0 then σ l else -σ l) (bound : small τ) :
    (c.moved g).Chart ls τ A := by
  have pay : Thin ls σ A g := (p.good h.rule h.signs safe).used
  refine ⟨h.rule.moved pay flip,⟨_,_,p.beginning h.rule safe flip⟩,?_,bound⟩
  intro l
  change c.total l - 2*g l=0 ∨ c.total l - 2*g l=τ l ∨ c.total l-2*g l=τ l+τ l
  by_cases u : A l
  · have tot := h.span l
    rw [flip _ u]
    by_cases z : g l=0
    · rw [ite_eq_left z];omega
    rw [ite_eq_right z]
    have := (pay _ z).2.2
    omega
  have z := p.silent _ u
  have := h.rule.silent _ u
  omega

theorem Packed.recover (a : small σ) (p : Packed σ f) (q : Packed σ g)
    (eq : code f ls=code g ls) (m : i∈ls) : f i=g i := by
  induction ls with
  | nil => contradiction
  | cons j l ih =>
    rw [ParityRoute.code,ParityRoute.code] at eq
    have s := a j
    have h := p j
    have z := q j
    have near : -4≤f j ∧ f j≤4 ∧ -4≤g j ∧ g j≤4 := by omega
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact ih (by omega) m

theorem Trace.span (t : c.Trace ls σ A i b f) (h : c.Chart ls σ A) : Packed σ f := by
  intro l
  by_cases nz : f l=0
  · exact .inl nz
  by_cases s : c.own l=i
  · have r : c.Slot A i l :=
      ⟨Classical.byContradiction (fun a=>nz (t.silent _ a)),s⟩
    cases b
    · rw [t.internal rfl _ r]
      exact h.span l
    exact .inr (.inl (t.legal rfl _ r nz))
  rw [t.external _ s] at nz ⊢
  exact .inr (.inl (h.rule.digits _ t.member _ _ nz).2.2)

variable {P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {x y : Lex P}

theorem Chart.read (h : c.Chart ls σ A)
    (w : Packed σ f) (w' : Packed σ g)
    (u : ∀ l,¬A l → f l=0) (v : ∀ l,¬A l → g l=0)
    (a : Enc sc x (code f ls)) (b : Enc sc y (code g ls)) (equal : x.aux=y.aux) :
    f=g := by
  have eq : code f ls=code g ls := by
    apply ParityPriceDigits.inject sc
    rw [←a,←b]
    change x.aux+x.aux = y.aux+y.aux
    rw [equal]
  funext l
  by_cases m : A l
  · exact Packed.recover h.signs w w' eq (h.rule.scope _ m)
  exact (u _ m).trans (v _ m).symm

theorem Trace.total (t : c.Trace ls σ A i b f) (h : c.Chart ls σ A)
    (a : Enc sc x (code f ls)) (r : Enc sc x (code c.total ls)) :
    f=c.total := h.read (t.span h) h.span t.silent h.rule.silent a r rfl

/-- A certified port also certifies its own admissibility as a later
entry point. This is stronger than local uniqueness alone. -/
def Certified (c : Wheel) (ls : List Nat) (σ : Nat→Int) (A : Nat→Prop)
    (sc : Scalars P) (x : Lex P) :=
  ∃ i b f,c.Trace ls σ A i b f ∧ (b=false → c.Simple A σ i) ∧ Enc sc x (code f ls)

theorem Chart.certified (h : c.Chart ls σ A) (t : c.Certified ls σ A sc x)
    (w : Packed σ g) (v : ∀ l,¬A l → g l=0) (price : Enc sc x (code g ls))
    (flip : ∀ l,A l → τ l=if g l=0 then σ l else -σ l) (bound : small τ) :
    (c.moved g).Chart ls τ A := by
  obtain ⟨i,b,f,p,safe,fee⟩ := t
  have eq := h.read (p.span h) w p.silent v fee price rfl
  subst f
  exact h.rotate p safe flip bound

variable {raw : Nat→Prop} {atFace : Nat→Nat→Bool→Prop}
    {fee : Nat→Lex P} {r : Nat}

structure Registry (c : Wheel) (ls : List Nat) (σ : Nat→Int) (A : Nat→Prop)
    (sc : Scalars P) (raw : Nat→Prop) (fee : Nat→Lex P)
    (atFace : Nat→Nat→Bool→Prop) : Prop where
  chart : c.Chart ls σ A
  address : ∀ j,raw j → ∃ i b f,atFace j i b ∧ c.Trace ls σ A i b f ∧
    Enc sc (fee j) (code f ls)
  inject : ∀ j k,raw j → raw k → ∀ i b,atFace j i b → atFace k i b →
    (fee j).aux=(fee k).aux → j=k

theorem Registry.chosen (h : c.Registry ls σ A sc raw fee atFace)
    (a : raw r) (paid : Enc sc (fee r) (code c.total ls)) :
    ∃ i b,atFace r i b ∧ c.Trace ls σ A i b c.total := by
  obtain ⟨i,b,f,p,t,z⟩ := h.address _ a
  have eq := t.total h.chart z paid
  subst f
  exact ⟨i,b,p,t⟩

theorem Registry.different (h : c.Registry ls σ A sc raw fee atFace)
    (a : raw i) (m : raw r) (ne : i≠r) (x : atFace i j d) (z : atFace r k b)
    (e : Enc sc (fee i) (code f ls)) (paid : Enc sc (fee r) (code c.total ls))
    (l : j=k) (o : d=b) (eq : f=c.total) : False := by
  subst k;subst d;subst f
  apply ne
  apply h.inject _ _ a m _ _ x z
  change (fee i).aux+(fee i).aux=_ at e
  change (fee r).aux+(fee r).aux=_ at paid
  grind

theorem Registry.all (h : c.Registry ls σ A sc raw fee atFace)
    (a : raw r) (paid : Enc sc (fee r) (code c.total ls))
    (m : raw i) (ne : i≠r) :
    c.Certified ls σ A sc (fee i) ∧
    ∃ f,Good ls σ A f ∧ Enc sc (fee i) (code f ls) := by
  obtain ⟨_,_,d⟩ := h.chart.origin
  obtain ⟨j,b,u,t⟩ := h.chosen a paid
  obtain ⟨l,e,f,v,w,x⟩ := h.address i m
  have safe := w.regular h.chart.rule d t (h.different m a ne v u x paid)
  exact ⟨⟨_,_,_,w,safe,x⟩,_,w.good h.chart.rule h.chart.signs safe,x⟩

theorem Registry.distinct (h : c.Registry ls σ A sc raw fee atFace)
    (a : raw r) (paid : Enc sc (fee r) (code c.total ls))
    (m : raw i) (ne : i≠r) (n : raw j) (nj : j≠r)
    (eq : (fee i).aux=(fee j).aux) : i=j := by
  obtain ⟨_,_,center⟩ := h.chart.origin
  obtain ⟨k,b,u,t⟩ := h.chosen a paid
  obtain ⟨l,d,f,v,w,x⟩ := h.address i m
  obtain ⟨a₁,e,g,o,p,q⟩ := h.address j n
  have fg := h.chart.read (w.span h.chart) (p.span h.chart) w.silent p.silent x q eq
  subst g
  obtain ⟨rfl,rfl⟩ := w.after h.chart.rule center p t
    (h.different m a ne v u x paid) (h.different n a nj o u q paid)
  exact h.inject i j m n _ _ v o eq

#print axioms Chart.rotate
#print axioms Packed.recover
#print axioms Trace.span
#print axioms Chart.read
#print axioms Trace.total
#print axioms Chart.certified
#print axioms Registry.chosen
#print axioms Registry.different
#print axioms Registry.all
#print axioms Registry.distinct
end Wheel
end PortChart.Street
