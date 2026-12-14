import PortChartRebase
/-!
# Addresses at a normal cut
Only the line owning each digit is used. A child has two opposite
external addresses. Their sum is the closure charge off that child.
The invariant uses neither a fixed orientation nor a prohibition on
a unary, non-bare constituent. It is stable through a change of base.
-/
namespace PortChart.Street
open Lean.Grind ForestChain PortChartRebase ParityRoute

structure Wheel where
  use : Nat→Prop
  own : Nat→Nat
  side : Nat→Bool→Nat→Int
  total : Nat→Int

variable {ls : List Nat} {A : Nat→Prop} {σ τ f g p q : Nat→Int}
  {c : Wheel} {i j k m n l : Nat} {b d e : Bool}

def Wheel.Slot (c : Wheel) (A : Nat→Prop) (i l : Nat) := A l ∧ c.own l=i
def Wheel.Agree (c : Wheel) (A : Nat→Prop) (i : Nat) (f g : Nat→Int) :=
  ∀ l,c.Slot A i l → f l=g l

/-- A regular constituent has one (nonempty) passage and one empty passage.
At a shared branch point both may instead be nonempty. -/
structure Wheel.Simple (c : Wheel) (A : Nat→Prop) (σ : Nat→Int) (i : Nat) : Prop where
  clean : ∀ l,c.Slot A i l → c.total l≠0 → c.total l=σ l
  views : ∀ j,c.use j → j≠i → ∀ b,
    c.Agree A i (c.side j b) (fun _=>0) ∨ c.Agree A i (c.side j b) c.total

structure Wheel.Polar (c : Wheel) (ls : List Nat) (σ : Nat→Int) (A : Nat→Prop) : Prop where
  active : ∀ l,A l → c.use (c.own l)
  scope : ∀ l,A l → l∈ls
  digits : ∀ i,c.use i → ∀ b,Thin ls σ A (c.side i b)
  blanks : ∀ i,c.use i → ∀ b,c.Agree A i (c.side i b) (fun _=>0)
  sum : ∀ i,c.use i → ∀ b l,c.own l≠i →
    c.side i b l + c.side i (!b) l = c.total l
  silent : ∀ l,¬A l → c.total l=0
  odd : ∀ i,c.use i → ∃ l,c.Slot A i l ∧ c.total l=σ l ∧ σ l≠0
  binary : ∀ i j k,c.use i → c.use j → c.use k → i≠k → j≠k → ∀ b d,
    c.Agree A k (c.side i b) (c.side j d) ∨
    c.Agree A k (c.side i b) (c.side j (!d))
  triangle : ∀ i j k,c.use i → c.use j → c.use k → i≠j → i≠k → j≠k →
    ∀ b d e,c.Agree A k (c.side i b) (c.side j d) →
      c.Agree A j (c.side i b) (c.side k e) ∨ c.Agree A i (c.side j d) (c.side k e)

structure Wheel.Start (c : Wheel) (A : Nat→Prop) (σ : Nat→Int) (k : Nat) (e : Bool) : Prop where
  key : c.use k
  zero : ∀ l,c.side k e l=0
  safe : e=false → c.Simple A σ k

/-- Forward sites have a private nonempty word, and a negative face has
the whole local closure on its private coordinates. -/
structure Wheel.Trace (c : Wheel) (ls : List Nat) (σ : Nat→Int) (A : Nat→Prop)
    (i : Nat) (b : Bool) (f : Nat→Int) : Prop where
  member : c.use i
  external : ∀ l,c.own l≠i → f l=c.side i b l
  silent : ∀ l,¬A l → f l=0
  legal : b=true → ∀ l,c.Slot A i l → f l≠0 → f l=σ l
  nonempty : b=true → ∃ l,c.Slot A i l ∧ f l≠0
  internal : b=false → c.Agree A i f c.total

namespace Wheel

theorem Agree.symm (u : c.Agree A i f g) : c.Agree A i g f := fun _ m=>(u _ m).symm
theorem Agree.trans (u : c.Agree A i f g) (v : c.Agree A i g p) : c.Agree A i f p :=
  fun _ m=>(u _ m).trans (v _ m)

theorem Polar.simple (ok : c.Polar ls σ A) (z : c.Start A σ k e)
    (u : c.use i) (ne : i≠k) : c.Simple A σ i := by
  have zero : c.Agree A i (c.side k e) (fun _=>0) := fun l _=>z.zero l
  have full : c.Agree A i (c.side k (!e)) c.total := by
    intro l m
    have r := ok.sum k z.key e l (fun f=>ne (m.2.symm.trans f))
    rw [z.zero,Int.zero_add] at r
    exact r
  refine ⟨?_,?_⟩
  · intro l m nz
    rw [←full l m] at nz ⊢
    exact (ok.digits k z.key _ l nz).2.2
  intro j v off d
  exact (ok.binary j k i v z.key u off ne.symm d e).imp
    (fun h=>h.trans zero) (fun h=>h.trans full)

theorem Polar.opposite (ok : c.Polar ls σ A) (u : c.use i)
    (v : c.use j) (ne : i≠j) (b : Bool) :
    ¬c.Agree A j (c.side i b) (c.side i (!b)) := by
  obtain ⟨l,m,x,nz⟩ := ok.odd _ v
  have r := ok.sum i u b l (fun f=>ne (f.symm.trans m.2))
  intro h
  have e := h l m
  by_cases p : c.side i b l=0
  · omega
  have t := (ok.digits i u b l p).2.2
  omega

theorem Trace.live (ok : c.Polar ls σ A) (t : c.Trace ls σ A i b f) :
    ∃ l,c.Slot A i l ∧ f l≠0 := by
  cases b
  · obtain ⟨l,m,x,nz⟩ := ok.odd _ t.member
    exact ⟨l,m,by rw [t.internal rfl l m,x];exact nz⟩
  exact t.nonempty rfl

theorem Trace.agree (t : c.Trace ls σ A i b f) (ne : i≠j) :
    c.Agree A j f (c.side i b) :=
  fun l m=>t.external l (fun h=>ne (h.symm.trans m.2))

theorem Trace.good (ok : c.Polar ls σ A) (t : c.Trace ls σ A i b f)
    (bound : small σ) (safe : b=false → c.Simple A σ i) : Good ls σ A f := by
  have part (l : Nat) (nz : f l≠0) : A l ∧ l∈ls ∧ f l=σ l := by
    have a : A l := Classical.byContradiction (fun no=>nz (t.silent _ no))
    refine ⟨a,ok.scope _ a,?_⟩
    by_cases h : c.own l=i
    · cases b
      · rw [t.internal rfl _ ⟨a,h⟩] at nz ⊢
        exact (safe rfl).clean _ ⟨a,h⟩ nz
      exact t.legal rfl _ ⟨a,h⟩ nz
    rw [t.external _ h] at nz ⊢
    exact (ok.digits i t.member b l nz).2.2
  obtain ⟨l,_,n⟩ := t.live ok
  refine ⟨⟨l,n⟩,part,?_⟩
  intro j
  change -2≤f j ∧ f j≤2
  by_cases nz : f j≠0
  · rw [(part j nz).2.2];exact bound j
  have := Classical.byContradiction nz
  omega


#print axioms Agree.symm
#print axioms Agree.trans
#print axioms Polar.simple
#print axioms Polar.opposite
#print axioms Trace.live
#print axioms Trace.agree
#print axioms Trace.good
end Wheel
end PortChart.Street
