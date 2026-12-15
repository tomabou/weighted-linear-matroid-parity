import PortChartWheel

namespace PortChart.Street
open Lean.Grind ForestChain PortChartRebase ParityRoute
variable {ls : List Nat} {A : Nat→Prop} {σ τ f g p q : Nat→Int}
  {c : Wheel} {i j k m n l : Nat} {b d e : Bool}


namespace Wheel

/-- The only exceptional address is the opposite face of the origin. -/
def Corner (k : Nat) (e : Bool) (i : Nat) (b : Bool) := i=k ∧ b=(!e)

theorem Trace.missing (ok : c.Polar ls σ A) (p : c.Trace ls σ A i b f)
    (z : c.Start A σ k e) (zero : c.Agree A i f (c.side k e)) : False := by
  obtain ⟨l,u,nz⟩ := p.live ok
  exact nz ((zero l u).trans (z.zero l))

theorem Trace.consistent (ok : c.Polar ls σ A) (z : c.Start A σ k e)
    (p : c.Trace ls σ A i b f) (q : c.Trace ls σ A j d f)
    (x : ¬ Corner k e i b) (y : ¬ Corner k e j d) : i=j ∧ b=d := by
  by_cases ij : i=j
  · subst j
    refine ⟨rfl,?_⟩
    by_cases ik : i=k
    · unfold Corner at x y
      cases e <;> cases b <;> cases d <;> simp_all
    by_cases eq : b=d
    · exact eq
    have bd : d=(!b) := by cases b <;> cases d <;> simp_all
    subst d
    exact False.elim ((ok.opposite p.member z.key ik b)
      ((p.agree ik).symm.trans (q.agree ik)))
  have ik : i≠k := by
    intro h
    have eq : b=e := by
      unfold Corner at x
      cases b <;> cases e <;> simp_all
    subst i;subst b
    exact q.missing ok z (p.agree ij)
  have jk : j≠k := by
    intro h
    have eq : d=e := by
      unfold Corner at y
      cases d <;> cases e <;> simp_all
    subst j;subst d
    exact p.missing ok z (q.agree (Ne.symm ij))
  rcases ok.triangle _ _ _ p.member q.member z.key ij ik jk b d e
    ((p.agree ik).symm.trans (q.agree jk)) with h|h
  · exact False.elim (q.missing ok z ((p.agree ij).trans h))
  exact False.elim (p.missing ok z ((q.agree (Ne.symm ij)).trans h))

/-- Equal opposite addresses can only denote the whole closure.
If the original slot happened to be entered backwards we use the
regularity it inherited at the preceding visit. -/
theorem Trace.extreme (ok : c.Polar ls σ A) (z : c.Start A σ k e)
    (p : c.Trace ls σ A i b f) (q : c.Trace ls σ A j d f)
    (x : Corner k e i b) (y : ¬ Corner k e j d) : f=c.total := by
  obtain ⟨rfl,rfl⟩ := x
  funext l
  by_cases a : A l
  · by_cases h : c.own l=i
    · cases e with
      | true => exact p.internal rfl _ ⟨a,h⟩
      | false =>
        by_cases ji : j=i
        · have d0 : d=false := by unfold Corner at y; cases d <;> simp_all
          exact q.internal d0 _ ⟨a,h.trans ji.symm⟩
        rcases (z.safe rfl).views j q.member ji d with left|right
        · obtain ⟨n,slot,nz⟩ := p.nonempty rfl
          exact False.elim (nz (((q.agree ji).trans left) n slot))
        exact ((q.agree ji).trans right) _ ⟨a,h⟩
    have sum := ok.sum i p.member e l h
    rw [z.zero,Int.zero_add] at sum
    exact (p.external _ h).trans sum
  exact (p.silent _ a).trans (ok.silent _ a).symm

/-- At most two different faces can agree. Deleting either full port is
sufficient to make all remaining face codes injective. -/
theorem Trace.after (ok : c.Polar ls σ A) (z : c.Start A σ k e)
    (p : c.Trace ls σ A i b f) (q : c.Trace ls σ A j d f)
    (r : c.Trace ls σ A m d' c.total)
    (di : i=m → b=d' → f=c.total → False) (dj : j=m → d=d' → f=c.total → False) :
    i=j ∧ b=d := by
  by_cases x : Corner k e i b
  · by_cases y : Corner k e j d
    · exact ⟨x.1.trans y.1.symm,x.2.trans y.2.symm⟩
    have full := p.extreme ok z q x y
    subst f
    by_cases w : Corner k e m d'
    · exact False.elim (di (x.1.trans w.1.symm) (x.2.trans w.2.symm) rfl)
    obtain ⟨l,n⟩ := q.consistent ok z r y w
    exact False.elim (dj l n rfl)
  by_cases y : Corner k e j d
  · have full := q.extreme ok z p y x
    subst f
    by_cases w : Corner k e m d'
    · exact False.elim (dj (y.1.trans w.1.symm) (y.2.trans w.2.symm) rfl)
    obtain ⟨l,n⟩ := p.consistent ok z r x w
    exact False.elim (di l n rfl)
  exact p.consistent ok z q x y

theorem Trace.regular (ok : c.Polar ls σ A) (z : c.Start A σ k e)
    (p : c.Trace ls σ A i b f) (r : c.Trace ls σ A m d c.total)
    (di : i=m → b=d → f=c.total → False) (mb : b=false) : c.Simple A σ i := by
  subst b
  by_cases ik : i=k
  · subst k
    cases e
    · exact z.safe rfl
    by_cases im : i=m
    · subst m
      have d1 : d=true := by
        cases d
        · apply False.elim
          apply di rfl rfl
          funext l
          by_cases h : c.own l=i
          · by_cases a : A l
            · exact p.internal rfl _ ⟨a,h⟩
            exact (p.silent _ a).trans (ok.silent _ a).symm
          have f := ok.sum i p.member true l h
          rw [z.zero,Int.zero_add] at f
          exact (p.external _ h).trans f
        rfl
      subst d
      refine ⟨r.legal rfl,?_⟩
      intro j v ne _
      obtain ⟨l,h,a,nz⟩ := ok.odd _ v
      have zero := (r.agree ne.symm _ h).trans (z.zero _)
      exact False.elim (nz (a.symm.trans zero))
    have full := r.agree (Ne.symm im)
    have empty : c.Agree A i (c.side m (!d)) (fun _=>0) := by
      intro l h
      have f := ok.sum _ r.member d l (fun t=>im (h.2.symm.trans t))
      rw [←full l h] at f
      change c.side m (!d) l = 0
      omega
    refine ⟨?_,?_⟩
    · intro l h nz
      rw [full l h] at nz ⊢
      exact (ok.digits m r.member d l nz).2.2
    intro j v ne b
    rcases ok.binary j m i v r.member p.member ne (Ne.symm im) b d with f|f
    · exact .inr (f.trans full.symm)
    exact .inl (f.trans empty)
  exact ok.simple z p.member ik

#print axioms Trace.missing
#print axioms Trace.consistent
#print axioms Trace.extreme
#print axioms Trace.after
#print axioms Trace.regular
end Wheel
end PortChart.Street
