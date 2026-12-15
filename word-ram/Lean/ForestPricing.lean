import ForestFirstBR4
import ForestDialFrame
import ForestOutside

/-! The exposed endpoints of the first merged block are exactly the
points needed for the next contraction. Every exterior contact has a
height distinguishing it from all other exterior contacts; the tip is
handled separately by its equality with the exterior parent. -/
namespace ForestFirstPorts
open Lean.Grind ForestLine ParityCode ParityGrowth ParityGrowthSolve
  ParityBR ParityBRUnique ParityPrice ParityBud ParityProgressWitness
  ParityPriceMotion ParityLayout

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w}


variable {k r x y : Nat} {ls : List Nat}
  (v : ParityPriceEvent.Valid u sc t)

theorem Placed.within (m : Placed q k r ls) (hx : x ∈ route r ls) : q.interior x := by
  rcases (routeMem _ _ _).mp hx with e|h
  · subst x
    exact m.origin.imp_left (fun s => s.2.1)
  exact .inl (m.normal _ h).1

theorem Placed.reals (m : Placed q k r ls) (hx : x ∈ route r ls)
    (old : x/2 ∈ cuts u t) : q.lines (x/2) := by
  rcases m.within hx with h|⟨_,e⟩
  · exact h
  exact ((fresh (u:=u) (k:=x) (List.mem_filter.mp old).1).1 e).elim

omit [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem tipNotReal : tip u / 2 ∉ ids u := by
  intro h
  exact (fresh h).1 rfl

theorem candidateReal (live : q.node.live x) : q.lines (x/2) := ((q.exactLive _).mp live).1

theorem candHeight (hx : q.node.live x) (hy : q.node.live y)
    (eq : q.reduced x = q.reduced y) : x = y := by
  rw [q.oldHeight (q.reached _ (candidateReal hx)).1,
    q.oldHeight (q.reached _ (candidateReal hy)).1] at eq
  have m := q.unique (x:=.inr ⟨x,hx⟩) (y:=.inr ⟨y,hy⟩) (congrArg Lex.aux eq)
  exact congrArg Subtype.val (Sum.inr.inj m)

theorem tipHeightNe (hx : q.node.live x) (np : q.parent ≠ none) :
    q.reduced x ≠ q.reduced (tip u) := by
  intro eq
  obtain ⟨a,g,pr,_,out,_⟩ := q.pivot.resolve_left (fun h => np h.1)
  have hi := candidateReal hx
  rw [q.oldHeight (q.reached _ hi).1,q.tipHeight pr] at eq
  have m := q.unique (x:=.inr ⟨x,hx⟩) (y:=q.edit.lift a) (by
    rw [q.previous]
    exact congrArg Lex.aux eq)
  have same : x = a.val := (congrArg q.address m).trans (q.previous a)
  exact out (same ▸ hi)

include v in
theorem contactPort (hx : q.interior x) (out : ¬q.interior y)
    (touch : Touch q.table x y) : q.node.live x ∨ (q.parent ≠ none ∧ x = tip u) := by
  rcases hx with h|h
  · left
    apply (q.exactLive x).mpr
    refine ⟨h,?_⟩
    intro pg
    have np : q.parent ≠ none := by
      rcases q.pivot with ⟨_,n⟩|⟨a,_,p,_⟩
      · rw [pg] at n; contradiction
      rw [p]; simp
    have side : ¬q.lines (y/2) := fun m => out (.inl m)
    have old : y/2 ∈ ids u := by
      have no : ¬q.grouped y := by
        rintro (m|⟨_,l|l⟩)
        · exact side m
        · exact out (.inr ⟨np,l⟩)
        subst y
        rcases (q.border v np).2.2 x touch.symm with e|e
        · exact (fresh (q.reached _ h).1).1 e
        exact e h
      apply (live_iff u _).mp
      apply v.part.mem_iff.mpr
      rcases touch with e|e
      · have hy := (q.allSupport v _ _ e).2
        exact List.mem_append_right _ ((List.mem_append.mp hy).resolve_right
          (fun m => no (q.dummyGroup (.inr m))))
      have hy := (q.allSupport v _ _ e).1
      exact List.mem_append_left _ ((List.mem_append.mp hy).resolve_right
        (fun m => no (q.dummyGroup (.inl m))))
    exact q.hiddenGate v pg old side touch.symm
  exact .inr h

include v in
theorem injectContact (hk : q.node.live k) (hx : q.interior x) (out : ¬q.interior y)
    (touch : Touch q.table x y) (eq : q.reduced x = q.reduced k) : x = k := by
  rcases contactPort v hx out touch with h|⟨np,rfl⟩
  · exact candHeight h hk eq
  exact (tipHeightNe hk np eq.symm).elim

theorem popOne {J : List Nat} {s : Nat → Bool} (nd : J.Nodup) (hi : x ∈ J)
    (has : s x = true) (few : Few (fun i => i ∈ J ∧ s i = true)) : pop s J = 1 := by
  rw [pop_perm s (List.perm_cons_erase hi),pop,has]
  have e : pop s (J.erase x) = 0 := by
    apply (ParityTight.zero _).mpr
    intro i mi si
    obtain ⟨ne,h⟩ := nd.mem_erase_iff.mp mi
    exact ne (few i x ⟨h,si⟩ ⟨hi,has⟩)
  rw [e]; rfl

include v in
theorem Placed.marked (m : Placed q k r ls) (ok : Prepared q) :
    ForestPortLift.traceOdd (q.dual v ok) (route r ls) := by
  intro a ha i hi inA
  have nn := (q.dual v ok).nonneg a ha
  by_cases free : (q.dual v ok).q a = 0
  · exact .inr free
  have live : q.graph.pos (fun j => (q.dual v ok).S a j = true) :=
    ((q.dual v ok).pos _).mpr ⟨a,ha,by grind,rfl⟩
  left
  rw [popOne m.nd hi inA (m.trace _ live)]

include v in
theorem samePrice (m : Placed q k r ls) (ok : Prepared q)
    (hx : x ∈ route r ls) {n : Nat → Nat} (N : Match q.graph (holes (route r ls) x) n) :
    q.reduced x = q.reduced k := by
  obtain ⟨_,M,_⟩ := m.port.child.unique
  have mk := ForestPortLift.priceOfHole (q.dual v ok) (m.marked v ok) m.nd m.point M
  have mx := ForestPortLift.priceOfHole (q.dual v ok) (m.marked v ok) m.nd hx N
  rw [←q.heightEq x,←q.heightEq k]
  exact mx.trans mk.symm

include v in
theorem routeInjective {j : Nat} {rs : List Nat}
    (m : Placed q k r ls) (n : Placed q x j rs) (ok : Prepared q)
    (hk : q.node.live k) (hx : q.node.live x) (same : r = j)
    (area : ∀ a, a ∈ idsOf ls ↔ a ∈ idsOf rs) : k = x := by
  subst j
  have eq : ∀ i, i ∈ route r ls ↔ i ∈ route r rs := by
    intro i
    rw [routeMem,routeMem,domain,domain,area]
  have E : holes (route r rs) x = holes (route r ls) x := by
    funext i
    exact propext (and_congr (eq i).symm Iff.rfl)
  obtain ⟨_,M,_⟩ := n.port.child.unique
  rw [E] at M
  exact candHeight hk hx (samePrice v m ok ((eq x).mpr n.point) M).symm

#print axioms Placed.within
#print axioms Placed.reals
#print axioms tipNotReal
#print axioms candidateReal
#print axioms candHeight
#print axioms tipHeightNe
#print axioms contactPort
#print axioms injectContact
#print axioms popOne
#print axioms Placed.marked
#print axioms samePrice
#print axioms routeInjective
end ForestFirstPorts
