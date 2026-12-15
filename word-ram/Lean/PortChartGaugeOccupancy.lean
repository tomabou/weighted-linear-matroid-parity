import PortChartGaugeCover

/-! Nonemptiness is forced by a child (bud and one retained interior route) or, on a leaf, any interior real pair. Removing a single donor cannot consume both alternatives. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}

variable (v : Vault sc u g w) (mk : k∈w.cs)
include v mk

theorem tipNotReal (x : i∈ends (graph u)) : i≠tip w k := by
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp v.grounded.sparse.1
  have dummy : tip w k∈g.D++g.E := by
    have e := endsOf v mk
    unfold tip
    split
    · exact List.mem_append_left _ e.1
    exact List.mem_append_right _ e.2
  exact (List.nodup_append.mp nd).2.2 i (v.grounded.part.subset x) _ dummy

theorem sibling (m : i∈ends (graph u)) (active : w.sets k i=true) :
    ∃j,j∈ends (graph u) ∧ w.sets k j=true ∧ j≠i := by
  obtain ⟨⟨x,y⟩,h,loc⟩ := ParityTight.ends_iff.mp m
  have nd := (List.nodup_append.mp (v.grounded.distinct v.layout)).1
  obtain ⟨before,after,eq⟩ := List.append_of_mem h
  rw [eq,ends_append,ends] at nd
  have ne : x≠y := fun e=>(List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    (List.mem_cons.mpr (.inl e))
  have same : w.sets k x=w.sets k y := v.real _ mk _ h
  rcases loc with e|e
  · change i=x at e
    subst i
    exact ⟨y,(bothEnds h).2,same.symm.trans active,Ne.symm ne⟩
  change i=y at e
  subst i
  exact ⟨x,(bothEnds h).1,same.trans active,ne⟩

omit mk in
theorem childFree (child : Child w j k) (l : Nat) (c : Child w l k) :
    w.sets l (bud w j)=false := by
  by_cases e : j=l
  · subst l;exact (exclusive v child.key).1
  apply Bool.eq_false_iff.mpr
  intro h
  have b := (shared v child.key c.key e).symm.trans h
  exact e (child.unique v.top.lam c (exclusive v child.key).2 b)

theorem childFull (child : Child w j k) (settled : Settled sc u g w routes j)
    (r : Nat) : ∃ i,Eligible g w routes k r i := by
  by_cases eq : bud w j=r
  · obtain ⟨x,m⟩ := settled.1.occupied
    have live := settled.1.inner _ m
    have active := child.below _ live
    refine ⟨x,v.scope _ mk _ active,active,?_,?_,?_⟩
    · intro e
      subst x
      have b := (shared v mk child.key (Ne.symm child.ne)).trans live
      exact Bool.false_ne_true ((exclusive v mk).1.symm.trans (child.below _ b))
    · intro h
      rw [h,←eq] at live
      exact Bool.false_ne_true ((exclusive v child.key).1.symm.trans live)
    intro l c h
    rw [c.unique v.top.lam child h live]
    exact m
  have active := Reopen.inside v child.key mk child.ne child.below
    (cabin_iff.mpr (Or.inr rfl))
  refine ⟨bud w j,v.scope _ mk _ active,active,Ne.symm (separate v mk child.key),eq,?_⟩
  intro l c h
  exact False.elim (Bool.false_ne_true ((childFree v child l c).symm.trans h))

theorem occupied (children : ∀j,Child w j k→Settled sc u g w routes j)
    (real : ∃i,i∈ends (graph u) ∧ w.sets k i=true)
    (pick : ∀i,i∈routes k ↔ Eligible g w routes k r i) : ∃ i,i∈routes k := by
  by_cases has : ∃j,Child w j k
  · obtain ⟨j,c⟩ := has
    obtain ⟨x,h⟩ := childFull v mk c (children _ c) r
    exact ⟨x,(pick _).mpr h⟩
  have usable (x : Nat) (m : x∈ends (graph u)) (h : w.sets k x=true) (ne : x≠r) :
      x∈routes k := (pick _).mpr ⟨v.scope _ mk _ h,h,tipNotReal v mk m,ne,
        fun j c _=>False.elim (has ⟨j,c⟩)⟩
  obtain ⟨i,m,h⟩ := real
  by_cases e : i=r
  · obtain ⟨j,n,y,ne⟩ := sibling v mk m h
    subst i
    exact ⟨j,usable _ n y ne⟩
  exact ⟨i,usable _ m h e⟩

#print axioms childFull
#print axioms occupied
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

