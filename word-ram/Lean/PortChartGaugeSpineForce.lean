import PortChartGaugeSpineLocal

/-! An own-pair crossing costs exactly the accumulated dummy prices on its interior. A touched cut with nonzero interior selected-real price therefore cannot self-match, and every support matching gives a physical tight interior contact at its tip. -/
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

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

theorem uniqueCross {e f : Nat×Nat} {s : Nat→Bool}
    (limit : crosses s es≤1) (me : e∈es) (mf : f∈es)
    (ce : s e.1≠s e.2) (cf : s f.1≠s f.2) : e=f := by
  induction es with
  | nil => contradiction
  | cons p es ih =>
    obtain ⟨x,y⟩:=p
    rw [crosses] at limit
    rcases List.mem_cons.mp me with a|a <;> rcases List.mem_cons.mp mf with b|b
    · exact a.trans b.symm
    · subst e
      rw [ite_eq_right ce] at limit
      have := crossed b cf
      omega
    · subst f
      rw [ite_eq_right cf] at limit
      have := crossed a ce
      omega
    exact ih (by omega) a b

variable (v : Vault sc u g w) (m : k∈w.cs)
    (path : Thread g w X Y es)
include v m path

theorem Thread.localEdge (self : w.link k∈es) (e : Nat×Nat) (me : e∈es) :
    sep w.sets (tariff w k) w.cs e.1 e.2=localPay w k e.1 + localPay w k e.2 := by
  by_cases same : w.sets k e.1=w.sets k e.2
  · rw [localEq v m same,path.tight e me,localPay,localPay,same]
    split <;> grind
  have eq := uniqueCross (Nat.le_of_eq (path.once k m)) me self same ((v.own k m k m).mpr rfl)
  rw [eq]
  exact linkEq v m

theorem Thread.trivial (panel : Panel g w X Y R) (self : w.link k∈es) :
    price w.p (R.filter (w.sets k))=0 := by
  let fee := tariff w k
  have eq := ParityTight.eq_edges (localPay w k) (sep w.sets fee w.cs) (path.localEdge v m self)
  have charge : price (localPay w k) (ends w.ds) = price fee w.cs :=
    dummy_price _ _ _ _ (fun _ _=>rfl)
  rw [bill _ _ _ path.once,price_perm _ (path.use.1.trans panel.axes),
    ParityOptimal.price_append,charge,masked] at eq
  grind only

theorem Thread.contact (panel : Panel g w X Y R)
    (nonzero : price w.p (R.filter (w.sets k))≠0) : ∃r,Pivot g w k r := by
  have no : w.link k∉es := fun h=>nonzero (path.trivial v m panel h)
  obtain ⟨l,r⟩ := endsOf v m
  have row : (w.link k).1∈g.rows := List.mem_append_right _ l
  have col : (w.link k).2∈g.cols := List.mem_append_right _ r
  have mem : tip w k∈ends es := by
    apply path.use.1.mem_iff.mpr
    rw [tip]
    split
    · exact List.mem_append_left _ (panel.rows l)
    exact List.mem_append_right _ (panel.cols r)
  obtain ⟨⟨i,j⟩,h,loc⟩ := ParityTight.ends_iff.mp mem
  have nz : g.M i j≠0 := path.use.2.2 _ h
  have cost : sep w.sets w.q w.cs i j=w.p i+w.p j := path.tight _ h
  obtain ⟨ri,cj⟩ := v.grounded.sparse.2 _ _ nz
  change tip w k=i ∨ tip w k=j at loc
  rcases loc with h₁|h₁
  · subst i
    have off : j≠bud w k := by
      intro eq
      apply no
      have z : (tip w k,j)=w.link k := by
        rw [eq,tip,bud]
        split
        · rfl
        next e =>
          rw [tip,ite_eq_right e] at ri
          exact False.elim (Shelf.noCross v.grounded.sparse ri col)
      exact z ▸ h
    exact ⟨j,m,(arrive v m (.inl nz)).resolve_right off,.inl nz,cost⟩
  subst j
  have off : i≠bud w k := by
    intro eq
    apply no
    have z : (i,tip w k)=w.link k := by
      rw [eq,bud,tip]
      split
      next e =>
        rw [tip,ite_eq_left e] at cj
        exact False.elim (Shelf.noCross v.grounded.sparse row cj)
      rfl
    exact z ▸ h
  exact ⟨i,m,(arrive v m (.inr nz)).resolve_right off,.inr nz,by
    rw [sep_symm,cost,AddCommMonoid.add_comm]⟩

omit path in
theorem Panel.contact [Std.IsLinearOrder P] [OrderedAdd P] (panel : Panel g w X Y R)
    (nonzero : price w.p (R.filter (w.sets k))≠0) : ∃r,Pivot g w k r := by
  obtain ⟨es,h⟩ := panel.thread v
  exact h.contact v m panel nonzero

#print axioms Thread.trivial
#print axioms Thread.contact
#print axioms Panel.contact
end Spine
end Gauge
end Reopen
end Exit
end PortChart

