import PortChartMotionPair

/-! Full pulse on physical local books. Internal DF2 is preserved by exact cancellation of the two sides even at hidden labels, and exterior DF2 follows from the scanner's feasibility result at the true exposed heights. -/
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

def Books.falling (w : Books P) (a : Desk F P) (mark : Nat → Option Nat) (k : Nat) : Bool :=
  match mark (a.s.g.block (w.link k).1) with
  | none => false
  | some d => decide ((d=(w.link k).1 ∨ d=(w.link k).2) ∧ a.s.g.role d=.plus)

def Books.limit (w : Books P) (a : Desk F P) (mark : Nat → Option Nat) (δ : Lex P) : Prop :=
  ∀ k∈w.cs,w.falling a mark k=true→δ+δ≤w.q k+w.q k

namespace Ports
variable (z : Ports a mark w) (h : Escrow sc u a mark w)
include z h
omit [DecidableEq F] in
theorem shifted
    (available : a.s.candidate i=true ∨ a.s.g.role i=.idle)
    (m : i∈a.shelf.axes) (δ : Lex P) :
    let out := w.tick a mark δ
    (a.bump δ).s.g.h i=height out.sets out.cs out.p out.q i := by
  have eq : a.s.g.h i=height w.sets w.cs w.p w.q i :=
    available.elim (h.ledger.prices i) (h.passive i m)
  change move (a.s.g.role i) (a.s.g.h i) δ=_
  rw [eq,←z.movedHeight h.toNetwork m available δ]

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [DecidableEq F] in
theorem tickSafe (pos : 0≤δ) (limit : w.limit a mark δ) (m : k∈w.cs) :
    0≤(w.tick a mark δ).q k := by
  obtain ⟨d,key⟩ := z.cover _ m
  obtain ⟨l,ml,_,ql,rest⟩ := z.owner h.toNetwork key δ
  have current := h.ledger.nonneg _ m
  by_cases diff : k≠l
  · rw [rest _ m diff rfl]; exact current
  have kl : k=l := Classical.byContradiction diff
  rw [kl,ql]
  have old := h.ledger.nonneg _ ml
  cases role : a.s.g.role d with
  | idle => simp only [move];grind
  | minus => simp only [move];grind
  | plus =>
    have ne : (w.tick a mark δ).q l=w.q l+
        (velocity a mark δ (w.link l).1+velocity a mark δ (w.link l).2) := rfl
    by_cases on : d=(w.link l).1 ∨ d=(w.link l).2
    · have dec : w.falling a mark l=true := by
        unfold Books.falling
        rw [←kl] at on ⊢
        simp only [key,decide_eq_true_eq]
        exact ⟨on,role⟩
      have := limit _ ml dec
      simp only [move]; grind
    have d₁ : (w.link l).1≠d := fun e=>on (.inl e.symm)
    have d₂ : (w.link l).2≠d := fun e=>on (.inr e.symm)
    rw [kl] at key
    simp only [velocity,←h.inner l ml,key,ite_eq_right d₁,ite_eq_right d₂] at ne
    rw [role] at ql
    grind

omit [DecidableEq F] in
theorem paidStep (p : Plain u a mark) (v : a.LiveState sc) (o : a.Oriented) (op : OpenEdges a)
    (new : (a.bump δ).LiveState sc) :
    let out := w.tick a mark δ
    ForestLine.CutShear.Feasible w.sets out.q w.cs out.p a.shelf.M := by
  intro out i j nz
  obtain ⟨xi,xj⟩ := v.sparse.2 _ _ nz
  have mi : i∈a.shelf.axes := List.mem_append_left _ xi
  have mj : j∈a.shelf.axes := List.mem_append_right _ xj
  by_cases eq : a.s.g.block i=a.s.g.block j
  · have non := p.avoid v.sparse o nz eq
    obtain ⟨d,key⟩ := Option.ne_none_iff_exists'.mp non
    have diff : i≠j := by
      intro same
      have l := o.1 _ xi
      have r := o.2 _ xj
      exact Bool.false_ne_true (r.symm.trans (same ▸ l))
    change sep w.sets (w.tick a mark δ).q w.cs i j ≤
      w.p i+velocity a mark δ i+(w.p j+velocity a mark δ j)
    rw [z.innerCost h.toNetwork mi mj key eq diff δ]
    have := h.ledger.dual _ _ nz
    grind
  have hit : Touch a.shelf.M i j := .inl nz
  have visible := new.dual i j eq nz
  rw [z.shifted h (op _ _ hit eq) mi δ,z.shifted h (op _ _ hit.symm (Ne.symm eq)) mj δ]
    at visible
  have dis : ∀ k∈w.cs,w.sets k i=true→w.sets k j=true→out.q k=0 :=
    fun _ m x y=>False.elim (eq (h.loc.block _ m _ _ x y))
  rw [Border.disjoint dis]
  change 0≤out.p i-depth w.sets out.q w.cs i+(out.p j-depth w.sets out.q w.cs j) at visible
  grind

theorem tick (p : Plain u a mark)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (v : a.LiveState sc) (o : a.Oriented) (op : OpenEdges a)
    (new : (a.bump δ).LiveState sc) (pos : 0≤δ) (limit : w.limit a mark δ) :
    Escrow sc u (a.bump δ) mark (w.tick a mark δ) := by
  refine ⟨h.toNetwork.ticked,?_,?_,⟨fun _ m=>z.tickSafe h pos limit m,
    fun _ m=>by contradiction,fun i on=>z.shifted h (.inl on) (v.bound _ on) δ,
    z.paidStep h p v o op new⟩,fun i m idle=>z.shifted h (.inr idle) m δ⟩
  · intro e m
    exact (z.realPair h.toNetwork p g o e m δ).trans (h.ff e m)
  intro l m
  have := h.due l m
  simp only [Books.tick]
  grind

#print axioms tickSafe
#print axioms paidStep
#print axioms tick
end Ports
end Exit
end PortChart
