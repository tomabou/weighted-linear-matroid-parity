import PortChartChargeZero
import PortChartDeskKeep
import ForestFacing

/-! A concrete per-bud ledger, not a terminal certificate. Each normal cut has exactly one ordered pair of axes paying its charge, and the membership matrix separates precisely its owner pair. This includes zero charges so that a later positive tick cannot create a spurious even set. -/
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

structure Books (P : Type) where
  cs : List Nat
  link : Nat → Nat × Nat
  sets : Nat → Nat → Bool
  q : Nat → Lex P
  p : Nat → Lex P

def Books.ds (w : Books P) : Pairs Nat := w.cs.map w.link

structure Network (u : Input F P) (a : Desk F P) (mark : Nat → Option Nat)
    (w : Books P) : Prop where
  layout : a.shelf.Layout w.ds
  loc : Local a w.sets w.cs
  unique : w.cs.Nodup
  whole : ∀ e∈graph u,a.s.g.block e.1=a.s.g.block e.2
  inner : ∀ l∈w.cs,a.s.g.block (w.link l).1=a.s.g.block (w.link l).2
  real : ∀ k∈w.cs,∀ e∈graph u,w.sets k e.1=w.sets k e.2
  own : ∀ k∈w.cs,∀ l∈w.cs,w.sets k (w.link l).1≠w.sets k (w.link l).2 ↔ k=l
  marks : ∀ k i,mark k=some i→i∈a.shelf.axes ∧ a.s.g.block i=k ∧
    ∀ j∈w.cs,w.sets j i=false

structure Escrow (sc : Scalars P) (u : Input F P) (a : Desk F P)
    (mark : Nat → Option Nat) (w : Books P) : Prop extends Network u a mark w where
  ff : ∀ e∈graph u,col a.shelf.rows w.p e.1 + col a.shelf.rows w.p e.2=tagged sc u e
  due : ∀ k∈w.cs,w.p (w.link k).1+w.p (w.link k).2=w.q k
  ledger : a.Ledger w.sets w.q w.cs w.p []
  passive : ∀ i∈a.shelf.axes, a.s.g.role i=.idle→
    a.s.g.h i = height w.sets w.cs w.p w.q i

variable {w : Books P}

omit [Field F] [DecidableEq F] [LE P] [IntModule P] [DecidableLE P] in
theorem Network.axes (ns : Network u a mark w) (v : k∈w.cs) :
    (w.link k).1 ∈ a.shelf.axes ∧ (w.link k).2 ∈ a.shelf.axes := by
  have m : w.link k∈w.ds := List.mem_map_of_mem v
  have sides : (w.link k).1∈a.shelf.D ∧ (w.link k).2∈a.shelf.E := by
    rw [ns.layout.1,ns.layout.2]
    exact ⟨List.mem_map_of_mem m,List.mem_map_of_mem m⟩
  exact ⟨List.mem_append_left _ (List.mem_append_right _ sides.1),
    List.mem_append_right _ (List.mem_append_right _ sides.2)⟩

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Network.odd (ns : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) (m : k∈w.cs) :
    pop (w.sets k) a.shelf.axes % 2=1 := by
  rw [pop_perm _ ns.layout.order,pop_append,←pop_perm _ g.part]
  have ordinary := crossing_parity (w.sets k) (graph u)
  rw [no_cross _ _ (ns.real k m)] at ordinary
  have dummy := crossing_parity (w.sets k) w.ds
  rw [Books.ds,own_dummy _ _ k _ ns.unique m (ns.own k m)] at dummy
  unfold Books.ds
  omega

theorem Escrow.paid (h : Escrow sc u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) :
    Charges sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E w.sets w.q w.cs w.p := by
  refine ⟨h.ff,fun k m _=>h.real k m,fun _ m _=>h.odd g m,?_⟩
  rw [h.layout.1,h.layout.2,price_perm _ (split_dummy w.ds)]
  exact dummy_price w.p w.q w.cs w.link h.due

omit [DecidableEq F] in
theorem Escrow.marked (h : Escrow sc u a mark w) (use : mark k=some d) :
    a.Ledger w.sets w.q w.cs w.p [d] := by
  refine ⟨h.ledger.nonneg,?_,h.ledger.prices,h.ledger.dual⟩
  intro i m;rw [List.mem_singleton.mp m];exact (h.marks k d use).2.2

theorem Escrow.valid (h : Escrow sc u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) :
    Feasible sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E a.shelf.M a.shelf.K
      w.sets w.q w.cs w.p :=
  Exit.ledger g h.layout h.ledger (h.paid g)

#print axioms Network.odd
#print axioms Escrow.paid
#print axioms Escrow.valid
end Exit
end PortChart
