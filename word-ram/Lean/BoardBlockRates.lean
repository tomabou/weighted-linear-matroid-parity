import BoardReleaseGuard
/-!
Inside the split, every constituent is either wholly unvisited,
or a booked wake. If its stem is not minus, its remaining points
are necessarily the reverse role, including non-candidates.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

open PortChart.Exit (reverseRole)
namespace Calibration
variable (u : Calibration s b k r g m sc δ)
  (lay : Inside q G b k g) (h : Thread (s.before b δ) b k g r m sc δ q pool e p xs)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "Y" => (Log.openArm (s.before b δ) b k m δ q pool r p xs)
local notation "D" => (bud b.w k)
include u lay h

theorem original (mi : i∈s.desk.shelf.axes)
    (away : s.desk.s.g.block i ≠ s.desk.s.g.block D) :
    (Z).desk.s.g.block i = s.desk.s.g.block i ∧
    (Z).desk.s.g.role i = s.desk.s.g.role i ∧
    (Z).desk.s.candidate i = s.desk.s.candidate i := by
  have z := h.exterior u.priced lay mi away
  rw [Log.tintOpen] at z
  exact ⟨z.1,z.2.1,z.2.2.1⟩

omit h lay in
theorem activePanel :
    (Z).desk.shelf.axes.Perm (retired b k m).w.panel := by
  have z := Thread.axes (p:=p) (xs:=xs) (pool:=pool) (q:=q) u.priced
  rw [Log.tintOpen] at z
  exact z

theorem unused (center : s.desk.s.g.block i=s.desk.s.g.block D)
    (free : q.key i∉keys q.key xs) :
    (Z).desk.s.g.role i=.idle ∧ (Z).desk.s.candidate i=false := by
  have loc := (u.priced.named (p:=p) (width:=xs.length) lay).ofRoute lay.layout h.route
  rw [Log.tintSpread] at loc
  let old := s.spread b k m δ q p xs.length
  have fresh : ∀ j∈keys q.key xs, old.desk.s.g.block i ≠ s.offset+j := by
    intro j mj
    rw [Log.splitKey,ite_eq_left center]
    exact fun e=> free ((Nat.add_left_cancel e).symm ▸ mj)
  have fixed : old.Fixed (Z) i := Log.fixed (off:=s.offset) loc fresh
  rw [fixed.role,fixed.named,Log.splitRole,ite_eq_left center]
  exact ⟨rfl,ite_eq_left center⟩

theorem oriented (f : Faces q b.M pool)
    (center : s.desk.s.g.block i=s.desk.s.g.block D)
    (center' : s.desk.s.g.block d=s.desk.s.g.block D)
    (head : (pool (q.key i)).stem=d) (equal : q.key d=q.key i)
    (active : (Z).desk.s.g.role d≠.minus) (diff : i≠d) :
    (Z).desk.s.g.role i=reverseRole ((Z).desk.s.g.role d) := by
  by_cases visit : q.key i∈keys q.key xs
  · obtain ⟨⟨x,y⟩,mem,same⟩ := List.mem_map.mp visit
    change q.key x=q.key i at same
    have valid := h.route.member mem
    have placed := h.placed
    rw [Log.tintOpen] at placed
    obtain ⟨a,n,book⟩ := Log.Packed.atLeg h.route placed.strip mem
    have root : (pool (q.key x)).stem=d := by rw [same,head]
    have own : s.desk.s.g.block x=s.desk.s.g.block D :=
      u.neg.block _ (lay.reach _ ((Tiles.listed.mp
        (lay.layout.pairFacts valid.1).1).1)).1 (lay.reach _ ((Tiles.listed.mp
          (lay.layout.pairFacts valid.1).1).1)).2
    have left := book.states i (by rw [Thread.status,Thread.status,ite_eq_left center,ite_eq_left own,same])
    have right := book.states d (by rw [Thread.status,Thread.status,ite_eq_left center',ite_eq_left own,same,equal])
    have used : (Z).desk.s.g.role d=.plus := by
      cases k0 : (Z).desk.s.g.role d with
      | plus => rfl
      | minus => exact False.elim (active k0)
      | idle => exact False.elim (right.2.2 k0)
    have outside : x≠d := by
      intro same
      have send := right.1.mp used
      rw [Roster.send,root,ite_eq_left same] at send
      exact f.apart _ valid.1.2.1 (root.symm ▸ send)
    have hidden : (Z).desk.s.g.role i≠.plus := by
      intro si
      have send := left.1.mp si
      rw [Roster.send,root,ite_eq_right outside] at send
      exact diff send
    rw [used,reverseRole]
    cases r : (Z).desk.s.g.role i with
    | idle => exact False.elim (left.2.2 r)
    | plus => exact False.elim (hidden r)
    | minus => rfl
  have miss : q.key d ∉ keys q.key xs := by rw [equal];exact visit
  rw [(u.unused lay h center visit).1,(u.unused lay h center' miss).1]
  rfl

#print axioms oriented
end Calibration
end BoardCalendar
