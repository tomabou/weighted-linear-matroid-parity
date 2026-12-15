import BoardNetAgain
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

theorem openRate (f : Faces q b.M pool)
    (center : s.desk.s.g.block i=s.desk.s.g.block D)
    (center' : s.desk.s.g.block d=s.desk.s.g.block D)
    (head : (pool (q.key i)).stem=d) (equal : q.key d=q.key i)
    (diff : i≠d)
    (visible : (Z).desk.s.candidate i=true ∨ (Z).desk.s.g.role i=.idle) :
    (Z).desk.s.g.role i=reverseRole ((Z).desk.s.g.role d) := by
  by_cases alive : (Z).desk.s.g.role d≠.minus
  · exact u.oriented lay h f center center' head equal alive diff
  have stem : (Z).desk.s.g.role d=.minus := Classical.byContradiction alive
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
    have top : x=d := by
      apply Classical.byContradiction
      intro away
      have send : (pool (q.key x)).send x d := by
        rw [Roster.send,root,ite_eq_right away]
      have plus := right.1.mpr send
      rw [stem] at plus;contradiction
    have site := left.2.1.mp (visible.resolve_right left.2.2)
    have port := site.resolve_left (fun same=>diff (same.trans root))
    rw [stem,reverseRole]
    apply left.1.mpr
    rw [Roster.send,root,ite_eq_left top]
    exact port
  have miss : q.key d ∉ keys q.key xs := by rw [equal];exact visit
  rw [(u.unused lay h center' miss).1] at stem
  contradiction

#print axioms openRate
end Calibration
end BoardCalendar
