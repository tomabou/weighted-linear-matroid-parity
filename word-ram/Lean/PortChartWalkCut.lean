import PortChartOpenRun
import PortChartEscrowRun
import ForestWalkCut

/-!
# The normalized, charged search table is a genuine augmentation graph

The only metadata required for a unique matrix matching is a local
port table for each active block. We use the actual Desk.meet, not a
free collision or a separate guessed orientation, and the normalized
ground matrix is the same one used by the physical cursor.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}

def Books.wires (w : Books P) (a : Desk F P) : ParityBR.Graph Nat where
  edge i j := Touch a.shelf.M i j ∧ sep w.sets w.q w.cs i j = w.p i + w.p j
  pos H := ∃ k ∈ w.cs, 0 < w.q k ∧ H = (fun i => w.sets k i = true)

namespace Escrow
variable (e : Escrow sc u a mark w)

def support (e : Escrow sc u a mark w) :
    ParityTight.Dual (w.wires a) (Touch a.shelf.M) Nat (Lex P) where
  h := w.p
  S := w.sets
  q := w.q
  cs := w.cs
  nonneg := e.ledger.nonneg
  feasible := by
    intro i j z
    rcases z with m|m
    · exact e.ledger.dual i j m
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
    exact e.ledger.dual j i m
  edge := fun _ _ => Iff.rfl
  pos := fun _ => Iff.rfl

include e

theorem window (live : a.LiveState sc) (op : OpenEdges a) : a.Window (w.wires a) := by
  refine ⟨?_,?_,fun _ _ h => (Shelf.places live.sparse h.1).1,
    fun _ _ out edge => op _ _ edge.1 out,?_⟩
  · rintro _ ⟨k,m,_,rfl⟩ i j hi hj
    exact e.loc.block k m i j hi hj
  · intro i j h
    refine ⟨h.1.symm,?_⟩
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
    exact h.2
  intro i j out ci cj
  change (Touch a.shelf.M i j ∧ sep _ _ _ _ _ = _) ↔ _
  rw [e.ledger.prices _ ci,e.ledger.prices _ cj,ParityProgressNext.separate
    (fun k m b => Bool.eq_false_iff.mpr (fun t => out (e.loc.block k m i j b t)))]
  unfold ParityProgressWitness.height
  grind

variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]

theorem transaction (live : a.LiveState sc) (op : OpenEdges a)
    (ports : d.Ports a (w.wires a))
    (contact : a.meet = some (x,y)) (apart : a.ancestorAt x ≠ a.ancestorAt y) :
    a.shelf.Cut (d.walk a x y) :=
  live.walkCut (e.window live op) ports e.support contact apart

omit e in
theorem stopped (ready : s.Ready sc (normalized u) u.rows (ends (graph u)))
    (record : Escrow sc u s.desk s.mark w) (op : OpenEdges s.desk)
    (ports : d.Ports s.desk (w.wires s.desk))
    (terminal : s.next = none) (someHit : s.desk.meet ≠ none) :
    ∃ x y, s.desk.meet = some (x,y) ∧ s.desk.ancestorAt x ≠ s.desk.ancestorAt y ∧
      s.desk.shelf.Cut (d.walk s.desk x y) := by
  rcases ready.halt terminal with no|⟨x,y,m,diff,_⟩
  · exact False.elim (someHit no.1)
  exact ⟨x,y,m,diff,record.transaction ready.live op ports m diff⟩

theorem labelled (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (live : a.LiveState sc) (op : OpenEdges a) (ports : d.Ports a (w.wires a))
    (tr : d.Traces a (w.wires a) (graph u))
    (contact : a.meet = some (x,y)) (apart : a.ancestorAt x ≠ a.ancestorAt y) :
    let L := d.walk a x y
    Hit (live.bookAtlas (e.window live op) ports) x y a.shelf.B (graph u)
      (take a.shelf.B L) (take a.shelf.D L) (take a.shelf.N L) (take a.shelf.E L) := by
  have nd := g.sparse.1
  have real : (a.shelf.B ++ a.shelf.N).Nodup := by
    rw [Shelf.axes,Shelf.rows,Shelf.cols] at nd
    simp only [List.nodup_append,List.mem_append] at nd ⊢
    grind
  exact live.selected _ _ contact apart tr
    (ParitySenderReal.nd_lines (g.part.nodup_iff.mpr real)) e.whole

#print axioms window
#print axioms transaction
#print axioms stopped
#print axioms labelled
end Escrow
end PortChart.Exit
