import PortEpochLane
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Support, physical zero, actual unused queue, and the compact direct
cut table survive every first-epoch choice of a fresh pair and every
matrix shear of the deterministic sweep. -/
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Job Cmd)
open PortBill (physical lines)
open PortAtlas (Cycle Panel BootBound)
open PortFreshPairs (queue all clear quota)
open FiveStore (Store eval)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {orig x : Ctrl F P} {c b : Cycle F P} {t : Table}
    {s out : Store F} {rec : PortLedger.Record} {k g W : Nat} {xs : List Nat}


open PortChart.Exit (Books)
open ForestLine.Executable (Shelf)
open PortRoster (Roster)
variable {i j : Nat}

theorem FoldAt.axes {a z : Desk F P} {r : Roster} (h : FoldAt a z r i) (l : Nat) :
    l∈z.shelf.axes ↔ l∈a.shelf.axes ∨ l=i ∨ l=i+1 := by
  obtain ⟨u,v,h⟩ := h
  rcases h with ⟨_,p,q⟩|⟨_,p,q⟩ <;>
    simp only [Shelf.axes,Shelf.rows,Shelf.cols,u,v,p,q,List.mem_append,List.mem_cons] <;> grind

def Narrow (w : Books P) :=
  (∀ k∈w.cs,k<w.cs.length) ∧ (∀ k,k∉w.cs→w.link k=(0,0))

theorem Narrow.tag {w : Books P} (h : Narrow w) {a : Desk F P}
    (cut : ForestLine.Executable.Cutout) (z : Desk.Response) :
    Narrow (w.respond a cut i j z) := by
  cases z with
  | swing => exact h
  | scrub => exact h
  | fuse =>
    simp only [Books.respond,Books.folder]
    split
    · exact h
    have bound := boundedSpare h.1
    constructor
    · intro l hl
      change l∈Desk.spare w.cs::w.cs at hl
      change l<(Desk.spare w.cs::w.cs).length
      rw [List.length_cons]
      rcases List.mem_cons.mp hl with rfl|m
      · omega
      have := h.1 l m
      omega
    intro l hl
    change l∉Desk.spare w.cs::w.cs at hl
    have ne : l≠Desk.spare w.cs := fun e=>hl (List.mem_cons.mpr (.inl e))
    simp only [Books.attach,if_neg ne]
    exact h.2 _ (fun e=>hl (List.mem_cons_of_mem _ e))

theorem Lane.push (h : Lane D c s) {r : Roster}
    (shape : FoldAt c.desk (rolled c i j k).desk r (2*k))
    (pool : c.pool=k::xs) (next : b.pool=xs)
    (axis : b.desk.shelf.axes=(rolled c i j k).desk.shelf.axes)
    (keys : b.purse.cs=(tagged c i j k).cs) (link : b.purse.link=(tagged c i j k).link)
    (zero : ∀ l,2*k+1<l → StencilClipSpec.fresh (eval s) l l →
       StencilClipSpec.fresh (eval out) l l) : Lane D b out := by
  have lo := h.pool k (by rw [pool];exact List.mem_cons_self)
  have tail (l : Nat) : l∈b.desk.shelf.axes ↔ l∈c.desk.shelf.axes ∨ l=2*k ∨ l=2*k+1 := by
    rw [axis]
    exact shape.axes l
  have prior : Narrow c.purse := ⟨h.keys,h.off⟩
  have narrow : Narrow (tagged c i j k) :=
    prior.tag (a:=c.desk) (c.desk.indexedFork i j) _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro l m
    rcases (tail l).mp m with e|e|e
    · exact h.high l e
    · omega
    omega
  · intro l hi
    apply zero
    · exact Nat.lt_of_lt_of_le (Desk.spareGt ((tail _).mpr (.inr (.inr rfl)))) hi
    apply h.tail
    apply boundedSpare
    intro n m
    exact Nat.lt_of_lt_of_le (Desk.spareGt ((tail n).mpr (.inl m))) hi
  · intro l e
    apply h.pool
    rw [pool,←next]
    exact List.mem_cons_of_mem _ e
  · rw [keys];exact narrow.1
  rw [keys,link];exact narrow.2

#print axioms Lane.push
end PortStrips

