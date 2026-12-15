import ForestDiary
import ForestMatching

/-!
# Exact probe-to-pivot interface, independent of how fresh names are supplied

The two row and column selections are compacted by filtering the
actual shelf. The unrestricted nonzero rectangle has a unique matching,
not only a unique matching in the tight-arc graph. Its rank is positive.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits ParityBR
  ParitySenderTrack ParitySenderPair ParityNonzero ParityBare
variable {F P : Type}

namespace Shelf
variable (s : Shelf F) (L : List Nat)

def chosenRows := take s.B L ++ take s.D L
def chosenCols := take s.N L ++ take s.E L

theorem rowList : s.chosenRows L = take s.rows L := by
  simp only [chosenRows,rows,take,List.filter_append]
theorem colList : s.chosenCols L = take s.cols L := by
  simp only [chosenCols,cols,take,List.filter_append]

theorem rowSub : s.chosenRows L ⊆ s.rows := by
  rw [rowList]; exact fun _ e => (List.mem_filter.mp e).1
theorem colSub : s.chosenCols L ⊆ s.cols := by
  rw [colList]; exact fun _ e => (List.mem_filter.mp e).1

variable [Field F] {s L}

theorem exactRectangle (sp : s.Sparse) (L : List Nat) :
    ParityAugment.Realizes (Touch s.M) s.M (s.chosenRows L) (s.chosenCols L) := by
  intro i hi j hj
  have row {x : Nat} (m : x ∈ s.chosenRows L ++ s.chosenCols L) (h : x ∈ s.rows) :
      x ∈ s.chosenRows L :=
    (List.mem_append.mp m).resolve_right (fun c => noCross sp h (s.colSub L c))
  have col {x : Nat} (m : x ∈ s.chosenRows L ++ s.chosenCols L) (h : x ∈ s.cols) :
      x ∈ s.chosenCols L :=
    (List.mem_append.mp m).resolve_left (fun r => noCross sp (s.rowSub L r) h)
  exact ⟨fun e => e.imp (fun l => ⟨row hi (sp.2 _ _ l).1,col hj (sp.2 _ _ l).2,l⟩)
      (fun r => ⟨row hj (sp.2 _ _ r).1,col hi (sp.2 _ _ r).2,r⟩),
    fun e => e.imp (fun l => l.2.2) (fun r => r.2.2)⟩

structure Cut (s : Shelf F) (L : List Nat) : Prop where
  listed : L.Perm (s.chosenRows L ++ s.chosenCols L)
  unique : (s.chosenRows L ++ s.chosenCols L).Nodup
  live : s.chosenRows L ≠ []
  supported : ∃ m, Only s.M (s.chosenRows L) (s.chosenCols L) m

namespace Cut
variable (c : s.Cut L)
include c

theorem mapped (name : Nat → Nat) :
    (L.map name).Perm ((s.chosenRows L).map name ++ (s.chosenCols L).map name) := by
  rw [←List.map_append]
  exact c.listed.map _

theorem ordinary (A : Nat → Nat → F) (eq : ∀ i ∈ s.chosenRows L,
    ∀ j ∈ s.chosenCols L, s.M i j = A i j) :
    ∃ m, Only A (s.chosenRows L) (s.chosenCols L) m := by
  obtain ⟨m,o⟩ := c.supported
  exact ⟨m,ParityAugment.transfer eq o⟩

theorem exact : (s.chosenRows L).length = (s.chosenCols L).length ∧
    ParityOptimal.minor s.M (s.chosenRows L) (s.chosenCols L) ≠ 0 := by
  obtain ⟨_,m⟩ := c.supported
  exact regular c.unique m

theorem timed : 0 < (s.chosenRows L).length ∧
    L.length = 2 * (s.chosenRows L).length := by
  have size := c.listed.length_eq
  have same := c.exact.1
  have pos := List.length_pos_iff.mpr c.live
  rw [List.length_append] at size
  omega

variable [DecidableEq F]

theorem recovered : Only s.M (s.chosenRows L) (s.chosenCols L)
    (ForestSquare.recover s.M (s.chosenRows L) (s.chosenCols L)) := by
  obtain ⟨m,o⟩ := c.supported
  have eq := ForestSquare.recoverEq c.unique o
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨h,inv,nz⟩ := o.1.row i hi
    rw [eq _ (List.mem_append_left _ hi),eq _ (List.mem_append_right _ h)]
    exact ⟨h,inv,nz⟩
  · intro j hj
    obtain ⟨h,inv⟩ := o.1.col j hj
    rw [eq _ (List.mem_append_right _ hj),eq _ (List.mem_append_left _ h)]
    exact ⟨h,inv⟩
  intro f hf i hi
  exact (o.2 _ hf _ hi).trans (eq _ (List.mem_append_left _ hi)).symm

#print axioms mapped
#print axioms ordinary
#print axioms exact
#print axioms timed
#print axioms recovered
end Cut
#print axioms rowList
#print axioms colList
#print axioms rowSub
#print axioms colSub
#print axioms exactRectangle
end Shelf

namespace Desk.LiveState
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {a : Desk F P} {x y : Nat} {d : Diary} {G : Graph Nat}

theorem walkCut (v : a.LiveState sc) (w : a.Window G) (p : d.Ports a G)
    (dual : ParityTight.Dual G (Touch a.shelf.M) Nat (Lex P))
    (h : a.meet = some (x,y)) (sep : a.ancestorAt x ≠ a.ancestorAt y) :
    a.shelf.Cut (d.walk a x y) := by
  let L := d.walk a x y
  have part : L.Perm (a.shelf.chosenRows L ++ a.shelf.chosenCols L) := v.partsAt w p h sep
  have ⟨nd,un⟩ := v.pathUnique w p h sep
  have unique := part.nodup_iff.mp nd
  obtain ⟨m,_,o⟩ := ParityAugment.forced dual (Shelf.exactRectangle v.sparse L)
    unique (ParityBRUnique.retype (fun _ => part.mem_iff) un)
  refine ⟨part,unique,?_,m,o⟩
  have sx := (v.found h).1.2.1
  have root := ParitySenderTrack.start (generated v.family sx).2
  have r : a.s.g.role (a.trackAt x).1 = .plus := by rw [v.trackRead sx]; exact root
  have m₀ : (a.trackAt x).1 ∈ L :=
    List.mem_append_left _ (List.mem_append_left _ (p.out _ r).1)
  intro bad
  have ne := List.mem_append.mp (part.mem_iff.mp m₀)
  rcases ne with hit|hit
  · rw [bad] at hit; contradiction
  have cx := (o.1.col _ hit).1
  rw [bad] at cx
  contradiction

#print axioms walkCut
end Desk.LiveState
end ForestLine.Executable
