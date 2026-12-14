import PortArmEvict
import PortArmEntry
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The physical observation order is increasing owner id, not the
order of logical arms. Even with repeated keys, retiring all observed
donors is sufficient and never more expensive than the arm count.
Out-of-range unoccupied keys require no global sortedness assumption. -/
namespace PortChart.Exit.Sweeper
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store eval dense width)
open FiveStoreBudget (tick)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args fee cmd)
open RollCode (Tape)
open TensorBlocks (Table)
open PortOwnership (Owned Rules)
open ForestLine.Executable (Desk Frontline Shelf Book Cutout)
open ForestLine (Touch)
open ParityProjection (perform turn)
variable {F P : Type} {i j r d : Nat} {s z : Frontline F P}
  {a : Desk F P} {store post : Store F} {t : Table} {N b D : Nat} {x : Tape F}
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace Evict
open ForestLine.Executable.Desk (Response)
variable {keys : List Nat} {c : Cutout} {tag : Nat→Option Nat} {v w : Nat}

def pick (tag : Nat→Option Nat) (keys : List Nat) (i : Nat) : Option Nat :=
  if i∈keys then tag i else none

def roster (tag : Nat→Option Nat) (keys : List Nat) (N : Nat) :=
  (List.range N).filterMap (pick tag keys)

theorem restrict (f : Nat→Option Nat) (xs : List Nat) (nd : xs.Nodup)
    (inside : ∀ i∈xs,f i≠none→i∈keys) : (xs.filterMap f).length≤keys.length := by
  induction xs generalizing keys with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases eq : f i with
    | none =>
      simpa [eq] using ih tail (fun i m=>inside i (List.mem_cons_of_mem _ m))
    | some d =>
      have mem := inside i List.mem_cons_self (by rw [eq];simp)
      have short := List.length_erase_of_mem mem
      have pos := List.length_pos_of_mem mem
      have le := ih (keys:=keys.erase i) tail (by
        intro x m on
        have ne : x≠i := fun e=>fresh (e ▸ m)
        exact (List.mem_erase_of_ne ne).mpr (inside x (List.mem_cons_of_mem _ m) on))
      simp only [List.filterMap_cons,eq,List.length_cons]
      omega

theorem arity (tag : Nat→Option Nat) (keys : List Nat) (N : Nat) :
    (roster tag keys N).length≤keys.length := by
  apply restrict _ _ List.nodup_range
  intro i _ on
  exact Classical.byContradiction (fun off=>on (if_neg off))

theorem room (tag : Nat→Option Nat) (keys : List Nat) (N : Nat) :
    (roster tag keys N).length≤N := by
  simpa [roster] using List.length_filterMap_le (pick tag keys) (List.range N)

theorem live {w : Books P} {u : Input F P} (h : Network u a tag w)
    (within : ∀ i∈a.shelf.axes,i<N) (hd : d∈roster tag keys N) : d<N := by
  obtain ⟨k,_,m⟩ := List.mem_filterMap.mp hd
  unfold pick at m
  split at m
  · exact within _ (h.marks _ _ m).1
  contradiction

variable [Field F] [DecidableEq F] [IntModule P] [LE P]

theorem observed (fresh : a.shelf.Fresh (a.tag c v b)) (plan : a.s.Plan c v b)
    (own : Owned store (Stable a tag)) (small : ∀ i∈a.shelf.axes,a.s.g.block i<N)
    (h : Trace w store (roster tag (c.keys a.s.g.block) N) post j) :
    Owned post (Stable (a.clip c v b) (Response.fuse.next a c b tag)) ∧
      eval post=eval store ∧ j*w+width post≤width store+2*(roster tag (c.keys a.s.g.block) N).length := by
  apply h.effect own
  intro i d g safe
  have off : ¬a.s.activeKey c (a.s.g.block i) := fun hit=>
    safe (List.mem_filterMap.mpr ⟨_,List.mem_range.mpr (small _ g.1),(if_pos hit).trans g.2.2⟩)
  refine ⟨Shelf.axisRead.mpr (.inl g.1),g.2.1,?_⟩
  rw [(Band.untouched (mark:=tag) fresh plan g.1 off).1,Band.retained plan off]
  exact g.2.2

#print axioms arity
#print axioms live
#print axioms observed
end Evict
end PortChart.Exit.Sweeper
