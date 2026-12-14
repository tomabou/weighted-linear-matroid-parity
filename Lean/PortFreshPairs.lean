import PortLedger
import PortBill

/-!
A fresh-name supply which does not rely on old live names being dense.
Partition the physical domain into disjoint adjacent pairs. A live
endpoint can block at most one pair. Take an initial queue of six
times the logical line count, enough even if we consume one pair for
every root contraction and every pending-copy event. Retirements never
return a pair; the free list is rebuilt only at a new phase.
-/
namespace PortFreshPairs
open PortLedger PortBill

def clear (xs : List Nat) (i : Nat) := decide (2*i∉xs ∧ 2*i+1∉xs)
def all (W : Nat) (xs : List Nat) := (List.range (W/2)).filter (clear xs)
def quota (g : Nat) := 6*g
def queue (W g : Nat) (xs : List Nat) := (all W xs).take (quota g)
def demand (d : Record) := created d+d.inside.length

variable {g W i m n : Nat} {xs : List Nat} {d : Record}

theorem split (ys : List Nat) (p : Nat→Bool) :
    (ys.filter p).length+(ys.filter (fun i=> !(p i))).length=ys.length := by
  induction ys with
  | nil => rfl
  | cons v ys ih =>
    cases e : p v <;> simp only [List.filter_cons,e,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

theorem blocked (xs : List Nat) (W : Nat) :
    ((List.range (W/2)).filter (fun i => !(clear xs i))).length≤xs.length := by
  let bad := (List.range (W/2)).filter (fun i => !(clear xs i))
  have sub : bad⊆xs.map (fun x => x/2) := by
    intro i h
    have b : (!(clear xs i))=true := (List.mem_filter.mp h).2
    by_cases a : 2*i∈xs
    · exact List.mem_map.mpr ⟨2*i,a,by omega⟩
    have c : 2*i+1∈xs := by
      apply Classical.byContradiction
      intro v
      simp [clear,a,v] at b
    exact List.mem_map.mpr ⟨2*i+1,c,by omega⟩
  have size := FiveScanCost.capacity (List.nodup_range.filter _) sub
  rw [List.length_map] at size
  exact size

theorem count (W : Nat) (xs : List Nat) : W/2≤(all W xs).length+xs.length := by
  have e := split (List.range (W/2)) (clear xs)
  rw [List.length_range] at e
  rw [←e]
  exact Nat.add_le_add_left (blocked xs W) _

theorem enough (room : 32*g≤W) (card : xs.length≤6*g) :
    (queue W g xs).length=quota g := by
  apply List.length_take_of_le
  have e := count W xs
  unfold quota
  omega

theorem once (W g : Nat) (xs : List Nat) : (queue W g xs).Nodup :=
  ((List.nodup_range.filter _).take)

theorem availability (hi : i∈queue W g xs) :
    2*i+1<W ∧ 2*i∉xs ∧ 2*i+1∉xs := by
  obtain ⟨idx,free⟩ := List.mem_filter.mp (List.mem_of_mem_take hi)
  have h := List.mem_range.mp idx
  exact ⟨by omega,of_decide_eq_true free⟩

theorem cost (pos : 0<g) (v : Valid g d) : demand d≤quota g := by
  have lim := totals pos v
  have one := lim.births
  have two := lim.copied
  unfold demand quota
  omega

theorem fits (hm : 0<m) (le : m≤n) (v : Valid (lines m n) d)
    (axis : xs.length≤2*lines m n+2*(cuts d.start).length) :
    demand d≤(queue (physical n) (lines m n) xs).length := by
  obtain ⟨pos,room⟩ := dimensions hm le
  have top := forest_bound v.initial
  rw [enough room (by omega)]
  exact cost pos v

#print axioms availability
#print axioms enough
#print axioms fits
end PortFreshPairs
