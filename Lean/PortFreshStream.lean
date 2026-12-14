import PortFreshBank

/-! Literal scan order and the append-only invariant of the phase pool. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}


def scan (K i : Nat) (xs : List Nat) := ((List.range i).filter (clear xs)).take K
def next (K i : Nat) (ys : List Nat) (go : Bool) :=
  if K≤ys.length then ys else if go then ys++[i] else ys

theorem snoc (K i : Nat) (xs : List Nat) :
    scan K (i+1) xs=next K i (scan K i xs) (clear xs i) := by
  rw [scan,List.range_succ,List.filter_append,next,scan]
  let ys := (List.range i).filter (clear xs)
  by_cases full : K≤ys.length
  · rw [List.take_append_of_le_length full,List.length_take_of_le full]
    simp [ys]
  have h : ys.length<K := Nat.lt_of_not_ge full
  rw [List.take_of_length_le (Nat.le_of_lt h)]
  simp only [full,↓reduceIte]
  cases b : clear xs i
  · simp only [List.filter_cons,b,Bool.false_eq_true,↓reduceIte,List.filter_nil,List.append_nil]
    exact List.take_of_length_le (Nat.le_of_lt h)
  simp only [List.filter_cons,b,↓reduceIte,List.filter_nil]
  exact List.take_of_length_le (by rw [List.length_append,List.length_cons,List.length_nil];exact h)

structure Place (t : Table) (u : Input F P) (x : Ctrl F P) (i : Nat) (xs : List Nat) : Prop where
  out : x.index 10=base t u+1+xs.length
  zero : x.index 11=0
  point : x.index 12=extent t u+2*i
  raw : x.index 13=2*i
  filled : x.index 14=xs.length
  lim : x.index 15=cap u
  dim : x.index (header t)=physical u.n
  ptr : x.index (base t u)=base t u+1
  cells : Words x (base t u+1) xs

theorem Place.quiet (v : Place t u x i xs) (h : Untouched x y 17 18) :
    Place t u y i xs := by
  have b := before t u
  refine ⟨(h.same _ (by decide)).trans v.out,(h.same _ (by decide)).trans v.zero,
    (h.same _ (by decide)).trans v.point,(h.same _ (by decide)).trans v.raw,
    (h.same _ (by decide)).trans v.filled,(h.same _ (by decide)).trans v.lim,
    (h.same _ (by omega)).trans v.dim,(h.same _ (by omega)).trans v.ptr,?_⟩
  intro j k e
  exact (h.same _ (by omega)).trans (v.cells j k e)

theorem Words.append (v : Words x p xs)
    (keep : ∀ j, p≤j → j<p+xs.length → y.index j=x.index j)
    (e : y.index (p+xs.length)=2*i) : Words y p (xs++[i]) := by
  intro j k hk
  by_cases old : j<xs.length
  · rw [List.getElem?_append_left old] at hk
    exact (keep _ (by omega) (by omega)).trans (v j k hk)
  have eq := (List.getElem?_eq_some_iff.mp hk)
  obtain ⟨lt,_⟩ := eq
  rw [List.length_append,List.length_cons,List.length_nil] at lt
  have n : j=xs.length := by omega
  subst j
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hk
  have e' : i=k := Option.some.inj hk
  exact e' ▸ e

theorem idle (h : Shows (physical u.n) r false R C) (enc : Encoded t u r x)
    (hi : i<physical u.n) : x.index (extent t u+i)=0 ↔ i∉R++C := by
  rw [enc i hi,List.mem_append]
  have a := h.rows i hi
  have b := h.cols i hi
  rw [←a,←b]
  cases r i <;> decide

#print axioms snoc
#print axioms Place.quiet
#print axioms Words.append
#print axioms idle
end PortFreshBank
