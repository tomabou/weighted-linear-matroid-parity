import ForestInput

/-!
The actual masked normal pivot in either orientation. The sender
matrix uses old real axes only; the inserted tip never sends and the
bud is an entrance. The real fundamental matrix is recovered by the
new dummy pivot (BT1); the source case uses the unchanged matrix.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestErasure ParityBud ParityBridge
variable {F P : Type} {u : Input F P}

def tip (u : Input F P) := 2*(u.g + u.m/2)
def bud (u : Input F P) := tip u + 1

theorem fresh {k : Nat} (m : k/2 ∈ ids u) : k ≠ tip u ∧ k ≠ bud u := by
  have e : k/2 < u.g + u.m/2 := List.mem_range.mp m
  unfold bud tip
  omega

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z}

#print axioms fresh

namespace Post
variable (q : Post w)

noncomputable def table : Nat → Nat → F :=
  match q.parent,q.gate with
  | some r,some g =>
    if r.val ∈ t.B then
      ParityInsert.create false (mask q.lines) (mask q.lines) t.M r.val g (tip u) (bud u)
    else
      ParityInsert.create true (mask q.lines) (mask q.lines) t.M r.val g (bud u) (tip u)
  | _,_ => t.M

def edge := adjacent q.table (fun x => decide (x ∈ t.B)) id
def tightEdge (x y : Nat) := q.edge x y ∧ z.h x + z.h y = 0

theorem budOut : mask q.lines (bud u) = false :=
  outside (fun h => (fresh (q.reached _ h).1).2 rfl)

theorem erased (v : ParityPriceEvent.Valid u sc t)
    (r : Nat) (pr : q.parent.map axis = some r) (j : Nat) (inside : mask q.lines j = true) :
    ¬q.edge j r ∧ ¬q.edge r j := by
  obtain ⟨a,pa,ar⟩ := Option.map_eq_some_iff.mp pr
  subst r
  rcases q.pivot with ⟨pn,_⟩|⟨b,g,pb,pg,out,_,nz⟩
  · rw [pa] at pn; contradiction
  rw [pa] at pb
  cases pb
  have rt := (fresh ((plus u t.B z.h z.forest a.val).mp a.property).1).1
  have mo := outside out
  rcases nz with ⟨row,_,piv⟩|⟨_,_,piv⟩
  · have zero : q.table a.val j = 0 := by
      simp only [table,pa,pg,ite_eq_left row]
      exact clear piv mo q.budOut rt inside
    simp [edge,adjacent,axis,row,zero]
  have col := (ParityPriceEvent.split u sc v _ _ piv).2.1
  have zero : q.table j a.val = 0 := by
    simp only [table,pa,pg,ite_eq_right col]
    exact reversed piv mo q.budOut rt inside
  simp [edge,adjacent,axis,col,zero]

theorem recovers {x y : Nat} (hx : x/2 ∈ ids u) (hy : y/2 ∈ ids u) :
    (q.parent = none ∧ q.table x y = t.M x y) ∨
    (∃ r, q.parent = some r ∧
      schur q.table (if r.val ∈ t.B then tip u else bud u)
        (if r.val ∈ t.B then bud u else tip u) x y = t.M x y) := by
  rcases q.pivot with ⟨root,_⟩|⟨r,g,pa,pg,_⟩
  · exact .inl ⟨root,by rw [table,root]⟩
  refine .inr ⟨r,pa,?_⟩
  by_cases row : r.val ∈ t.B
  · simp only [table,pa,pg,ite_eq_left row,ParityInsert.create,Bool.false_eq_true,↓reduceIte]
    exact ParityInsert.recover _ _ _ (fresh hx).1 (fresh hy).2
  simp only [table,pa,pg,ite_eq_right row,ParityInsert.create,↓reduceIte]
  exact ParityInsert.recover _ _ _ (fresh hx).2 (fresh hy).1

theorem represents (v : ParityPriceEvent.Valid u sc t) :
    ∃ rows cols K, rows.length = cols.length ∧ rows.length ≤ 1 ∧
      Represents (ParityPad.matrix u) u.rows t.B t.N rows cols q.table K := by
  have real (i : Nat) (hi : i ∈ t.B ++ t.N) : i/2 ∈ ids u :=
    (live_iff u i).mp (v.part.mem_iff.mpr hi)
  have rowT : tip u ∉ t.B++[] := by
    intro h
    exact (fresh (real _ (List.mem_append_left _ (by simpa using h)))).1 rfl
  have colT : tip u ∉ t.N++[] := by
    intro h
    exact (fresh (real _ (List.mem_append_right _ (by simpa using h)))).1 rfl
  have rowD : bud u ∉ t.B++[] := by
    intro h
    exact (fresh (real _ (List.mem_append_left _ (by simpa using h)))).2 rfl
  have colD : bud u ∉ t.N++[] := by
    intro h
    exact (fresh (real _ (List.mem_append_right _ (by simpa using h)))).2 rfl
  rcases q.pivot with ⟨root,_⟩|⟨r,g,pa,pg,_⟩
  · rw [table,root]; exact ⟨[],[],_,rfl,by decide,v.rep⟩
  by_cases row : r.val ∈ t.B
  · simp only [table,pa,pg,ite_eq_left row]
    exact ⟨[tip u],[bud u],_,rfl,Nat.le_refl _,ParityInsert.create_ok v.rep rowT colD false _ _ _ _⟩
  simp only [table,pa,pg,ite_eq_right row]
  exact ⟨[bud u],[tip u],_,rfl,Nat.le_refl _,ParityInsert.create_ok v.rep rowD colT true _ _ _ _⟩
#print axioms budOut
#print axioms erased
#print axioms recovers
#print axioms represents

end Post
end ForestLine
