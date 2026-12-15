import WordRAMAdd

namespace WordRAM
open WordGram

def layer : Cmd := .both copyDigits (.both copyOff saveDiag)
def register : Cmd := .loop .blk (.reg .blocks) layer
def layerCost (w m k : Nat) := digitFee w k + (offFee m k + diagFee k)
def insertCost (r w m k : Nat) := 4+r*(layerCost w m k+3)

variable {b k m r w a u t : Nat} {h h' : Mem b} {ρ : Env b}
  {xs : Terms Nat} {V : Store} {q : Int}

structure Slice (V : Store) (m w t : Nat) (h : Mem b) : Prop where
  digit : ∀ i ≤ m, ∀ d < w, get h .digit t i d = V i (t,d)
  gramEntry : ∀ i ≤ m, ∀ j ≤ m, get h .gram t i j = gram V (cells w t) i j

theorem Slice.advance (e : Better V w h h') (st : Small b t)
    (sm : Small b m) (sw : Small b w) (p : Slice V m w t h) : Slice V m w t h' :=
  ⟨fun i hi d ld => e.done .digit t i d st (sm.down hi)
      (sw.down (Nat.le_of_lt ld)) (p.digit i hi d ld),
   fun i hi j hj => e.done .gram t i j st (sm.down hi) (sm.down hj) (p.gramEntry i hi j hj)⟩

theorem layer_ok (s : Insert h ρ V xs m r w a u q)
    (blk : atReg ρ .blk t) (ht : t < r) :
    ∃ h', Exec h ρ layer h' (layerCost w m xs.length) ∧ Better V w h h' ∧
      Slice V m w t h' := by
  obtain ⟨x,ex,bx,digits⟩ := save_digits s blk ht
  obtain ⟨y,ey,byx,offs⟩ := save_off (s.advance bx) blk ht
  obtain ⟨z,ez,bz,diag⟩ := save_diag (s.advance (bx.trans byx)) blk ht
  have good := bx.trans (byx.trans bz)
  have old := (s.advance good).table
  refine ⟨z,.both ex (.both ey ez),good,⟨?_,?_⟩⟩
  · intro i hi d hd
    rcases Nat.lt_or_eq_of_le hi with il | rfl
    · exact old.digits t ht i il d hd
    exact (byx.trans bz).done .digit t _ d blk.small s.labels.small
      (s.call.width.small.down (Nat.le_of_lt hd)) (digits d hd)
  intro i hi j hj
  rcases Nat.lt_or_eq_of_le hi with il | rfl
  · rcases Nat.lt_or_eq_of_le hj with jl | rfl
    · exact old.matrix t ht i il j jl
    exact bz.done .gram t i _ blk.small (s.labels.small.down hi) s.labels.small (offs _ il).2
  rcases Nat.lt_or_eq_of_le hj with jl | eq
  · exact bz.done .gram t _ j blk.small s.labels.small (s.labels.small.down hj) (offs _ jl).1
  subst j
  exact diag

/-- A fixed program extends the represented prefix of the table, preserving
prior entries and the term operands. V m is a mathematical specification
only; it is never read in the computation. -/
theorem register_ok (s : Insert h ρ V xs m r w a u q) :
    ∃ h', Exec h ρ register h' (insertCost r w m xs.length) ∧
      Packed h' m a xs ∧ Table h' V (m+1) r w := by
  have run : ∃ h', Exec h ρ register h' (insertCost r w m xs.length) ∧
      Better V w h h' ∧ ∀ t < r, Slice V m w t h' := by
    refine expand (V := V) (w := w) (fee := layerCost w m xs.length)
      s.call.blocks (Slice V m w) ?_ ?_
    · exact fun _ ht _ _ e => Slice.advance e (s.call.blocks.small.down (Nat.le_of_lt ht))
        s.labels.small s.call.width.small
    intro t lt x e
    exact layer_ok ((s.advance e).set (i := .blk) (k := t) (by decide))
      (one_bound (s.call.blocks.small.down (Nat.le_of_lt lt))) lt
  obtain ⟨h',exec,e,ok⟩ := run
  refine ⟨h',exec,e.pack s.packed,⟨?_,?_⟩⟩
  · exact fun t ht i hi => (ok t ht).digit i (Nat.le_of_lt_succ hi)
  exact fun t ht i hi j hj => (ok t ht).gramEntry i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj)

theorem compare_price (r w k : Nat) :
    queryCost r w k ≤ 8 + 20 * WordBudget.query r w (k+1) := by
  have q : quadCost k+7 ≤ 20*((k+1)*(k+1)) := by
    simp only [quadCost,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
    rw [Nat.mul_assoc 20 k k]
    omega
  have d : 9+k*17 ≤ 20*(k+1) := by omega
  have p := Nat.mul_le_mul_left r q
  have v := Nat.mul_le_mul_left w d
  rw [Nat.mul_left_comm r 20] at p
  rw [Nat.mul_left_comm w 20, Nat.mul_comm w (k+1)] at v
  unfold queryCost inspectCost WordBudget.query
  rw [Nat.mul_add 20]
  omega

theorem register_price (r w m k : Nat) :
    insertCost r w m k ≤ 4 + 34 * WordBudget.insert (r*w) r m (k+1) := by
  have q : 4+(4+diagFee k)+3 ≤ 34*((k+1)*(k+1)) := by
    simp only [diagFee,quadCost,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
    rw [Nat.mul_assoc 34 k k]
    omega
  have d := Nat.mul_le_mul_left w
    (show 4+(4+k*17+1+1)+3 ≤ 34*(k+1) by omega)
  have o := Nat.mul_le_mul_left m
    (show (1+1+1+entryFee k+1)+(1+1+1+entryFee k+1)+3 ≤ 34*(k+1) by
      unfold entryFee; omega)
  rw [Nat.mul_left_comm w 34] at d
  rw [Nat.mul_left_comm m 34] at o
  have h : layerCost w m k + 3 ≤ 34*(w*(k+1))+(34*(m*(k+1))+34*((k+1)*(k+1))) := by
    unfold layerCost digitFee offFee
    omega
  have p := Nat.mul_le_mul_left r h
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_left_comm r 34, Nat.mul_add r (w*(k+1)),
    ← Nat.mul_assoc r w] at p
  exact Nat.add_le_add_left p 4

#print axioms register_ok
#print axioms register_price
#print axioms compare_price
end WordRAM
