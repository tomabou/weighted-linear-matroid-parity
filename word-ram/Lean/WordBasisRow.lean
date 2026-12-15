import WordCPUAppend
/-! Unit-vector bootstrap for the Gram engine. Addresses start at 1,
leaving label 0 for a real zero, and any extra slack rows remain zero.
The main bank can be populated independently. -/
namespace WordRAM.Native.Basis
open WordGram Ordinary ParityCode Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {b r m w i j d k t u n p a K : Nat} {ρ : Env b} {h g : Mem b}
  {x y z : Int}

def addr (w : Nat) (c : Coord) := c.1*w+c.2+1
def vector (w : Nat) : Store := fun i c => if i=addr w c then 1 else 0

theorem norm (w i : Nat) (c : Coord) : (vector w i c).natAbs≤16 := by
  unfold vector;split <;> decide

def mass (w t i n : Nat) := gram (vector w) (cells n t) i i

theorem total (w t i n : Nat) :
    mass w t i (n+1)=mass w t i n+vector w i (t,n) := by
  have append (cs : List Coord) :
      dot (vector w i) (vector w i) (cs++[(t,n)])=
        dot (vector w i) (vector w i) cs+vector w i (t,n) := by
    induction cs with
    | nil => unfold vector;simp [dot];split <;> decide
    | cons c cs ih =>
      rw [List.cons_append,dot.eq_2,dot.eq_2,ih,Int.add_assoc]
  unfold mass gram cells
  rw [List.range_succ,List.map_append,List.map_singleton]
  exact append _

theorem absMass (w t i n : Nat) : (mass w t i n).natAbs≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total]
    have : (vector w i (t,n)).natAbs≤1 := by unfold vector;split <;> decide
    omega

theorem disjoint (ne : i≠j) : gram (vector w) (cells w t) i j=0 := by
  suffices ∀cs : List Coord,dot (vector w i) (vector w j) cs=0 from this _
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [dot.eq_2,ih]
    unfold vector;split <;> split <;> first | contradiction | omega

structure Plan (ρ : Env b) (m r w : Nat) : Prop where
  blocks : atReg ρ .blocks r
  width : atReg ρ .width w
  labels : atReg ρ .labels m
  one : atReg ρ .seen 1
  neg : atReg ρ .scale (-1)
  room : r*w+1≤m

theorem Plan.bind (pl : Plan ρ m r w) {j : Reg} {k : Nat}
    (jok : j=.blk ∨ j=.old ∨ j=.dig ∨ j=.tj ∨ j=.ti ∨ j=.inner) :
    Plan (WordRAM.bind ρ j k) m r w :=
  ⟨one_saved pl.blocks (by grind),one_saved pl.width (by grind),
   one_saved pl.labels (by grind),one_saved pl.one (by grind),
   one_saved pl.neg (by grind),pl.room⟩

def ordinal := Expr.add (.add (.mul (.reg .blk) (.reg .width)) (.reg .dig)) (.reg .seen)
def sample := Expr.test (.add ordinal (.mul (.reg .scale) (.reg .old))) (.reg .seen) .zero
def accumulate := Expr.add (.reg .inner) sample
def diagonal := Expr.fold .dig .inner (.reg .width) accumulate

def digit := Cmd.store .digit (.reg .blk) (.reg .old) (.reg .dig) sample
def clear := Cmd.store .gram (.reg .blk) (.reg .old) (.reg .tj) .zero
def stamp := Cmd.store .gram (.reg .blk) (.reg .old) (.reg .old) diagonal
def line := Cmd.both (.loop .dig (.reg .width) digit)
  (.both (.loop .tj (.reg .labels) clear) stamp)
def panel := Cmd.loop .old (.reg .labels) line
def init := Cmd.loop .blk (.reg .blocks) panel

theorem sample_ok (plan : Plan ρ m r w)
    (blk : atReg ρ .blk t) (row : atReg ρ .old i) (col : atReg ρ .dig d)
    (ht : t<r) (hd : d<w) :
    Eval h ρ sample (vector w i (t,d)) 13 := by
  have slot := plan.labels.small
  have root := Nat.mul_le_mul_right w ht
  rw [Nat.succ_mul] at root
  have room := plan.room
  have mul : Eval h ρ (.mul (.reg .blk) (.reg .width)) ((t*w : Nat) : Int) 3 := by
    rw [Int.natCast_mul]
    exact .mul (var_read blk) (var_read plan.width)
      (by rw [←Int.natCast_mul];exact nat_fits (slot.down (by omega)))
  have pos : Eval h ρ (.add (.mul (.reg .blk) (.reg .width)) (.reg .dig))
      ((t*w+d : Nat) : Int) 5 := by
    rw [Int.natCast_add]
    exact .add mul (var_read col) (by rw [←Int.natCast_add];exact nat_fits (slot.down (by omega)))
  have val : Eval h ρ ordinal (addr w (t,d)) 7 := by
    change Eval h ρ ordinal ((t*w+d+1 : Nat) : Int) 7
    rw [Int.natCast_add,Int.natCast_one]
    exact .add pos (var_read plan.one) (by
      have : Fits b ((t*w+d+1 : Nat) : Int) := nat_fits (slot.down (by omega))
      simpa only [Int.natCast_add,Int.natCast_one] using this)
  have sub : Eval h ρ (.mul (.reg .scale) (.reg .old)) (-1*i) 3 :=
    .mul (var_read plan.neg) (var_read row) (by simpa [Fits] using row.fit)
  have size : Fits b ((addr w (t,d) : Int)+ -1*i) := by
    have bound := row.small
    change Small b ((addr w (t,d) : Int)+ -1*i).natAbs
    unfold Small addr at *;dsimp only;omega
  have test := Eval.add val sub size
  unfold vector
  split
  · rename_i e
    rw [←e,show (i:Int)+ -1*i=0 by omega] at test
    exact .yes test (var_read plan.one)
  rename_i ne
  exact .no test (by omega) .zero

theorem diagonal_ok (plan : Plan ρ m r w) (blk : atReg ρ .blk t)
    (row : atReg ρ .old i) (ht : t<r) :
    Eval h ρ diagonal (mass w t i w) (4+w*18) := by
  have run (d : Nat) (limit : d≤w) : Iter h ρ .dig .inner accumulate d
      (mass w t i d) (1+d*18) := by
    induction d with
    | zero => exact .start
    | succ d ih =>
      have sd := plan.width.small.down (show d≤w by omega)
      have bound : Fits b (mass w t i d) := sd.down (absMass ..)
      have fit : Fits b (mass w t i d+vector w i (t,d)) := by
        rw [←total]
        exact (plan.width.small.down limit).down (absMass ..)
      have pl : Plan (bind2 ρ .dig .inner d (mass w t i d)) m r w :=
        ⟨saved plan.blocks (by decide) (by decide),saved plan.width (by decide) (by decide),
         saved plan.labels (by decide) (by decide),saved plan.one (by decide) (by decide),
         saved plan.neg (by decide) (by decide),plan.room⟩
      have e := sample_ok (h:=h) pl (saved blk (by decide) (by decide))
        (saved row (by decide) (by decide)) (counter sd (by decide)) ht limit
      rw [total,show 1+d.succ*18=1+d*18+15+3 by omega]
      exact .step (ih (by omega)) sd bound (.add (var_read (accumulator bound)) e fit)
  rw [show 4+w*18=1+(1+w*18)+2 by omega]
  exact .fold (var_read plan.width) (run w (Nat.le_refl _))

theorem digit_ok (plan : Plan ρ m r w) (blk : atReg ρ .blk t)
    (row : atReg ρ .old i) (col : atReg ρ .dig d) (ht : t<r) (hd : d<w) :
    Exec h ρ digit (put h .digit t i d (vector w i (t,d))) 17 :=
  .store (var_read blk) (var_read row) (var_read col) (sample_ok plan blk row col ht hd)

theorem stamp_ok (plan : Plan ρ m r w) (blk : atReg ρ .blk t)
    (row : atReg ρ .old i) (ht : t<r) :
    Exec h ρ stamp (put h .gram t i i (mass w t i w)) (3+(4+w*18)+1) :=
  .store (var_read blk) (var_read row) (var_read row) (diagonal_ok plan blk row ht)

#print axioms diagonal_ok
end WordRAM.Native.Basis
