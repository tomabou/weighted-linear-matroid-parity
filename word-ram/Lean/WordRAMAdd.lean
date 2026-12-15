import WordRAMMono
namespace WordRAM
open WordGram

structure Insert {b : Nat} (h : Mem b) (ρ : Env b) (V : Store) (xs : Terms Nat)
    (m r w a u : Nat) (q : Int) : Prop where
  call : Call ρ xs.length r w
  labels : atReg ρ .labels m
  scale : atReg ρ .scale q
  packed : Packed h m a xs
  table : Table h V m r w
  digits : ∀ i d, (V i d).natAbs ≤ u
  div : ∀ d, combination V xs d = q * V m d
  nz : q ≠ 0
  room : Room b xs.length a u w
  digitBound : Small b u
  gramBound : Small b (gramMax w u)
  scaleBound : Fits b (q*q)

variable {b k m r w a u t : Nat} {h h' : Mem b} {ρ : Env b}
  {xs : Terms Nat} {V : Store} {q : Int}

theorem Insert.advance (s : Insert h ρ V xs m r w a u q) (e : Better V w h h') :
    Insert h' ρ V xs m r w a u q :=
  { s with packed := e.pack s.packed, table :=
    e.table s.table s.labels.small s.call.blocks.small s.call.width.small }

theorem Insert.set (s : Insert h ρ V xs m r w a u q) {i : Reg} {k : Nat}
    (ok : i = .blk ∨ i = .dig ∨ i = .old) :
    Insert h (bind ρ i k) V xs m r w a u q :=
  { s with
    call := ⟨one_saved s.call.terms (by grind),one_saved s.call.blocks (by grind),
             one_saved s.call.width (by grind)⟩
    labels := one_saved s.labels (by grind)
    scale := one_saved s.scale (by grind) }

def saveDigit : Cmd := .store .digit (.reg .blk) (.reg .labels) (.reg .dig)
    (.quot digitRow (.reg .scale))

def copyDigits : Cmd := .loop .dig (.reg .width) saveDigit
def digitFee (w k : Nat) := 4+w*(4+(4+k*17+1+1)+3)

theorem save_digits (s : Insert h ρ V xs m r w a u q)
    (blk : atReg ρ .blk t) (ht : t < r) :
    ∃ h', Exec h ρ copyDigits h' (digitFee w xs.length) ∧ Better V w h h' ∧
      ∀ d < w, get h' .digit t m d = V m (t,d) := by
  refine expand (V := V) (w := w) (fee := 4+(4+xs.length*17+1+1)) s.call.width
    (fun d y => get y .digit t m d = V m (t,d)) ?_ ?_
  · intro d ld x y e
    exact e.done .digit _ _ _ blk.small s.labels.small (s.call.width.small.down (Nat.le_of_lt ld))
  intro d ld x e
  have sd := s.call.width.small.down (Nat.le_of_lt ld)
  have hx := s.advance e
  have step := hx.set (i := .dig) (k := d) (by decide)
  have bt := one_saved (k := d) (j := .dig) blk (by decide)
  have dig := one_bound (ρ := ρ) (i := .dig) sd
  have hv : Fits b (V m (t,d)) := s.digitBound.down (s.digits _ _)
  have out := Eval.quot (cell_eval step.call.terms bt dig ht ld step.packed step.table
    step.digits step.room) (var_read step.scale) s.nz (s.div _) hv
  rw [show 4+(4+xs.length*17+1+1)=1+1+1+(4+xs.length*17+1+1)+1 by omega]
  exact ⟨_,.store (var_read bt) (var_read step.labels) (var_read dig) out,
    Better.write (.inl rfl) hv rfl,written blk.small s.labels.small sd hv⟩

def entry : Expr := .quot (gramRow (.reg .old)) (.reg .scale)
def saveOff : Cmd := .both
  (.store .gram (.reg .blk) (.reg .labels) (.reg .old) entry)
  (.store .gram (.reg .blk) (.reg .old) (.reg .labels) entry)
def copyOff : Cmd := .loop .old (.reg .labels) saveOff
def entryFee (k : Nat) := 4+k*17+1+1
def offFee (m k : Nat) :=
  4+m*((1+1+1+entryFee k+1)+(1+1+1+entryFee k+1)+3)

theorem entry_eval {j : Nat} (s : Insert h ρ V xs m r w a u q)
    (blk : atReg ρ .blk t) (ht : t < r) (old : atReg ρ .old j) (hj : j < m) :
    Eval h ρ entry (gram V (cells w t) m j) (entryFee xs.length) := by
  have col := gram_eval (y := .reg .old) (c := 1) (j := j) (G := gram V (cells w t))
    s.call.terms blk s.packed (fun i => gramSmall s.digits w t i j) s.room.gramSum
    (fun l il => s.table.matrix t ht l il j hj)
    (fun _ _ => var_read (saved old (by decide) (by decide)))
  refine .quot col (var_read s.scale) s.nz ?_ (s.gramBound.down (gramSmall s.digits w t _ _))
  unfold gram
  rw [row_dot,show combination V xs = (fun d => q * V m d) from funext s.div,dot_scale]

theorem save_off (s : Insert h ρ V xs m r w a u q)
    (blk : atReg ρ .blk t) (ht : t < r) :
    ∃ h', Exec h ρ copyOff h' (offFee m xs.length) ∧ Better V w h h' ∧
      ∀ j < m, get h' .gram t m j = gram V (cells w t) m j ∧
        get h' .gram t j m = gram V (cells w t) j m := by
  let f := 1+1+1+entryFee xs.length+1
  refine expand (V := V) (w := w) (fee := f+f) s.labels
    (fun j y => get y .gram t m j = gram V (cells w t) m j ∧
      get y .gram t j m = gram V (cells w t) j m) ?_ ?_
  · intro j lt x y e done
    have sj := s.labels.small.down (Nat.le_of_lt lt)
    exact ⟨e.done .gram _ _ _ blk.small s.labels.small sj done.1,
      e.done .gram _ _ _ blk.small sj s.labels.small done.2⟩
  intro j lt x e
  have sj := s.labels.small.down (Nat.le_of_lt lt)
  have step := (s.advance e).set (i := .old) (k := j) (by decide)
  have bt := one_saved (k := j) (j := .old) blk (by decide)
  have old := one_bound (ρ := ρ) (i := .old) sj
  have out := entry_eval step bt ht old lt
  have hv : Fits b (gram V (cells w t) m j) := s.gramBound.down (gramSmall s.digits w t _ _)
  have e1 := Better.write (h := x) (V := V) (w := w) (t := t)
    (i := m) (j := j) (.inr rfl) hv rfl
  have out' := entry_eval (step.advance e1) bt ht old lt
  have comm : gram V (cells w t) m j = gram V (cells w t) j m := dot_comm _ _ _
  have e2 := Better.write (h := put x .gram t m j (gram V (cells w t) m j)) (V := V) (w := w) (t := t)
    (i := j) (j := m) (.inr rfl) hv comm
  refine ⟨_,.both (.store (var_read bt) (var_read step.labels) (var_read old) out)
    (.store (var_read bt) (var_read old) (var_read step.labels) out'), e1.trans e2,
    e2.done .gram t m j blk.small s.labels.small sj
      (written blk.small s.labels.small sj hv),?_⟩
  exact (written blk.small sj s.labels.small hv).trans comm

def saveDiag : Cmd := .store .gram (.reg .blk) (.reg .labels) (.reg .labels)
    (.quot quadratic (.mul (.reg .scale) (.reg .scale)))
def diagFee (k : Nat) := 1+1+1+(quadCost k+(1+1+1)+1)+1

theorem save_diag (s : Insert h ρ V xs m r w a u q)
    (blk : atReg ρ .blk t) (ht : t < r) :
    ∃ h', Exec h ρ saveDiag h' (diagFee xs.length) ∧ Better V w h h' ∧
      get h' .gram t m m = gram V (cells w t) m m := by
  have num := quad_eval s.call.terms blk s.packed (gramSmall s.digits w t)
    s.room.gramSum s.room.quadSum (s.table.matrix t ht)
  have den := Eval.mul (h := h) (var_read s.scale) (var_read s.scale) s.scaleBound
  have hv : Fits b (gram V (cells w t) m m) := s.gramBound.down (gramSmall s.digits w t _ _)
  have eq : (bilinear (gram V (cells w t)) xs xs).1 = q*q*gram V (cells w t) m m := by
    rw [bilinear_dot,show combination V xs = (fun d => q * V m d) from funext s.div,
      dot_scale,dot_comm (V m),dot_scale,← Int.mul_assoc]
    rfl
  have out := Eval.quot num den (fun e => (Int.mul_eq_zero.mp e).elim s.nz s.nz) eq hv
  exact ⟨_,.store (var_read blk) (var_read s.labels) (var_read s.labels) out,
    Better.write (.inr rfl) hv rfl,written blk.small s.labels.small s.labels.small hv⟩

#print axioms save_diag
#print axioms save_off
end WordRAM
