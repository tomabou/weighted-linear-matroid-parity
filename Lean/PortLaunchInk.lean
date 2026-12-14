import PortLaunchWindow

/-! Single-cell bitmap writer. Each directional bit is set from the
actual side; unused coordinates have both bits clear. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortPivot
open TensorBlocks (Table)
open ParityPriceDigits (count)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y z : Ctrl F P} {i j r c : Nat}

set_option maxHeartbeats 1600000

def dot (t : Table) (D : Job F P) (x : Ctrl F P) (k : Nat) :=
  (x.index (queueBase t D.u+k) ≠ 0 ↔ k ∈ (phase2 D.u D.d).B) ∧
  (x.index (queueBase t D.u+D.N+k) ≠ 0 ↔ k ∈ (phase2 D.u D.d).N)

structure Ink (t : Table) (D : Job F P) (x : Ctrl F P) (i j : Nat) (y : Ctrl F P) : Prop where
  window : Window (queueBase t D.u) D.N x y
  known : ∀ k, k<i → dot t D y k
  N : y.index 11 = D.N
  m : y.index 12 = D.u.m
  ordinary : y.index 13 = count D.u
  line : y.index 14 = D.d.line
  top : y.index 15 = D.d.top
  mate : y.index 16 = D.d.mate
  row : y.index 18 = queueBase t D.u+i
  col : y.index 19 = queueBase t D.u+D.N+i
  zero : y.index 20 = 0
  one : y.index 21 = 1
  label : y.index 22 = j
  slot : y.index 23 = i

def write (r c : Nat) : List Atom :=
  [.save 18 r,.save 19 c,.inc 18,.inc 19,.inc 23]

def push (y : Ctrl F P) (p q : Nat) (l u : Nat) :=
  setI (setI (setI (setI (setI y p l) q u) 18 (p+1)) 19 (q+1)) 23 (y.index 23 + 1)

omit [DecidableEq F] [DecidableLE P] in
theorem writeExact (sc : Scalars P) (x : Ctrl F P) (r c : Nat)
    (rp : 27 ≤ x.index 18) (cp : 27 ≤ x.index 19) (l : c < 27) :
    after sc x (write r c) = push x (x.index 18) (x.index 19) (x.index r) (x.index c) := by
  simp only [write,after,act,push,setI,put,ite_eq_right (show 18≠x.index 18 by omega),
    ite_eq_right (show 19≠x.index 18 by omega),ite_eq_right (show 18≠x.index 19 by omega),
    ite_eq_right (show 19≠x.index 19 by omega),ite_eq_right (show 23≠x.index 18 by omega),
    ite_eq_right (show 23≠x.index 19 by omega),ite_eq_right (show c≠x.index 18 by omega),
    ite_eq_right (show 23≠18 by decide),ite_eq_right (show 23≠19 by decide),
    ite_eq_right (show 19≠18 by decide)]

theorem Ink.write (a : Ink t D x i j y) (rc : c<27) (small : i<D.N)
    (l : y.index r ≠ 0 ↔ i ∈ (phase2 D.u D.d).B)
    (u : y.index c ≠ 0 ↔ i ∈ (phase2 D.u D.d).N) :
    Ink t D x (i+1) j (after D.sc y (PortLaunch.write r c)) := by
  let p := queueBase t D.u
  have lo : 27 ≤ p := (room t D).2.2
  rw [writeExact _ _ _ _ (by rw [a.row];exact Nat.le_trans lo (Nat.le_add_right ..))
    (by rw [a.col];unfold p at lo;omega) rc,a.row,a.col]
  let z := push y (p+i) (p+D.N+i) (y.index r) (y.index c)
  have eq (k : Nat) (lk : 27 ≤ k) :
      z.index k = if k=p+D.N+i then y.index c else if k=p+i then y.index r else y.index k := by
    simp only [z,push,setI,put,ite_eq_right (show k≠23 by omega),
      ite_eq_right (show k≠19 by omega),ite_eq_right (show k≠18 by omega)]
  have stable (k : Nat) (lk : k<27) (v : k≠18) (w : k≠19) (g : k≠23) :
      z.index k=y.index k := by
    simp only [z,push,setI,put,ite_eq_right g,ite_eq_right w,ite_eq_right v,
      ite_eq_right (show k≠p+i by omega),ite_eq_right (show k≠p+D.N+i by omega)]
  have f (k : Nat) (b : k≤i) :
      z.index (p+k) = (if k=i then y.index r else y.index (p+k)) ∧
      z.index (p+D.N+k) = (if k=i then y.index c else y.index (p+D.N+k)) := by
    rw [eq _ (by omega),eq _ (by omega)]
    split <;> grind
  change Ink t D x (i+1) j z
  refine ⟨?_,?_,(stable 11 (by decide) (by decide) (by decide) (by decide)).trans a.N,
    (stable 12 (by decide) (by decide) (by decide) (by decide)).trans a.m,
    (stable 13 (by decide) (by decide) (by decide) (by decide)).trans a.ordinary,
    (stable 14 (by decide) (by decide) (by decide) (by decide)).trans a.line,
    (stable 15 (by decide) (by decide) (by decide) (by decide)).trans a.top,
    (stable 16 (by decide) (by decide) (by decide) (by decide)).trans a.mate,
    rfl,rfl,(stable 20 (by decide) (by decide) (by decide) (by decide)).trans a.zero,
    (stable 21 (by decide) (by decide) (by decide) (by decide)).trans a.one,
    (stable 22 (by decide) (by decide) (by decide) (by decide)).trans a.label,
    congrArg Nat.succ a.slot⟩
  · have b := a.window
    change Window p D.N x y at b
    unfold z push
    repeat' apply Window.set (ok:=by omega)
    exact b
  intro k m
  obtain ⟨g,h⟩ := f k (by omega)
  unfold dot
  change (z.index (p+k) ≠ 0 ↔ _) ∧ (z.index (p+D.N+k) ≠ 0 ↔ _)
  rw [g,h]
  by_cases q : k=i
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact ⟨l,u⟩
  rw [ite_eq_right q,ite_eq_right q]
  exact a.known _ (by omega)

theorem Ink.reset (a : Ink t D x i j y) (k : Nat) : Ink t D x i k (setI y 22 k) := by
  refine ⟨a.window.set (.inl (by decide)) _,?_,a.N,a.m,a.ordinary,a.line,a.top,a.mate,
    a.row,a.col,a.zero,a.one,rfl,a.slot⟩
  intro i hi
  have q := (room t D).2.2
  rw [dot,set_ne _ _ (by omega),set_ne _ _ (by omega)]
  exact a.known i hi

theorem Ink.inc (a : Ink t D x i j y) : Ink t D x i (j+1) (after D.sc y [.inc 22]) := by
  change Ink _ _ _ _ _ (setI _ _ (y.index 22+1))
  rw [a.label]
  exact a.reset _

#print axioms writeExact
#print axioms Ink.write
#print axioms Ink.reset
#print axioms Ink.inc

end PortLaunch
