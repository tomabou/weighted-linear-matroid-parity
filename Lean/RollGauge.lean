import RollSwap
import RollStride
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The two active stride registers are 8 and 9. Both are computed,
advanced or divided by literal radices using counted loops. The depth
register 10 and zero register 11 control the enclosing traversal. -/
namespace RollGauge
open Lean.Grind RollCode RollSwap ParityMachine

def tick (rev : Bool) (d j : Nat) :=
  if rev then RollStride.mul 12 j d else RollStride.div 12 j d
def change (rev : Bool) (a b : Nat) :=
  tick rev b 8 ;;ₛ tick rev (a*b) 9

def charge (d N : Nat) := N*(d+3)+4
def changeCost (a b N : Nat) := charge b N + charge (a*b) N

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {a b d h N j : Nat} {rev : Bool}

def old (rev : Bool) (d h : Nat) := if rev then d^h else d^(h+1)
def new (rev : Bool) (d h : Nat) := if rev then d^(h+1) else d^h

theorem tick_ok (pd : 0<d) (sj : j<12) (ix : x.ix j=old rev d h) (limit : d^h≤N) :
    ∃ y, Runs (tick rev d j) x y (charge d N) ∧
      RollStride.Update x y 12 j (new rev d h) := by
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right (d+3) limit) 4
  cases rev
  · have e : x.ix j=d*d^h := by rw [ix];exact Nat.pow_succ'
    obtain ⟨y,f,u⟩ := RollStride.quot x sj pd e
    exact ⟨y,f.mono le,u⟩
  · obtain ⟨y,f,v,m,r⟩ := RollStride.grow x sj d
    change x.ix j=d^h at ix
    rw [ix] at f v
    exact ⟨y,f.mono le,v.trans (Nat.pow_succ').symm,m,fun i ni safe => r i ni (by omega)⟩

structure Keep (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  index : ∀ i, i<8 ∨ i=10 ∨ i=11 ∨ 15≤i → y.ix i=x.ix i

omit [Field F] [DecidableEq F] in
theorem preserve {u v : Nat} (r : RollStride.Update x y 12 8 u) (s : RollStride.Update y z 12 9 v) :
    Keep x z ∧ z.ix 8=u ∧ z.ix 9=v := by
  refine ⟨⟨s.mem.trans r.mem,?_⟩,(s.fixed 8 (by decide) (Or.inl (by decide))).trans r.value,s.value⟩
  intro i hi
  exact (s.fixed i (by omega) (by omega)).trans (r.fixed i (by omega) (by omega))

omit [DecidableEq F] in
theorem Keep.vector (f : Keep x y) (s : Vector x N) : Vector y N :=
  ⟨by rw [f.mem];exact s.zero,by rw [f.index 0 (by decide)];exact s.low,
   by rw [f.index 0 (by decide),f.index 1 (by decide)];exact s.dim,
   by rw [f.index 1 (by decide),f.index 2 (by decide)];exact s.space⟩

theorem update (pa : 0<a) (pb : 0<b)
    (p : x.ix 8=old rev b h) (q : x.ix 9=old rev (a*b) h) (limit : (a*b)^h≤N) :
    ∃ y, Runs (change rev a b) x y (changeCost a b N) ∧
      Keep x y ∧ y.ix 8=new rev b h ∧ y.ix 9=new rev (a*b) h := by
  have le := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left b pa) h) limit
  obtain ⟨z,e,r⟩ := tick_ok pb (by decide) p le
  obtain ⟨y,g,s⟩ := tick_ok (Nat.mul_pos pa pb) (by decide)
    ((r.fixed 9 (by decide) (Or.inl (by decide))).trans q) limit
  exact ⟨y,e.seq g,preserve r s⟩

def beginCode (rev : Bool) (a b : Nat) :=
  (if rev then .atom (.set 8 1) ;;ₛ .atom (.set 9 1)
    else RollStride.raise 12 10 8 b ;;ₛ RollStride.raise 12 10 9 (a*b)) ;;ₛ
  .atom (.set 11 0)

def beginCost (a b h : Nat) :=
  ((b+10)*(h+1)*b^h + (a*b+10)*(h+1)*(a*b)^h)+1

theorem begin (rev : Bool) (pa : 0<a) (pb : 0<b) (depth : x.ix 10=h) :
    ∃ y, Runs (beginCode rev a b) x y (beginCost a b h) ∧
      y.mem=x.mem ∧ (∀ i, i<8 ∨ i=10 ∨ 15≤i → y.ix i=x.ix i) ∧
      y.ix 8=b^(if rev then 0 else h) ∧ y.ix 9=(a*b)^(if rev then 0 else h) ∧ y.ix 11=0 := by
  let prep := if rev then .atom (.set 8 1) ;;ₛ .atom (.set 9 1)
    else RollStride.raise 12 10 8 b ;;ₛ RollStride.raise 12 10 9 (a*b)
  have aux : ∃ z, Runs prep x z ((b+10)*(h+1)*b^h + (a*b+10)*(h+1)*(a*b)^h) ∧
      Keep x z ∧ z.ix 8=b^(if rev then 0 else h) ∧ z.ix 9=(a*b)^(if rev then 0 else h) := by
    cases rev
    · obtain ⟨w,e,r⟩ := RollStride.power x (by decide : 10<12) (by decide : 8<12) (by decide) pb
      obtain ⟨z,g,s⟩ := RollStride.power w (by decide : 10<12) (by decide : 9<12) (by decide)
        (Nat.mul_pos pa pb)
      rw [r.fixed 10 (by decide) (Or.inl (by decide)),depth] at g s
      rw [depth] at e r
      exact ⟨z,e.seq g,preserve r s⟩
    · have one (d : Nat) (pd : 0<d) : 1≤(d+10)*(h+1)*d^h :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos pd)
      refine ⟨_,((Runs.atom _ (.set 8 1)).seq (Runs.atom _ (.set 9 1))).mono
        (Nat.add_le_add (one b pb) (one (a*b) (Nat.mul_pos pa pb))),⟨rfl,?_⟩,rfl,rfl⟩
      intro i hi
      simp only [act,setI,put,show i≠8 by omega,show i≠9 by omega,if_false]
  obtain ⟨z,e,k,p,q⟩ := aux
  refine ⟨_,e.seq (Runs.atom _ (.set 11 0)),k.mem,?_,p,q,rfl⟩
  intro i hi
  simp only [act,setI,put,show i≠11 by omega,if_false]
  exact k.index i (by omega)

#print axioms tick_ok
#print axioms update
#print axioms begin
end RollGauge
