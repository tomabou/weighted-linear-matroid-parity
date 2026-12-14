import RollFill
import RollLayer
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The main row loop, usable for a copy-and-pad band and, by setting
the compact width to 0, for a band of completely zero rows. -/
namespace RollBand
open Lean.Grind ParityMachine RollCode RollLoops
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {k n stop : Nat}

def row :=
  ((.atom (.set 5 0) ;;ₛ RollFill.interval true 7) ;;ₛ
    RollFill.interval false 9) ;;ₛ .atom (.inc 4)

def free (j : Nat) := j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 5

structure Rows (x : Tape F) (n : Nat) (y : Tape F) : Prop where
  src : y.ix 0 = x.ix 0+n*x.ix 7
  dest : y.ix 2 = x.ix 2+n*x.ix 9
  count : y.ix 4 = x.ix 4+n
  fixed : ∀ j, free j → y.ix j = x.ix j
  zero : y.mem 0 = 0
  stable : ∀ j, 2≤j → j<x.ix 2 → y.mem j = x.mem j
  data : ∀ i, i<n → ∀ j, j<x.ix 9 → y.mem (x.ix 2+i*x.ix 9+j) =
    if j<x.ix 7 then x.mem (x.ix 0+i*x.ix 7+j) else 0

omit [DecidableEq F] in
theorem empty (zero : x.mem 0 = 0) : Rows x 0 x :=
  ⟨by simp,by simp,rfl,fun _ _ => rfl,zero,fun _ _ _ => rfl,fun _ h => by omega⟩

theorem single (zero : x.mem 0=0) (lo : 2≤x.ix 0) (endPtr : x.ix 0+x.ix 7≤x.ix 2)
    (width : x.ix 7≤x.ix 9) :
    ∃ y, Runs row x y (x.ix 9*7+4) ∧ Rows x 1 y := by
  let w := act x (.set 5 0)
  obtain ⟨z,e,p⟩ := RollFill.fill (x:=w) (n:=x.ix 7) (stop:=7)
    true zero (by change 2≤x.ix 2;omega) (fun _ => ⟨lo,endPtr⟩) (by unfold RollFill.free;omega)
    (by change x.ix 7=0+x.ix 7;omega)
  have dest : z.ix 2=x.ix 2+x.ix 7 := p.dest
  have col : z.ix 5=x.ix 7 := by rw [p.col];change 0+x.ix 7=x.ix 7;omega
  have len : z.ix 9=x.ix 9 := p.fixed 9 (by unfold RollFill.free;omega)
  obtain ⟨u,g,q⟩ := RollFill.fill (x:=z) (n:=x.ix 9-x.ix 7) (stop:=9)
    false p.zero (by omega) (by simp) (by unfold RollFill.free;omega)
    (by rw [col,len];omega)
  refine ⟨_,(((Runs.atom _ _).seq e).seq g |>.seq (Runs.atom _ _)).mono (by omega),
    ?_,?_,?_,?_,q.zero,?_,?_⟩
  · change u.ix 0=x.ix 0+1*x.ix 7
    rw [q.src,p.src,Nat.one_mul];rfl
  · change u.ix 2=x.ix 2+1*x.ix 9
    rw [q.dest,Nat.one_mul];omega
  · change u.ix 4+1=x.ix 4+1
    rw [q.fixed 4 (by unfold RollFill.free;omega),p.fixed 4 (by unfold RollFill.free;omega)]
    rfl
  · intro j hj
    have keep : RollFill.free j := ⟨hj.1,hj.2.1,hj.2.2.2⟩
    simp only [act,setI,put,hj.2.2.1,if_false,q.fixed j keep,p.fixed j keep]
    simp [w,act,setI,put,hj.2.2.2]
  · intro j a b
    exact (q.stable _ a (by omega)).trans (p.stable j a b)
  intro i hi j hj
  have eq : i=0 := by omega
  subst i
  simp only [act,setI,Nat.zero_mul,Nat.add_zero]
  by_cases lt : j<x.ix 7
  · rw [if_pos lt,q.stable _ (by omega) (by omega)]
    exact p.data j lt
  rw [if_neg lt,show x.ix 2+j=z.ix 2+(j-x.ix 7) by omega]
  exact q.data _ (by omega)

omit [DecidableEq F] in
theorem Rows.step {z : Tape F} (p : Rows x k y) (q : Rows y 1 z)
    (lo : 2≤x.ix 0) (bound : x.ix 0+(k+1)*x.ix 7≤x.ix 2) :
    Rows x (k+1) z := by
  have s := p.fixed 7 (by unfold free;omega)
  have d := p.fixed 9 (by unfold free;omega)
  have base := p.dest
  rw [Nat.succ_mul] at bound
  refine ⟨?_,?_,?_,fun j hj => (q.fixed j hj).trans (p.fixed j hj),q.zero,?_,?_⟩
  · rw [q.src,p.src,s,Nat.one_mul,Nat.succ_mul,Nat.add_assoc]
  · rw [q.dest,p.dest,d,Nat.one_mul,Nat.succ_mul,Nat.add_assoc]
  · rw [q.count,p.count,Nat.add_assoc]
  · intro j low hi
    exact (q.stable _ low (by omega)).trans (p.stable _ low hi)
  intro i hi j hj
  by_cases eq : i=k
  · subst i
    have r := q.data 0 (by decide) j (by omega)
    rw [d,s,p.dest,p.src,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero] at r
    rw [r]
    split
    · exact p.stable _ (by omega) (by omega)
    rfl
  have earlier := RollLayer.address (by omega : i<k) hj
  rw [q.stable _ (by omega) (by omega)]
  exact p.data i (by omega) j hj

theorem run (zero : x.mem 0=0) (lo : 2≤x.ix 0) (endPtr : x.ix 0+n*x.ix 7≤x.ix 2)
    (width : x.ix 7≤x.ix 9) (stable : free stop) (dim : x.ix stop=x.ix 4+n) :
    ∃ y, Runs (.loop 4 stop row) x y (n*(x.ix 9*7+6)+1) ∧ Rows x n y := by
  apply iterate (k:=x.ix 9*7+4) (Rows x) (empty zero)
  · intro k lt y p
    have s := p.fixed 7 (by unfold free;omega)
    have d := p.fixed 9 (by unfold free;omega)
    have bound := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (x.ix 7) lt) _) endPtr
    have step : y.ix 0+y.ix 7≤y.ix 2 := by
      rw [p.src,p.dest,s]
      rw [Nat.succ_mul] at bound
      omega
    obtain ⟨z,g,q⟩ := single p.zero (by rw [p.src];omega) step (by omega)
    rw [d] at g
    exact ⟨by rw [p.count,p.fixed _ stable,dim];omega,z,g,p.step q lo bound⟩
  intro y p
  rw [p.count,p.fixed _ stable,dim];exact Nat.le_refl _

#print axioms empty
#print axioms single
#print axioms Rows.step
#print axioms run
end RollBand
