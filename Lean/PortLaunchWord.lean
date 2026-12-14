import PortLaunchEnter
import PortPriceBankUniform

/-! Unary register arithmetic in the free caller window. Unlike the
startup-time arithmetic, index 99 is not available after release:
the cache might own it.  Only register 26 is scratch here. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
open TensorBlocks (Table)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j : Nat}
  {D : Job F P} {t : Table} {p : Cmd}

set_option maxHeartbeats 900000

def advance (d s : Nat) :=
  block [.lit 26 0] ;;ₚ loop (.le s 26) (block [.inc d,.inc 26])

def raised (x : Ctrl F P) (d k : Nat) :=
  setI (setI x d (x.index d+k)) 26 k

theorem advanceRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (ds : i ≠ j) (di : i<26) (dj : j<26) :
    Runs sc u (advance i j) x (raised x i (x.index j)) (4*x.index j+2) := by
  have s : after sc x [.lit 26 0] = raised x i 0 := by
    refine ctrlEq ?_ rfl rfl rfl rfl
    intro k
    simp only [after,act,setI,raised,put,Nat.add_zero]
    split <;> grind
  have p := straight sc u x [.lit 26 0]
  rw [s] at p
  let I (a : Nat) (y : Ctrl F P) := y = raised x i a
  have step (a : Nat) (ha : a<x.index j) (y : Ctrl F P) (h : I a y) :
      ¬ test y (.le j 26) ∧ ∃ z, Runs sc u (block [.inc i,.inc 26]) y z 2 ∧ I (a+1) z := by
    change y = raised x i a at h
    subst y
    refine ⟨?_,_,straight sc u _ [.inc i,.inc 26],?_⟩
    · rw [test,raised,set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
      omega
    · refine ctrlEq ?_ rfl rfl rfl rfl
      intro k
      simp only [after,act,setI,raised,put,ite_eq_right (show i≠26 by omega),ite_eq_right (show 26≠i by omega),ite_true]
      split <;> grind
  have stop (y : Ctrl F P) (h : I (x.index j) y) : test y (.le j 26) := by
    change y = raised x i _ at h
    rw [h,test,raised,set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
    omega
  obtain ⟨z,q,e⟩ := iterate I (show I 0 (raised x i 0) from rfl) step stop
  change z = raised x i _ at e
  rw [e] at q
  exact (p.seq q).mono (by change 1 + (x.index j*(2+2)+1) ≤ _;omega)

structure Still (x y : Ctrl F P) : Prop where
  ix : ∀ k, k < 10 ∨ 27 ≤ k → y.index k = x.index k
  field : y.field = x.field
  value : y.value = x.value
  result : y.result = x.result

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Still.trans (a : Still x y) (b : Still y z) : Still x z :=
  ⟨fun _ h => (b.ix _ h).trans (a.ix _ h),b.field.trans a.field,
    b.value.trans a.value,b.result.trans a.result⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Still.jump (a : Still x y) (q : Nat) : Still x (ParityRectRun.jump y q) :=
  ⟨a.ix,a.field,a.value,a.result⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Still.hold (a : Still x y) : StencilQuiet.Hold (tape x) (tape y) := by
  refine ⟨fun i h => a.ix _ (by unfold StencilQuiet.Fixed at h;omega),?_⟩
  intro i _ _
  exact congrFun a.field i

theorem Still.fresh (a : Still x y) (h : Fresh t D x) : Fresh t D y := by
  have := StencilQuiet.low t
  refine ⟨h.signed.move a.value,a.result.trans h.result,
    a.hold.live h.live,a.hold.indexed h.live h.indexed,?_,?_,?_⟩
  · rw [a.ix _ (by omega),h.ptr]
  · exact (a.ix _ (by omega)).trans h.base
  · intro i hi j hj
    rw [a.field]
    exact h.data i hi j hj

#print axioms advanceRun
#print axioms Still.trans
#print axioms Still.jump
#print axioms Still.hold
#print axioms Still.fresh

end PortLaunch
