import PortRecordReload
import PortClass

/-! Allocate the role and extraction arrays entirely by unary machine
increments. The controller sees no machine primitive for division by
16, nor a supplied total of real endpoint names. -/
namespace PortRecordStart
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortChart.Replay (many manyRun)
open TensorBlocks (Table)
set_option maxHeartbeats 600000

variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {i n a b : Nat} {t : Table}

def takeOff : List Atom :=
  [.mov 27 10,.lit 35 0,.mov 36 10,.mov 37 12,.lit 13 0]
def stride := many 13 16 ;;ₚ many 27 2 ;;ₚ many 36 6 ;;ₚ block [.inc 35]
def quota := block takeOff ;;ₚ loop (.le 1 13) stride
def gather (t : Table) := PortRoster.prep t ;;ₚ quota

structure Thin (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<10 ∨ (21<i ∧ i<27) ∨ 37<i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Stage (x y : Ctrl F P) (i : Nat) : Prop extends Thin x y where
  moved : y.index 13=16*i
  out : y.index 27=x.index 10+2*i
  size : y.index 35=i
  dest : y.index 36=x.index 10+6*i
  base : y.index 37=x.index 12

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

omit [DecidableEq F] [DecidableLE P] in
theorem first (sc : Scalars P) (x : Ctrl F P) : Stage x (after sc x takeOff) 0 := by
  refine ⟨⟨?_,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro i m
  simp [after,takeOff,act,setI,put,show i≠27 by omega,show i≠35 by omega,
    show i≠36 by omega,show i≠37 by omega,show i≠13 by omega]

theorem strideRun (sc : Scalars P) (u : Input F P) (h : Stage x y i) :
    ∃ z, Runs sc u stride y z 25 ∧ Stage x z (i+1) := by
  let y₁ := setI y 13 (y.index 13+16)
  let y₂ := setI y₁ 27 (y₁.index 27+2)
  let y₃ := setI y₂ 36 (y₂.index 36+6)
  let w := setI y₃ 35 (y₃.index 35+1)
  refine ⟨w,(manyRun sc u y 13 16).seq ((manyRun sc u y₁ 27 2).seq
    ((manyRun sc u y₂ 36 6).seq (straight sc u y₃ [.inc 35]))),
    ⟨?_,h.field,h.val,h.res⟩,?_,?_,?_,?_,h.base⟩
  · intro j m
    unfold w y₃ y₂ y₁
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),h.keep _ m]
  · change y.index 13+16=_
    rw [h.moved,Nat.mul_succ]
  · change y.index 27+2=_
    rw [h.out,Nat.mul_succ,Nat.add_assoc]
  · exact congrArg Nat.succ h.size
  change y.index 36+6=_
  rw [h.dest,Nat.mul_succ,Nat.add_assoc]

theorem quotaRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=64*n) :
    ∃ y, Runs sc u quota x y (108*n+6) ∧ Stage x y (4*n) := by
  obtain ⟨y,e,f⟩ := iterate (sc:=sc) (u:=u) (n:=4*n) (d:=.le 1 13) (body:=stride)
    (k:=25) (fun i y=>Stage x y i) (first sc x)
    (fun i lt _ h => ⟨by rw [test,h.keep 1 (by decide),h.moved,dim];omega,
      strideRun sc u h⟩)
    (fun _ h => by rw [test,h.keep 1 (by decide),h.moved,dim];omega)
  exact ⟨y,((straight sc u x takeOff).seq e).mono (by change 5+_≤_;omega),f⟩

def output (t : Table) (u : Input F P) := queueBase t u+8*u.n
def roles (t : Table) (u : Input F P) := queueBase t u+24*u.n

structure Quota (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop
    extends Thin x y where
  out : y.index 27=output t u
  size : y.index 35=4*u.n
  dest : y.index 36=roles t u
  side : y.index 37=extent t u

theorem gatherRun (sc : Scalars P) (h : PortRoster.Layout t u x)
    (dim : x.index 1=64*u.n) :
    ∃ y, Runs sc u (gather t) x y (2988*u.n+31) ∧ Quota t u x y := by
  obtain ⟨w,r,a,k⟩ := PortRoster.prepRun sc h
  obtain ⟨y,s,b⟩ := quotaRun sc u ((a.same 1 (by decide)).trans dim)
  refine ⟨y,(r.seq s).mono (by omega),⟨fun i hi => (b.keep i hi).trans (a.same i (by omega)),
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩,?_,b.size,?_,?_⟩
  · rw [b.out,k.left];unfold output;omega
  · rw [b.dest,k.left];unfold roles;omega
  rw [b.base,k.memory,Nat.add_zero]

#print axioms first
#print axioms strideRun
#print axioms quotaRun
#print axioms gatherRun

end PortRecordStart
