import PortClockPayload
import PortLaneWholeOutput

/-! Snapshot the two oriented winner names before scratch is reused.
The selected key, hit flag and matrix value remain untouched. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move)
open PortIndexPacket (price)
open PortLaunch.Records (ptr)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z w : Ctrl F P} {u : Input F P} {sc : Scalars P} {δ : Lex P}
  {B T M p i j k : Nat}
open PortLaneWholeOutput (decoded)
def left : List Atom :=
  [.mov 106 101,.inc 106,.inc 106,.get 106 106,.inc 106,.get 106 106]
def right : List Atom :=
  [.mov 107 101,.inc 107,.inc 107,.inc 107,.get 107 107,.inc 107,.get 107 107]
def flag : List Atom :=
  [.mov 108 101,.inc 108,.inc 108,.inc 108,.inc 108,.inc 108,.get 108 108,.lit 109 2]
def swap : List Atom := [.mov 108 106,.mov 106 107,.mov 107 108]
def pair (x : Ctrl F P) := (x.index 106,x.index 107)
def gather := block left ;;ₚ block right ;;ₚ block flag
def snapshot := gather ;;ₚ fork (.le 109 108) skip (block swap)

structure Stable (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<106 ∨ 109<i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem Stable.refl (x : Ctrl F P) : Stable x x :=
  ⟨fun _ _=>rfl,rfl,rfl,rfl⟩

theorem Stable.set (h : Stable x y) (k : Nat) {i : Nat} (lo : 106≤i) (hi : i≤109) :
    Stable x (setI y i k) :=
  ⟨fun _ o=>(set_ne _ _ (by omega)).trans (h.keep _ o),h.val,h.field,h.res⟩

theorem getLeft (sc : Scalars P) (l : 128≤x.index 101) (a : 128≤x.index (x.index 101+2)) :
    let y := after sc x left
    y.index 106=x.index (x.index (x.index 101+2)+1) ∧ Stable x y := by
  intro y
  constructor
  · have q : x.index 101+2≠106 := by omega
    have p : x.index (x.index 101+2)+1≠106 := by omega
    simp only [y,left,after,act,setI,put,ite_true,ite_eq_right q,ite_eq_right p]
  unfold y left
  simp only [after,act]
  repeat' apply Stable.set (lo:=by decide) (hi:=by decide)
  exact Stable.refl _

theorem getRight (sc : Scalars P) (l : 128≤x.index 101) (a : 128≤x.index (x.index 101+3)) :
    let y := after sc x right
    y.index 107=x.index (x.index (x.index 101+3)+1) ∧ y.index 106=x.index 106 ∧
      ∀ i,i≠107 → y.index i=x.index i := by
  intro y
  refine ⟨?_,rfl,?_⟩
  · have q : x.index 101+3≠107 := by omega
    have p : x.index (x.index 101+3)+1≠107 := by omega
    simp only [y,right,after,act,setI,put,ite_true,ite_eq_right q,ite_eq_right p]
  intro i neq
  simp [y,right,after,act,setI,put,neq]

theorem getFlag (sc : Scalars P) (l : 128≤x.index 101) :
    let y := after sc x flag
    y.index 108=x.index (x.index 101+5) ∧
      ∀ i,i<108 ∨ 109<i → y.index i=x.index i := by
  intro y
  refine ⟨?_,?_⟩
  · have q : x.index 101+5≠108 := by omega
    simp [y,flag,after,act,setI,put,q]
  intro i neq
  simp [y,flag,after,act,setI,put,show i≠109 by omega,show i≠108 by omega]

theorem firstLeft (sc : Scalars P) (u : Input F P)
    (l : 128≤x.index 101) (a : 128≤x.index (x.index 101+2)) :
    ∃ v, Runs sc u (block left) x v 6 ∧
    v.index 106=x.index (x.index (x.index 101+2)+1) ∧ Stable x v :=
  ⟨_, straight sc u x left, getLeft sc l a⟩

theorem firstRight (sc : Scalars P) (u : Input F P)
    (l : 128≤x.index 101) (b : 128≤x.index (x.index 101+3)) :
    ∃ v, Runs sc u (block right) x v 7 ∧
    v.index 107=x.index (x.index (x.index 101+3)+1) ∧ v.index 106=x.index 106 ∧ Stable x v := by
  obtain ⟨a,g,f⟩ := getRight sc l b
  exact ⟨_,straight sc u x right,a,g,fun i j => f i (by omega),rfl,rfl,rfl⟩

theorem firstFlag (sc : Scalars P) (u : Input F P) (l : 128≤x.index 101) :
    ∃ v, Runs sc u (block flag) x v 8 ∧ v.index 108=x.index (x.index 101+5) ∧
      v.index 106=x.index 106 ∧ v.index 107=x.index 107 ∧ v.index 109=2 ∧ Stable x v := by
  obtain ⟨a,g⟩ := getFlag sc l
  exact ⟨_,straight sc u x flag,a,g 106 (by decide),g 107 (by decide),rfl,
    fun i j => g i (by omega),rfl,rfl,rfl⟩

theorem Stable.join (a : Stable x y) (b : Stable y z) : Stable x z :=
  ⟨fun i hi => (b.keep i hi).trans (a.keep i hi), b.val.trans a.val, b.field.trans a.field,b.res.trans a.res⟩

theorem snapshotRun (sc : Scalars P) (u : Input F P)
    (l : 128≤x.index 101) (a : 128≤x.index (x.index 101+2))
    (b : 128≤x.index (x.index 101+3)) :
    ∃ y,Runs sc u snapshot x y 26 ∧ Stable x y ∧ pair y=decoded x := by
  obtain ⟨v,r,first,g⟩ := firstLeft sc u l a
  have v₀ : v.index 101=x.index 101 := g.keep _ (by decide)
  have v₁ : v.index (v.index 101+3)=x.index (x.index 101+3) := by
    rw [v₀];exact g.keep _ (by omega)
  obtain ⟨w,p,second,e,c⟩ := firstRight sc u (x:=v) (by omega) (by omega)
  rw [v₁,g.keep _ (by omega)] at second
  have d := g.join c
  have w₀ : w.index 101=x.index 101 := d.keep _ (by decide)
  have w₁ : w.index (w.index 101+5)=x.index (x.index 101+5) := by
    rw [w₀];exact d.keep _ (by omega)
  obtain ⟨z,q,f,h₀,h₁,mark,fixed⟩ := firstFlag sc u (x:=w) (by omega)
  have walk : Runs sc u gather x z 21 := r.seq (p.seq q)
  have hit := f.trans w₁
  have leftName := h₀.trans (e.trans first)
  have rightName := h₁.trans second
  have safe := d.join fixed
  by_cases on : 2≤x.index (x.index 101+5)
  · refine ⟨z,(walk.seq (Runs.yes (d:=.le 109 108) (by rw [test,mark,hit];exact on)
      (Runs.skip sc u z) (block swap))).mono (by decide),safe,?_⟩
    simp [pair,decoded,on,leftName,rightName]
  refine ⟨_,(walk.seq (Runs.no (d:=.le 109 108) (by rw [test,mark,hit];exact on)
    (straight sc u z swap) skip)).mono (by decide),?_,?_⟩
  · simp only [swap,after,act]
    repeat' apply Stable.set (lo:=by decide) (hi:=by decide)
    exact safe
  change (z.index 107,z.index 106)=_
  simp [decoded,on,leftName,rightName]

#print axioms Stable.refl
#print axioms Stable.set
#print axioms getLeft
#print axioms getRight
#print axioms getFlag
#print axioms firstLeft
#print axioms firstRight
#print axioms firstFlag
#print axioms Stable.join
#print axioms snapshotRun

end PortClockShift
