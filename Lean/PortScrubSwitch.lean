import PortScrubPencil
/-! Pop a pending target, read its parent record and operands, then
clear only its outgoing pointer and append one shear instruction. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}

def back : List Atom := [.dec 13,.get 14 13,.get 15 14,.inc 15,.get 19 15,.mov 17 14]
def front : List Atom := [.inc 17,.get 20 17,.inc 17,.get 18 17,.inc 17,.get 21 17]
def render := ((block back ;;ₚ block front) ;;ₚ block [.save 14 11]) ;;ₚ output

structure Access (x y : Ctrl F P) (A : Nat) (e : Cue) : Prop where
  head : y.index 14=A
  top : y.index 13=x.index 13-1
  args : Ink y e
  fixed : ∀ i,i<13 ∨ i=16 ∨ 21<i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Rendered (x y : Ctrl F P) (A : Nat) (e : Cue) : Prop where
  top : y.index 13=x.index 13-1
  cursor : y.index 26=x.index 26+4
  zero : y.index A=0
  line : Line y (x.index 26) e
  same : ∀ i, Outside i→i≠A→i<x.index 26 ∨ x.index 26+4≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem backRun (sc : Scalars P) (u : Input F P)
    (fp : 128≤x.index 13-1) (root : 128≤A)
    (arg : x.index (x.index 13-1)=A) (link : x.index A=B) (high : 128≤B)
    (stem : x.index (B+1)=i) :
    ∃ y, Runs sc u (block back) x y 6 ∧ y.index 14=A ∧ y.index 17=A ∧
      y.index 13=x.index 13-1 ∧ y.index 19=i ∧
      (∀ j,j<13 ∨ j=16 ∨ 21<j→y.index j=x.index j) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let y := after sc x back
  have a : (setI x 13 (x.index 13-1)).index (x.index 13-1)=A :=
    (set_ne _ _ (by omega)).trans arg
  let v := setI (setI x 13 (x.index 13-1)) 14 A
  have b : v.index A=B := by unfold v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),link]
  have eq : y=setI (setI (setI (setI v 15 B) 15 (B+1)) 19 i) 17 A := by
    simp only [y,back,after,act,set_eq,a]
    change setI (setI (setI (setI v 15 (v.index A)) 15 (v.index A+1)) 19
      ((setI (setI v 15 (v.index A)) 15 (v.index A+1)).index (v.index A+1))) 17 A=_
    rw [b,set_ne _ _ (by omega),set_ne _ _ (by omega)]
    unfold v
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),stem]
  refine ⟨y,straight sc u x _,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · rw [eq];rfl
  · rw [eq];rfl
  · rw [eq];rfl
  · rw [eq];rfl
  intro j h
  rw [eq]
  unfold v
  repeat rw [set_ne _ _ (by omega)]

theorem extractRun (sc : Scalars P) (u : Input F P)
    (fp : 128≤x.index 13-1) (root : 128≤A)
    (arg : x.index (x.index 13-1)=A) (link : x.index A=B) (high : 128≤B)
    (stem : x.index (B+1)=e.stem) (target : x.index (A+1)=e.target)
    (gate : x.index (A+2)=e.donor) (flag : x.index (A+3)=tag e) :
    ∃ y,Runs sc u (block back ;;ₚ block front) x y 12 ∧ Access x y A e := by
  obtain ⟨v,r,addr,ptr,top,s,same,field,value,res⟩ := backRun sc u fp root arg link high stem
  have seen (j : Nat) : v.index (A+j)=x.index (A+j) := same _ (by omega)
  have nr (j k : Nat) (l : k<128) : A+j≠k := by omega
  refine ⟨_,r.seq (straight sc u v front),addr,top,⟨?_,s,?_,?_⟩,?_,field,value,res⟩
  · simp [front,after,act,setI,ParityMachine.put,ptr,nr 2 17 (by decide),nr 2 20 (by decide),
      seen]
    exact (seen 2).trans gate
  · simp [front,after,act,setI,ParityMachine.put,ptr,nr 1 17 (by decide),seen,target]
  · simp [front,after,act,setI,ParityMachine.put,ptr,nr 3 17 (by decide),nr 3 20 (by decide),
      nr 3 18 (by decide),seen]
    exact (seen 3).trans flag
  intro j m
  simp only [front,after,act]
  repeat rw [set_ne _ _ (by omega)]
  exact same j m

theorem renderRun (sc : Scalars P) (u : Input F P)
    (fp : 128≤x.index 13-1) (root : 128≤A) (room : A<x.index 26)
    (arg : x.index (x.index 13-1)=A) (link : x.index A=B) (high : 128≤B)
    (stem : x.index (B+1)=e.stem) (target : x.index (A+1)=e.target)
    (gate : x.index (A+2)=e.donor) (flag : x.index (A+3)=tag e)
    (zero : x.index 11=0) :
    ∃ y,Runs sc u render x y 21 ∧ Rendered x y A e := by
  obtain ⟨v,r,h⟩ := extractRun sc u fp root arg link high stem target gate flag
  let w := setI v A 0
  have clear : Runs sc u (block [.save 14 11]) v w 1 := by
    have p := straight sc u v [.save 14 11]
    rw [after,act,h.head,h.fixed _ (by decide),zero] at p
    exact p
  have f (j : Nat) (l : j≠A) : w.index j=v.index j := set_ne _ _ l
  have ready : Ink w e :=
    ⟨(f _ (by omega)).trans h.args.donor,(f _ (by omega)).trans h.args.stem,
      (f _ (by omega)).trans h.args.target,(f _ (by omega)).trans h.args.tag⟩
  have atEnd := (f 26 (by omega)).trans (h.fixed _ (by decide))
  obtain ⟨y,q,g⟩ := outputRun sc u ready (by omega)
  refine ⟨y,(r.seq clear).seq q,?_,by rw [g.inc,atEnd],?_,by rw [←atEnd];exact g.ready,?_,
    g.field.trans h.field,g.val.trans h.val,g.res.trans h.res⟩
  · rw [g.same _ (by decide) (by omega),f _ (by omega),h.top]
  · rw [g.same _ (by omega) (by omega)];exact set_eq _ _ _
  intro i out ne away
  unfold Outside at out
  rw [g.same _ (by omega) (by omega),f _ ne,h.fixed _ (by omega)]

#print axioms backRun
#print axioms extractRun
#print axioms renderRun

end PortScrub
