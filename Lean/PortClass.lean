import PortRoster
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The launch and restart classifier reads two integer tapes: role
words (plus=1, idle=2, otherwise 0) and the *persistent* roster.
Chosen endpoints and unchosen endpoints of the same side are equal
for this purpose. It consumes no already sorted list. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

def role (plus : Bool) := if plus then 1 else 2
def lane (row : Bool) := if row then 1 else 2
def side (row : Bool) (s : Slot) := if row then Slot.rows false s else Slot.cols false s
def accept (plus row : Bool) (r : Roster) (g : Nat→Nat) (i : Nat) :=
  decide (g i=role plus) && side row (r i)
def group (M : Nat) (r : Roster) (g : Nat→Nat) (plus row : Bool) :=
  (List.range M).filter (accept plus row r g)

theorem member : i∈group M r g plus row ↔ i<M ∧ g i=role plus ∧ side row (r i)=true := by
  simp [group,accept]

theorem bound (M : Nat) (r : Roster) (g : Nat→Nat) (plus row : Bool) :
    (group M r g plus row).length≤M := by
  unfold group
  have h := List.length_filter_le (accept plus row r g) (List.range M)
  rw [List.length_range] at h
  exact h

theorem succ (i : Nat) (r : Roster) (g : Nat→Nat) (plus row : Bool) :
    group (i+1) r g plus row = group i r g plus row ++
      (if accept plus row r g i then [i] else []) := by
  simp only [group,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]

theorem choose (i : Nat) (r : Roster) (g : Nat→Nat) (plus row : Bool) :
    accept plus row r g i=true ↔
      g i=role plus ∧ ((r i).code=lane row ∨ (r i).code=lane row+2) := by
  cases h : r i <;> cases row <;> simp [accept,h,side,Slot.rows,Slot.cols,Slot.code,lane]

structure Frame (x y : Ctrl F P) (p q : Nat) : Prop where
  keep : ∀ i, i<10 ∨ 21<i → i<p ∨ q≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Frame.join (a : Frame x y p q) (b : Frame y z q k) (l : p≤q) (h : q≤k) :
    Frame x z p k :=
  ⟨fun i e m=>(b.keep i e (by omega)).trans (a.keep i e (by omega)),
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

structure Image (x : Ctrl F P) (M B T : Nat) (r : Roster) (g : Nat→Nat) : Prop where
  width : x.index 35=M
  rolePtr : x.index 36=B
  sidePtr : x.index 37=T
  roles : ∀ i,i<M → x.index (B+i)=g i
  sides : ∀ i,i<M → x.index (T+i)=(r i).code

structure Layout (M B T Q : Nat) : Prop where
  lo : 103≤Q
  roles : 103≤B
  sides : Q+4*M≤T
  apart : B+M≤Q ∨ Q+4*M≤B

structure Start (x : Ctrl F P) (M B T Q : Nat) (r : Roster) (g : Nat→Nat) : Prop
    extends Image x M B T r g where
  layout : Layout M B T Q
  output : x.index 27=Q

structure Out (x : Ctrl F P) (a b : Nat) (L : List Nat) : Prop where
  data : Block x.index (x.index a) L
  stop : x.index b=x.index a+L.length

structure Done (x y : Ctrl F P) (M Q : Nat) (r : Roster) (g : Nat→Nat) : Prop where
  pr : Out y 27 28 (group M r g true true)
  pc : Out y 29 30 (group M r g true false)
  ir : Out y 31 32 (group M r g false true)
  ic : Out y 33 34 (group M r g false false)
  start : y.index 27=Q
  order : y.index 28=y.index 29 ∧ y.index 30=y.index 31 ∧ y.index 32=y.index 33
  bound : y.index 34≤Q+4*M
  keep : ∀ i, i<10 ∨ (21<i ∧ i<28) ∨ 34<i → i<Q ∨ Q+4*M≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

#print axioms choose
#print axioms member
end PortClass
