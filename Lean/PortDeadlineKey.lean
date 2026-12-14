import PortDeadlineModel

/-! Resident height records for the physical sorter. The actual weight
register pair is copied before being assigned to the addressed record.
No integer index arithmetic or field probe is used in this record writer. -/
namespace PortDeadlineKey
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def addresses : List Atom := [.mov 79 70,.inc 79,.mov 80 79,.inc 80]
def label : List Atom := [.save 70 71,.save 79 72,.save 80 73]
def paint : List Atom :=
  [.addW (.ptr 70) (.reg 8) (.reg 4),.addW (.ptr 79) (.reg 9) (.reg 4)]
def program : Cmd := block addresses ;;ₚ block label ;;ₚ block paint

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem offsets :
    let a := after sc x addresses
    a.index 79=x.index 70+1 ∧ a.index 80=x.index 70+2 ∧
      (∀ i, i≠79 → i≠80 → a.index i=x.index i) ∧
      a.value=x.value ∧ a.field=x.field ∧ a.result=x.result := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · simp [addresses,after,act,setI,put]
  · simp [addresses,after,act,setI,put] <;> omega
  · intro i u v
    simp [addresses,after,act,setI,put,u,v]

theorem stamped {p : Nat} (q : x.index 70=p) (r : x.index 79=p+1) (s : x.index 80=p+2)
    (lo : 100≤p) :
    let a := after sc x label
    a.index p=x.index 71 ∧ a.index (p+1)=x.index 72 ∧ a.index (p+2)=x.index 73 ∧
    (∀ i, i≠p → i≠p+1 → i≠p+2 → a.index i=x.index i) ∧
    a.value=x.value ∧ a.field=x.field ∧ a.result=x.result := by
  have h (j : Nat) (low : j<100) : j≠p := by omega
  have h' (j : Nat) (low : j<100) : j≠p+1 := by omega
  have h1 : p≠p+1 := by omega
  have h2 : p≠p+2 := by omega
  have h3 : p+1≠p+2 := by omega
  have h4 : p+1≠p := by omega
  have h5 : p+2≠p+1 := by omega
  have h6 : p+2≠p := by omega
  refine ⟨?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i u v w
  all_goals simp [label,after,act,setI,put,q,r,s,
    h 79 (by decide),h 80 (by decide),h 72 (by decide),h 73 (by decide),
    h' 80 (by decide),h' 73 (by decide),h1,h2,h3,h4,h5,h6, *]

theorem painted {p : Nat} (a : x.index 70=p) (b : x.index 79=p+1) (lo : 100≤p)
    (zero : x.value 4=0) :
    let y := after sc x paint
    y.index=x.index ∧ y.value p=x.value 8 ∧ y.value (p+1)=x.value 9 ∧
      (∀ i, i≠p → i≠p+1 → y.value i=x.value i) ∧ y.field=x.field ∧ y.result=x.result := by
  have ne : (4:Nat)≠p := by omega
  have ne' : (9:Nat)≠p := by omega
  have eq : p≠p+1 := by omega
  refine ⟨rfl,?_,?_,?_,rfl,rfl⟩
  all_goals try intro i pi pj
  all_goals simp [paint,after,act,setV,put,Adr.atReg,a,b,zero,ne,ne',eq, *]
  all_goals grind

structure Written (x y : Ctrl F P) (p : Nat) : Prop where
  leaf : y.index p=x.index 71
  parent : y.index (p+1)=x.index 72
  label : y.index (p+2)=x.index 73
  key : PortDeadlineMerge.key y p=⟨x.value 8,x.value 9⟩
  indexFrame : ∀ i, i≠p → i≠p+1 → i≠p+2 → i≠79 → i≠80 → y.index i=x.index i
  valFrame : ∀ i, i≠p → i≠p+1 → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem run (lo : 100≤x.index 70) (zero : x.value 4=0) :
    ∃ y, Runs sc u program x y 9 ∧ Written x y (x.index 70) := by
  let p := x.index 70
  let a := after sc x addresses
  let b := after sc a label
  let y := after sc b paint
  obtain ⟨r,s,prot,v,f,res⟩ := offsets (sc:=sc) (x:=x)
  have aq : a.index 70=p := prot 70 (by decide) (by decide)
  obtain ⟨leaf,par,id,guard,vb,fb,rb⟩ := stamped (sc:=sc) aq r s lo
  have all (i : Nat) (low : i<100) : b.index i=a.index i :=
    guard i (by omega) (by omega) (by omega)
  obtain ⟨i,main,aux,keep,fy,ry⟩ :=
    painted (sc:=sc) ((all 70 (by decide)).trans aq)
      ((all 79 (by decide)).trans r) lo (vb.trans v ▸ zero)
  refine ⟨y,(straight _ _ _ _).seq ((straight _ _ _ _).seq (straight _ _ _ _)),?_⟩
  have idx : y.index=b.index := i
  refine ⟨?_,?_,?_,?_,?_,?_,fy.trans (fb.trans f),ry.trans (rb.trans res)⟩
  · rw [idx,leaf,prot 71 (by decide) (by decide)]
  · rw [idx,par,prot 72 (by decide) (by decide)]
  · rw [idx,id,prot 73 (by decide) (by decide)]
  · change Lex.mk (y.value p) (y.value (p+1))=_
    rw [main,aux,vb,v]
  · intro j j0 j1 j2 j79 j80
    exact (congrFun idx j).trans ((guard j j0 j1 j2).trans (prot j j79 j80))
  · intro j j0 j1
    exact (keep j j0 j1).trans (congrFun (vb.trans v) j)

#print axioms run
end PortDeadlineKey
