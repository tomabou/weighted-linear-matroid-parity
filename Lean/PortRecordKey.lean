import PortLaunchRecordABI
import PortDeadlineKey

/-! Physical transfer from an endpoint record p to a distinct heap-sort
record q. The payload is the *endpoint pointer*, not the axis index.
The price zero used by the older key writer is not assumed: each new
destination cell supplies its own zero, so origin and all prior prices
are left intact. -/
namespace PortRecordKey
open Lean.Grind ParityMachine ParityCode PortChart
open PortDeadlineKey (addresses label offsets stamped)

open PortLaunch.Records (Item)

def publish : List Atom := [
  .subW (.ptr 70) (.ptr 70) (.ptr 70),.addW (.ptr 70) (.ptr 73) (.ptr 70),
  .inc 73,.subW (.ptr 79) (.ptr 79) (.ptr 79),.addW (.ptr 79) (.ptr 73) (.ptr 79),.dec 73]
def cmd := block addresses ;;ₚ block label ;;ₚ block publish

variable {F P : Type} {x y z : Ctrl F P} {p q : Nat}

structure Transfer (x y : Ctrl F P) (p q : Nat) : Prop where
  leaf : y.index q=x.index 71
  parent : y.index (q+1)=x.index 72
  payload : y.index (q+2)=p
  price : PortDeadlineMerge.key y q=PortDeadlineMerge.key x p
  indexFrame : ∀ i, i≠q → i≠q+1 → i≠q+2 → i≠79 → i≠80 → y.index i=x.index i
  valFrame : ∀ i, i≠q → i≠q+1 → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem Transfer.item (h : Transfer x y p q) {b i : Nat} {v : ParityPrice.Lex P}
    (low : 100≤p) (lt : p+1<q) (a : Item x p b i v) :
    Item y p b i v ∧ PortDeadlineMerge.key y q = v ∧ y.index (q+2)=p := by
  refine ⟨⟨?_,?_,?_⟩,h.price.trans a.2.2,h.payload⟩
  · exact (h.indexFrame _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans a.1
  · exact (h.indexFrame _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans a.2.1
  rw [h.valFrame _ (by omega) (by omega),h.valFrame _ (by omega) (by omega)]
  exact a.2.2

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

set_option maxHeartbeats 1600000

omit [DecidableEq F] [DecidableLE P] in
theorem published (a : x.index 70=q) (b : x.index 79=q+1) (c : x.index 73=p)
    (lt : p+1<q) :
    let y := after sc x publish
    y.index=x.index ∧ y.value q=x.value p ∧ y.value (q+1)=x.value (p+1) ∧
      (∀ i, i≠q → i≠q+1 → y.value i=x.value i) ∧ y.field=x.field ∧ y.result=x.result := by
  have h : p≠q := by omega
  have h' : p+1≠q := by omega
  have h'' : p+1≠q+1 := by omega
  have ne : q≠q+1 := by omega
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩
  · funext i
    simp [publish,after,act,setI,setV,put,c]
    split <;> grind
  all_goals try intro i pi pj
  all_goals simp [publish,after,act,setI,setV,put,Adr.atReg , *]
  all_goals grind

theorem transfer (leaf : x.index 70=q) (item : x.index 73=p) (lo : 100≤p) (lt : p+1<q) :
    ∃ y, Runs sc u cmd x y 13 ∧ Transfer x y p q := by
  let a := after sc x addresses
  let b := after sc a label
  let z := after sc b publish
  obtain ⟨r,s,prot,v,f,res⟩ := offsets (sc:=sc) (x:=x)
  rw [leaf] at r s
  have aq : a.index 70=q := (prot 70 (by decide) (by decide)).trans leaf
  obtain ⟨l,par,id,guard,vb,fb,rb⟩ := stamped (sc:=sc) aq r s (by omega)
  have all (i : Nat) (low : i<100) : b.index i=a.index i :=
    guard i (by omega) (by omega) (by omega)
  have a73 : a.index 73=p := (prot 73 (by decide) (by decide)).trans item
  obtain ⟨ix,main,aux,keep,fy,ry⟩ :=
    published (sc:=sc) ((all 70 (by decide)).trans aq)
      ((all 79 (by decide)).trans r) ((all 73 (by decide)).trans a73) lt
  refine ⟨z,(straight _ _ _ _).seq ((straight _ _ _ _).seq (straight _ _ _ _)),?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,fy.trans (fb.trans f),ry.trans (rb.trans res)⟩
  · exact (congrFun ix q).trans (l.trans (prot 71 (by decide) (by decide)))
  · exact (congrFun ix _).trans (par.trans (prot 72 (by decide) (by decide)))
  · exact (congrFun ix _).trans (id.trans a73)
  · change ParityPrice.Lex.mk (z.value q) (z.value (q+1))=_
    have eq : z.value q = x.value p := main.trans (congrFun (vb.trans v) p)
    have eq' : z.value (q+1) = x.value (p+1) := aux.trans (congrFun (vb.trans v) (p+1))
    rw [eq,eq']; rfl
  · intro j j0 j1 j2 j79 j80
    exact (congrFun ix j).trans ((guard j j0 j1 j2).trans (prot j j79 j80))
  exact fun j j0 j1 => (keep j j0 j1).trans (congrFun (vb.trans v) j)

#print axioms Transfer.item
#print axioms published
#print axioms transfer

end PortRecordKey
