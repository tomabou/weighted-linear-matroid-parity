import PortSignCopy
/-! Negate both halves in place, by two determinant-one quarter turns.
No spare zero value, scratch price or read-only charge word is assumed. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}

def spin : List Atom := [.addW (.ptr 12) (.ptr 12) (.ptr 13),
  .subW (.ptr 13) (.ptr 13) (.ptr 12),.addW (.ptr 12) (.ptr 12) (.ptr 13)]
def moveSign := block spin ;;ₚ block spin
def rotate (w : Lex P) : Lex P := ⟨w.aux,-w.main⟩

structure ValueAt (x y : Ctrl F P) (p : Nat) (w : Lex P) : Prop where
  idx : y.index=x.index
  keep : ∀i,i<p ∨ p+2≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  read : value y p=w

theorem spinRun (sc : Scalars P) (u : Input F P) (a : x.index 12=p) (b : x.index 13=p+1) :
    ∃y,Runs sc u (block spin) x y 3 ∧ ValueAt x y p (rotate (value x p)) := by
  refine ⟨_,straight sc u x spin,rfl,?_,rfl,rfl,?_⟩
  · intro j h
    simp [spin,after,act,setV,put,Adr.atReg,a,b,show j≠p by omega,show j≠p+1 by omega]
  simp [value,rotate,spin,after,act,setV,put,Adr.atReg,a,b]
  grind only

theorem moveSignRun (sc : Scalars P) (u : Input F P)
    (a : x.index 12=p) (b : x.index 13=p+1) :
    ∃y,Runs sc u moveSign x y 6 ∧ ValueAt x y p (-value x p) := by
  obtain ⟨v,r,f⟩ := spinRun sc u a b
  obtain ⟨y,j,g⟩ := spinRun sc u (x:=v) (p:=p) (by rw [f.idx,a]) (by rw [f.idx,b])
  refine ⟨y,r.seq j,g.idx.trans f.idx,fun i h=>(g.keep i h).trans (f.keep i h),
    g.field.trans f.field,g.res.trans f.res,?_⟩
  rw [g.read,f.read]
  rfl

#print axioms spinRun
#print axioms moveSignRun

end PortSignInstall
