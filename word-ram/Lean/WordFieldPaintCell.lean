import WordFieldPaintSelect
/-! Single cell transfer. The cursor reads a three-word header and
writes both masks, advancing all three pointers. -/
namespace WordField.Painter
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {i j k n a b : Nat} 

abbrev quiet (i : Nat) := kept i ∧ i≠11 ∧ i≠12 ∧ i≠16 ∧ i≠17 ∧ i≠18

def get := [Atom.get 17 16,.inc 16,.inc 16,.get 18 16,.inc 16]
def send := [Atom.save 11 7,.save 12 8,.inc 11,.inc 12]

def body (m : Mode) := block get ;;ₜ select m ;;ₜ block send

def record (m : Mode) (x : Tape F) (p : Nat) :=
  choose m (x.ix (p+2)) (x.ix p) (x.ix 1) (x.ix 14) (x.ix 15)

structure Changed (x y : Tape F) (p : Pair) : Prop where
  ix : ∀ i,quiet i → i≠x.ix 11 → i≠x.ix 12 → y.ix i=x.ix i
  mem : y.mem=x.mem
  advance : y.ix 16=x.ix 16+3
  left : y.ix 11=x.ix 11+1
  right : y.ix 12=x.ix 12+1
  value : (y.ix (x.ix 11),y.ix (x.ix 12))=p

theorem write (x : Tape F) (low : 30<x.ix 11) (more : x.ix 11<x.ix 12) :
    let y:=after x send
    (∀ i,i≠11 → i≠12 → i≠x.ix 11 → i≠x.ix 12 → y.ix i=x.ix i) ∧
    y.ix 11=x.ix 11+1 ∧ y.ix 12=x.ix 12+1 ∧
    (y.ix (x.ix 11),y.ix (x.ix 12))=data x := by
  have a : (setI x (x.ix 11) (x.ix 7)).ix 12=x.ix 12 := ite_eq_right (by omega)
  have b : (setI x (x.ix 11) (x.ix 7)).ix 8=x.ix 8 := ite_eq_right (by omega)
  let w:=setI (setI x (x.ix 11) (x.ix 7)) (x.ix 12) (x.ix 8)
  have c (i : Nat) (l : i≠x.ix 11) (r : i≠x.ix 12) : w.ix i=x.ix i := by
    simp [w,setI,put,l,r]
  have h : w.ix (x.ix 11)=x.ix 7 := by simp [w,setI,put,show x.ix 11≠x.ix 12 by omega]
  have k : w.ix (x.ix 12)=x.ix 8 := by simp [w,setI,put]
  have e : after x send=after w [.inc 11,.inc 12] := by
    simp only [after,send,act,a,b,w]
  rw [e]
  refine ⟨?_,?_,?_,?_⟩
  · intro i g z l r
    simp [after,act,setI,put,g,z,c i l r]
  · simp [after,act,setI,put,c 11 (by omega) (by omega)]
  · simp [after,act,setI,put,c 12 (by omega) (by omega)]
  simp [after,act,setI,put,h,k,data,show x.ix 11≠11 by omega,show x.ix 11≠12 by omega,
    show x.ix 12≠11 by omega,show x.ix 12≠12 by omega]

theorem one (x : Tape F) (m : Mode) (low : 30<x.ix 11) (more : x.ix 11<x.ix 12)
    (start : 30<x.ix 16) :
    ∃ y, Runs (body m) x y 43 ∧ Changed x y (record m x (x.ix 16)) := by
  let z:=after x get
  have g : Runs (block get) x z 5:=straight _ _
  have fx (i : Nat) (q : quiet i) : z.ix i=x.ix i := by
    obtain ⟨_,_,_,h,l,r⟩:=q;simp [z,get,after,act,setI,put,h,l,r]
  have f₁ : z.ix 17=x.ix (x.ix 16):=rfl
  have f₂ : z.ix 18=x.ix (x.ix 16+2):=by
    simp [z,get,after,act,setI,put,show x.ix 16+2≠17 by omega,show x.ix 16+2≠16 by omega]
  obtain ⟨w,run,f,h⟩:=selected z m
  have a : w.ix 11=x.ix 11 := f.ix 11 (by decide)
  have b : w.ix 12=x.ix 12 := f.ix 12 (by decide)
  have adv : w.ix 16=x.ix 16+3 := f.ix 16 (by decide)
  have out : data w=record m x (x.ix 16) := by
    rw [h,f₁,f₂,fx 1 (by decide),fx 14 (by decide),fx 15 (by decide)]
    rfl
  have e : Runs (block send) w (after w send) 4:=straight _ _
  obtain ⟨far,l,r,p⟩:=write w (by omega) (by omega)
  refine ⟨_,g.seq (run.seq e),?_,?_,?_,by rw [l,a],by rw [r,b],?_⟩
  · rintro i q u v
    exact (far _ q.2.1 q.2.2.1 (by omega) (by omega)).trans ((f.ix _ q.1).trans (fx _ q))
  · exact f.mem
  · exact (far 16 (by decide) (by decide) (by omega) (by omega)).trans adv
  rw [a,b,out] at p;exact p

#print axioms one
end WordField.Painter
