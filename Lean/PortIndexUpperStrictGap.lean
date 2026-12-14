import PortIndexUpperStrictAll

/-! Preserve the untouched interval between the final clone and the stack. -/
namespace PortIndexUpperStrictAll
open PortIndexUpperStrict (step loop move program down model predSame Pred read)
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexPath (Frame Result)
open PortIndexUnwindRight (restoreRight)
open PortIndexLoop (Entered Finished Stack)
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree depth upper)
open ParityPrice (Lex)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

theorem runGap {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat}
    (en : Entered cutoff k f t [] x)
    (allocator : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) :
    ∃ y, Runs sc u program x y (82*depth t+2) ∧
      (∃ shift≤4*depth t, y.index 60=cutoff+shift ∧
        Resident (cutoff+shift) f y.index (upper f (Pred x) t) (y.index 86)) ∧
      y.index 93=x.index 87 ∧
      (∀ i, 100≤i → i<cutoff ∨ cutoff+4*depth t≤i ∧ i<x.index 87 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i<60 ∨ x.index 87+2*depth t≤i → y.index i=x.index i) := by
  let ans := down (Pred x) t []
  obtain ⟨a,p,ar,outside⟩ := walk (sc:=sc) (u:=u) en
  obtain ⟨_,output,v,stack⟩ := model f (Pred x) t []
  have keepLen : ans.stack.length≤depth t := by
    change (down (Pred x) t []).stack.length≤depth t
    simp only [List.length_nil,Nat.zero_add] at stack
    exact Nat.le_trans stack v
  have root : a.index 60=cutoff := ar.alloc.trans allocator
  have base : a.index 87=x.index 87 := ar.floor
  have q : a.index 93=x.index 87+2*ans.stack.length := by
    have := ar.count
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at this
    rw [this,top]
  obtain ⟨y,segment,tail,done,dst,res,frame,v₂,f₂,r₂,low⟩ := PortIndexUnwindRightAll.run (sc:=sc) (u:=u)
    en.hi (by omega : cutoff+4*ans.stack.length≤x.index 87) root base q ar.stack ar.remain
  refine ⟨y,(p.seq segment).mono (by omega),?_,done,?_,
    v₂.trans ar.val,f₂.trans ar.field,r₂.trans ar.res,?_⟩
  · refine ⟨4*ans.stack.length,by omega,dst,?_⟩
    have eq : restoreRight f ans.tail ans.stack=upper f (Pred x) t := by
      simpa [ans,PortIndexUnwindRight.restoreRight] using! output
    rw [←eq]
    exact tail
  · intro i hi lo
    exact (frame i hi (by omega)).trans (ar.frame i hi (by have := en.trail.room;omega))

  · intro i side
    have lo := en.hi
    refine Eq.trans ?_ (outside i (by omega))
    rcases side with left|right
    · exact low i left
    exact frame _ (by omega) (by omega)

#print axioms runGap

end PortIndexUpperStrictAll
