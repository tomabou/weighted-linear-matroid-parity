import PortIndexSafeUnwind
import PortIndexExtract

/-! Fully realized persistent cursor pop in the original RAM instruction
set. The theorem relates the real tail and label to FiveScanIndex.extract;
its bound counts the physical descent, continuation writes, and rebuild. -/
namespace PortIndexSafeExtract
open Lean.Grind PortChart ParityCode
open FiveScanIndex (Tree extract depth)
open PortIndexFootprint (Safe)
open PortIndexPath (down restore)
open PortIndexSafeLoop (Entered)
open PortIndexExtract (program)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false


variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem run {t : Tree Nat Nat} {cutoff k : Nat} {blockOf : Nat → Nat}
    (en : Entered foot cutoff k blockOf t [] x)
    (allocator : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87)
    (fresh : ∀ i, cutoff≤i → i<cutoff+4*depth t → foot i) :
    ∃ y, Runs sc u program x y (80*depth t+2) ∧
      y.index 83=(extract blockOf k t).1.getD 0 ∧
      (∃ shift≤4*depth t, y.index 60=cutoff+shift ∧
        Safe foot (cutoff+shift) blockOf y.index (extract blockOf k t).2 (y.index 86)) ∧
      y.index 93=x.index 87 ∧
      (∀ i, 100≤i → i<cutoff → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧ y.index 87=x.index 87 := by
  let ans := down blockOf k t []
  obtain ⟨a,p,ar⟩ := PortIndexSafeLoop.run (sc:=sc) (u:=u) en
  obtain ⟨found,output,v,stack⟩ := PortIndexPath.model blockOf k t []
  have keepLen : ans.stack.length≤depth t := by
    change (down blockOf k t []).stack.length≤depth t
    simp only [List.length_nil,Nat.zero_add] at stack
    exact Nat.le_trans stack v
  have root : a.index 60=cutoff := ar.alloc.trans allocator
  have base : a.index 87=x.index 87 := ar.floor
  have q : a.index 93=x.index 87+2*ans.stack.length := by
    have := ar.count
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at this
    rw [this,top]
  obtain ⟨y,segment,tail,done,dst,res,frame,v₂,f₂,r₂,floorFinal⟩ := PortIndexSafeUnwind.run (sc:=sc) (u:=u)
    en.hi (by omega : cutoff+4*ans.stack.length≤x.index 87) root base q ar.stack ar.remain
    (fun i lo hi => fresh i lo (by omega))
  refine ⟨y,(p.seq segment).mono (by omega),?_,?_,done,?_,
    v₂.trans ar.val,f₂.trans ar.field,r₂.trans ar.res,floorFinal⟩
  · rw [res,ar.result,found]
  · refine ⟨4*ans.stack.length,by omega,dst,?_⟩
    have eq : restore blockOf ans.tail ans.stack=(extract blockOf k t).2 := by
      simpa [ans,PortIndexPath.restore] using output
    rw [←eq]
    exact tail
  · intro i hi lo
    exact (frame i hi (.inl lo)).trans (ar.frame i hi (by have := en.trail.room;omega))

#print axioms run
end PortIndexSafeExtract
