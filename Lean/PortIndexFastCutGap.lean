import PortIndexFastCutAll
import PortIndexCutGap

/-! Preserve the untouched interval between the final clone and the stack. -/
namespace PortIndexFastCutAll
open PortIndexFastCut (lower_eq lower_congr cap_eq upper_all)
open Lean.Grind PortChart ParityCode
open FiveScanIndex (Tree items depth lower upper)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem runGap {t : Tree Nat Nat} {cutoff k : Nat}
    (a : FiveScan.Task Nat Nat (Lex P) F) (sender : Nat) (direct : Bool) (cap : Lex P)
    (en : Entered cutoff k a.g.block t [] x)
    (alloc : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+8*depth t≤x.index 87) (shown : a.cap=some cap)
    (lo : PortIndexThreshold.limit x= -a.g.h sender)
    (up : PortIndexBounds.cap x =
      (if direct then cap else ParityPrice.half sc cap)-a.g.h sender)
    (keys : ∀ i∈items t, PortIndexPacket.price x i=a.g.h i)
    (sorted : (items t).Pairwise (fun i j => a.g.h i≤a.g.h j))
    (ok : FiveScanIndex.Good a.g.block t) :
    ∃ y shift, Runs sc u PortIndexCut.program x y (157*depth t+14) ∧ shift≤8*depth t ∧
      y.index 60=cutoff+shift ∧
      Resident (cutoff+shift) a.g.block y.index
        (upper a.g.block (FiveScanFast.upper a sender direct)
          (lower a.g.block (FiveScanFast.lower a sender) t)) (y.index 86) ∧
      PortIndexCutAll.Fixed cutoff (depth t) x y ∧
      (∀ i, cutoff+8*depth t≤i → i<x.index 87 → y.index i=x.index i) := by
  have lowerPred (i : Nat) (m : i∈items t) :
      PortIndexLower.Pred x i=FiveScanFast.lower a sender i := lower_eq a lo (keys i m)
  have goodSort : (items t).Pairwise
      (fun i j => PortIndexLower.Pred x i=true → PortIndexLower.Pred x j=true) := by
    refine List.Pairwise.imp_of_mem ?_ sorted
    intro i j mi mj step
    rw [lowerPred _ mi,lowerPred _ mj]
    simp only [FiveScanFast.lower,decide_eq_true_eq]
    grind
  obtain ⟨y,space,segments,bound,here,image,fr⟩ :=
    PortIndexCutAll.runGap (sc:=sc) (u:=u) en alloc top room
      (fun i m => (PortIndexPacket.stored_extract en.cur m).1) ok goodSort
  have exactLower := lower_congr a.g.block _ _ t lowerPred
  have lowerItems :
      items (lower a.g.block (PortIndexLower.Pred x) t) ⊆ items t := by
    have low := FiveScanIndex.low a.g.block (PortIndexLower.Pred x) ok goodSort
    rw [low.2.1]
    intro i hi;exact (List.mem_filter.mp hi).1
  have exactUpper := PortIndexCut.upper_congr a.g.block (PortIndexCut.capPred x.value)
    (FiveScanFast.upper a sender direct) (lower a.g.block (PortIndexLower.Pred x) t)
    (fun i m => cap_eq a direct shown up (keys i (lowerItems m)))
  rw [exactUpper,exactLower] at image
  exact ⟨y,space,segments,bound,here,image,fr⟩

theorem runNoCapGap {t : Tree Nat Nat} {cutoff k : Nat}
    (a : FiveScan.Task Nat Nat (Lex P) F) (sender : Nat) (direct : Bool)
    (en : Entered cutoff k a.g.block t [] x)
    (alloc : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) (shown : a.cap=none)
    (lo : PortIndexThreshold.limit x= -a.g.h sender)
    (keys : ∀ i∈items t, PortIndexPacket.price x i=a.g.h i)
    (sorted : (items t).Pairwise (fun i j => a.g.h i≤a.g.h j))
    (ok : FiveScanIndex.Good a.g.block t) :
    ∃ y shift, Runs sc u PortIndexLower.program x y (75*depth t+2) ∧ shift≤4*depth t ∧
      y.index 60=cutoff+shift ∧
      Resident (cutoff+shift) a.g.block y.index
        (upper a.g.block (FiveScanFast.upper a sender direct)
          (lower a.g.block (FiveScanFast.lower a sender) t)) (y.index 86) ∧
      PortIndexCutAll.Fixed cutoff (depth t) x y ∧
      (∀ i, cutoff+8*depth t≤i → i<x.index 87 → y.index i=x.index i) := by
  have lowerPred (i : Nat) (m : i∈items t) :
      PortIndexLower.Pred x i=FiveScanFast.lower a sender i := lower_eq a lo (keys i m)
  have goodSort : (items t).Pairwise (fun i j => PortIndexLower.Pred x i=true →
      PortIndexLower.Pred x j=true) := by
    refine List.Pairwise.imp_of_mem ?_ sorted
    intro i j mi mj step
    rw [lowerPred _ mi,lowerPred _ mj]
    simp only [FiveScanFast.lower,decide_eq_true_eq]
    grind
  have eq := lower_congr a.g.block _ _ t lowerPred
  have h := (FiveScanIndex.low a.g.block (PortIndexLower.Pred x) ok goodSort).1
  have cap : FiveScanFast.upper a sender direct = (fun _ => true) := by
    funext i
    simp [FiveScanFast.upper,FiveScan.below,shown]
  rw [cap,←eq,upper_all _ _ h]
  obtain ⟨y,trace,⟨shift,room,here,model⟩,stack,frame,val,field,res,extra⟩ :=
    PortIndexLowerAll.runGap (sc:=sc) (u:=u) en alloc top room
  refine ⟨y,shift,trace,room,here,model,⟨?_,fun i _ _ _=>congrFun val i,field,res,stack⟩,
    fun i lo hi => frame i (by have := en.hi; omega) (by omega)⟩
  intro i cond
  rcases cond with low|⟨hi,small|large⟩
  · exact extra _ (by omega)
  · exact frame _ hi (.inl small)
  · exact extra _ (by omega)

#print axioms runGap
#print axioms runNoCapGap

end PortIndexFastCutAll
