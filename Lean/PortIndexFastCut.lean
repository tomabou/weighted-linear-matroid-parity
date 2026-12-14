import PortIndexPacket

/-! Relate the actual two range cuts to exactly the predicates of the
weighted fast scan, including strict exclusion of a capped deadline. -/
namespace PortIndexFastCut
open Lean.Grind PortChart ParityCode
open FiveScanIndex (Tree items depth lower upper)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem lower_congr (f : Nat → Nat) (p q : Nat → Bool) (t : Tree Nat Nat)
    (eq : ∀ i∈items t, p i=q i) : lower f p t=lower f q t := by
  induction t with
  | nil => rfl
  | node m l i r il ir =>
    have h := eq i (by simp [items])
    have a := il (fun j m => eq j (by simp [items,m]))
    have b := ir (fun j m => eq j (by simp [items,m]))
    simp only [lower,h,a,b]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem lower_eq (a : FiveScan.Task Nat Nat (Lex P) F) {sender i : Nat}
    (lo : PortIndexThreshold.limit x= -a.g.h sender)
    (key : PortIndexPacket.price x i=a.g.h i) :
    PortIndexLower.Pred x i=FiveScanFast.lower a sender i := by
  change decide (¬ PortIndexPacket.price x i≤PortIndexThreshold.limit x) =
    decide (¬ a.g.h sender+a.g.h i≤0)
  rw [key,lo]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (PortIndexBounds.lowerMeaning (a.g.h sender) (a.g.h i)).symm

theorem cap_eq (a : FiveScan.Task Nat Nat (Lex P) F) {sender i : Nat} {cap : Lex P}
    (direct : Bool) (shown : a.cap=some cap)
    (up : PortIndexBounds.cap x =
      (if direct then cap else ParityPrice.half sc cap)-a.g.h sender)
    (key : PortIndexPacket.price x i=a.g.h i) :
    PortIndexCut.capPred x.value i=FiveScanFast.upper a sender direct i := by
  change decide (¬ PortIndexBounds.cap x≤PortIndexPacket.price x i) = _
  rw [up,key,FiveScanFast.upper,FiveScan.below,shown]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (PortIndexBounds.upperMeaning sc cap (a.g.h sender) (a.g.h i) direct).symm

theorem run {t : Tree Nat Nat} {cutoff k : Nat}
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
          (lower a.g.block (FiveScanFast.lower a sender) t)) (y.index 86) := by
  have lowerPred (i : Nat) (m : i∈items t) :
      PortIndexLower.Pred x i=FiveScanFast.lower a sender i := lower_eq a lo (keys i m)
  have goodSort : (items t).Pairwise
      (fun i j => PortIndexLower.Pred x i=true → PortIndexLower.Pred x j=true) := by
    refine List.Pairwise.imp_of_mem ?_ sorted
    intro i j mi mj step
    rw [lowerPred _ mi,lowerPred _ mj]
    simp only [FiveScanFast.lower,decide_eq_true_eq]
    grind
  obtain ⟨y,space,segments,bound,here,image⟩ :=
    PortIndexCut.run (sc:=sc) (u:=u) en alloc top room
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
  exact ⟨y,space,segments,bound,here,image⟩


theorem upper_all (f : Nat → Nat) (t : Tree Nat Nat) (h : FiveScanIndex.Good f t) :
    upper f (fun _ => true) t=t := by
  induction t with
  | nil => rfl
  | node m l i r il ir =>
    obtain ⟨hl,hr,good⟩ := h
    simp only [upper,ite_true,ir hr]
    have h' := FiveScanIndex.joined f i hl hr
    have marks : (if FiveScanIndex.same (f i) l && FiveScanIndex.same (f i) r then some (f i) else none)=m := by
      by_cases b : FiveScanIndex.same (f i) l && FiveScanIndex.same (f i) r
      · have g' := h'.2.2 (f i)
        change (if FiveScanIndex.same (f i) l && FiveScanIndex.same (f i) r then some (f i) else none) = some (f i) ↔ _ at g'
        simpa only [ite_eq_left b] using ((good (f i)).mpr (g'.mp (by simp [b]))).symm
      · cases q : m with
        | none => simp [b,q]
        | some z =>
          have all := (good z).mp q
          have same := (h'.2.2 z).mpr all
          change (if FiveScanIndex.same (f i) l && FiveScanIndex.same (f i) r then some (f i) else none)=some z at same
          simp [b] at same
    simp only [FiveScanIndex.join,marks]

theorem runNoCap {t : Tree Nat Nat} {cutoff k : Nat}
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
          (lower a.g.block (FiveScanFast.lower a sender) t)) (y.index 86) := by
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
  obtain ⟨y,trace,⟨shift,room,here,model⟩,_,_,_,_,_⟩ :=
    PortIndexLower.run (sc:=sc) (u:=u) en alloc top room
  exact ⟨y,shift,trace,room,here,model⟩

#print axioms runNoCap
#print axioms run
end PortIndexFastCut
