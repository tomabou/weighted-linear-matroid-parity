import PortIndexSafeLower
import PortIndexSafeUpperStrict
import PortIndexCut

namespace PortIndexSafeCut
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)
open FiveScanIndex (Tree depth lower upper)
open PortIndexSafeLoop (Entered)
open PortIndexFootprint (Safe)
open PortIndexCut (program changeBound Staged staged capPred upper_congr preds)
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem run {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat}
    (en : Entered foot cutoff k f t [] x)
    (allocator : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+8*depth t≤x.index 87)
    (fresh : ∀ i, cutoff≤i → i<cutoff+8*depth t → foot i)
    (labels : ∀ i ∈ FiveScanIndex.items t, 100≤i) (ok : FiveScanIndex.Good f t)
    (monotone : (FiveScanIndex.items t).Pairwise (fun x₁ y₁ => PortIndexLower.Pred x x₁ = true → PortIndexLower.Pred x y₁ = true)) :
    ∃ y shift, Runs sc u program x y (157*depth t+14) ∧ shift≤8*depth t ∧
      y.index 60=cutoff+shift ∧
      Safe foot (cutoff+shift) f y.index
        (upper f (capPred x.value) (lower f (PortIndexLower.Pred x) t)) (y.index 86) := by
  obtain ⟨a,lowerDone,space,stack,untouched,price,field,res,_⟩ :=
    PortIndexSafeLower.run (sc:=sc) (u:=u) en allocator top (by omega)
      (fun i hi hl => fresh i hi (by omega))
  obtain ⟨shift,paid,alloc,lowerTree⟩ := space
  let b := after sc a changeBound
  have p : Staged a b := staged
  have keep (i : Nat) (hi : 100≤i) : b.index i=a.index i := p.index i (by simp;omega)
  have uTree : Entered foot (cutoff+shift) 0 f (lower f (PortIndexLower.Pred x) t) [] b :=
    ⟨by have := en.hi;omega,p.cursor ▸ lowerTree.same (fun i hi _ => keep i hi),
      .nil (by rw [p.index _ (by decide),stack];omega),
      p.forbid,p.zero,p.one,p.result,p.tail⟩
  have ba : b.index 60=cutoff+shift := (p.index _ (by decide)).trans alloc
  have sp : b.index 93=b.index 87 := (p.index _ (by decide)).trans p.floor.symm
  have facts := FiveScanIndex.low f (PortIndexLower.Pred x) ok monotone
  have cap : cutoff+shift+4*depth (lower f (PortIndexLower.Pred x) t)≤b.index 87 := by
    have dd := facts.2.2
    rw [p.floor,stack];omega
  obtain ⟨y,upperDone,result,_,_,_,_,_,_⟩ :=
    PortIndexSafeUpperStrict.run (sc:=sc) (u:=u) uTree ba sp cap
      (fun i lo hi => by have := facts.2.2; exact fresh i (by omega) (by omega))
  obtain ⟨extra,limit,heap,found⟩ := result
  refine ⟨y,shift+extra,((lowerDone.seq ((straight sc u a changeBound).seq upperDone))).mono ?_,
    ?_,?_,?_⟩
  · have dd := facts.2.2
    simp [changeBound]
    omega
  · have dd := facts.2.2;omega
  · rw [heap,Nat.add_assoc]
  · have same : upper f (PortIndexUpperStrict.Pred b) (lower f (PortIndexLower.Pred x) t) =
        upper f (capPred x.value) (lower f (PortIndexLower.Pred x) t) := by
      apply upper_congr
      intro i hi
      apply preds p price
      apply labels
      rw [facts.2.1] at hi
      exact (List.mem_filter.mp hi).1
    rw [same,Nat.add_assoc] at found
    exact found

#print axioms run
end PortIndexSafeCut
