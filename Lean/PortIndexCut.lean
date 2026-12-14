import PortIndexLower
import PortIndexUpperStrict

/-! Physical range clipping: consume the lower bound in value 8–9,
then the saved strict upper bound in 10–11. The output of the first
persistent cut is loaded as the actual input of the second. -/
namespace PortIndexCut
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered Stack)
open FiveScanIndex (Tree depth lower upper)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def changeBound : List Atom :=
  [.mov 91 86,.mov 87 93,.lit 64 1,.lit 65 0,.lit 84 1,.lit 83 0,.lit 86 0,
   .subW (.reg 7) (.reg 7) (.reg 7),.addW (.reg 8) (.reg 10) (.reg 7),
   .addW (.reg 9) (.reg 11) (.reg 7)]
def program : Cmd := PortIndexLower.program ;;ₚ block changeBound ;;ₚ PortIndexUpperStrict.program
def capPred {P : Type} [LE P] [DecidableLE P] (v : Nat → P) (i : Nat) : Bool :=
  decide (¬ (⟨v 10,v 11⟩ : Lex P)≤⟨v i,v (i+1)⟩)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Staged (x y : Ctrl F P) : Prop where
  cursor : y.index 91=x.index 86
  floor : y.index 87=x.index 93
  one : y.index 84=1
  forbid : y.index 64=1
  zero : y.index 65=0
  result : y.index 83=0
  tail : y.index 86=0
  index : ∀ i, i∉[91,87,64,65,84,83,86] → y.index i=x.index i
  main : y.value 8=x.value 10
  aux : y.value 9=x.value 11
  values : ∀ i, i≠7 → i≠8 → i≠9 → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem staged : Staged x (after sc x changeBound) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  all_goals try intro i h
  all_goals try intro a b
  all_goals simp [changeBound,after,act,setI,setV,put,Adr.atReg, *] <;> try grind
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at h
    simp [changeBound,after,act,setI,setV,put,Adr.atReg, *]

theorem preds {v : Nat → P} {a b : Ctrl F P} (s : Staged a b)
    (eq : a.value=v) {i : Nat} (lo : 100≤i) :
    PortIndexUpperStrict.Pred b i=capPred v i := by
  have m := s.values i (by omega) (by omega) (by omega)
  have n := s.values (i+1) (by omega) (by omega) (by omega)
  simp only [PortIndexUpperStrict.Pred,PortIndexUpperStrict.predValues,capPred,
    s.main,s.aux,m,n,eq]

theorem upper_congr (f : Nat → Nat) (p q : Nat → Bool) (t : Tree Nat Nat)
    (eq : ∀ i∈FiveScanIndex.items t, p i=q i) : upper f p t=upper f q t := by
  induction t with
  | nil => rfl
  | node m l i r il ir =>
    have h := eq i (by simp [FiveScanIndex.items])
    have p₁ := il (fun j m => eq j (by simp [FiveScanIndex.items,m]))
    have p₂ := ir (fun j m => eq j (by simp [FiveScanIndex.items,m]))
    simp only [upper,h,p₁,p₂]

theorem run {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat}
    (en : Entered cutoff k f t [] x)
    (allocator : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+8*depth t≤x.index 87)
    (labels : ∀ i ∈ FiveScanIndex.items t, 100≤i) (ok : FiveScanIndex.Good f t)
    (monotone : (FiveScanIndex.items t).Pairwise (fun x₁ y₁ => PortIndexLower.Pred x x₁ = true → PortIndexLower.Pred x y₁ = true)) :
    ∃ y shift, Runs sc u program x y (157*depth t+14) ∧ shift≤8*depth t ∧
      y.index 60=cutoff+shift ∧
      Resident (cutoff+shift) f y.index
        (upper f (capPred x.value) (lower f (PortIndexLower.Pred x) t)) (y.index 86) := by
  obtain ⟨a,lowerDone,space,stack,untouched,price,field,res⟩ :=
    PortIndexLower.run (sc:=sc) (u:=u) en allocator top (by omega)
  obtain ⟨shift,paid,alloc,lowerTree⟩ := space
  let b := after sc a changeBound
  have p : Staged a b := staged
  have keep (i : Nat) (hi : 100≤i) : b.index i=a.index i := p.index i (by simp;omega)
  have uTree : Entered (cutoff+shift) 0 f (lower f (PortIndexLower.Pred x) t) [] b :=
    ⟨by have := en.hi;omega,p.cursor ▸ lowerTree.transport (fun i hi _ => keep i hi),
      .nil (by rw [p.index _ (by decide),stack];omega),
      p.forbid,p.zero,p.one,p.result,p.tail⟩
  have ba : b.index 60=cutoff+shift := (p.index _ (by decide)).trans alloc
  have sp : b.index 93=b.index 87 := (p.index _ (by decide)).trans p.floor.symm
  have facts := FiveScanIndex.low f (PortIndexLower.Pred x) ok monotone
  have cap : cutoff+shift+4*depth (lower f (PortIndexLower.Pred x) t)≤b.index 87 := by
    have dd := facts.2.2
    rw [p.floor,stack];omega
  obtain ⟨y,upperDone,result,_,_,_,_,_⟩ :=
    PortIndexUpperStrict.run (sc:=sc) (u:=u) uTree ba sp cap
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
end PortIndexCut
