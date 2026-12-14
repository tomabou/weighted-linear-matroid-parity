import PortIndexBankCarry

/-! One priced real controller iteration of bottom-up shared-index
construction. The two layouts match the end and carry branches of the
verified half-size forest pass. -/
namespace PortIndexBankStep
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree join)
open PortIndexPhysical (Resident)
open PortIndexBankCarry (body copy shrink carry)
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem depleted :
    let y := after sc x shrink
    y.index 82=x.index 82-1 ∧ y.index 83=0 ∧
      (∀ i, i≠82 → i≠83 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i a b
  all_goals simp [shrink,after,act,setI,put, *]

structure Joined (x y : Ctrl F P) (cutoff : Nat) (f : Nat → Nat)
    (l r : Tree Nat Nat) (item : Nat) : Prop where
  root : Resident (cutoff+4) f y.index (join f l item r) cutoff
  slot : y.index (x.index 81)=cutoff
  alloc : y.index 60=cutoff+4
  source : y.index 80=x.index 80+3
  dest : y.index 81=x.index 81+1
  count : y.index 82=x.index 82-1
  trail : y.index 83=0
  zero : y.index 84=0
  base : y.index 96=x.index 96
  nextCount : y.index 99=x.index 99
  frame : ∀ i, 100≤i → (i<cutoff ∨ cutoff+4≤i) → i≠x.index 81 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem joinRunComplete {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outHi : cutoff+4≤x.index 81)
    (alloc : x.index 60=cutoff) (zero : x.index 84=0)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u (PortIndexBankJoin.program ;;ₚ block shrink) x y 50 ∧ Joined x y cutoff f l r item ∧ (∀ i, i<60 → y.index i=x.index i) := by
  obtain ⟨a,p,root,i,o,dst,slot,pr,v,f₁,r₁,hold,stable⟩ := PortIndexBankJoin.runComplete (sc:=sc) (u:=u)
    lo inLo (by omega) outHi alloc il ih tag left label right lt rt
  let y := after sc a shrink
  obtain ⟨count,trail,keep,yv,yf,yr⟩ := depleted (sc:=sc) (x:=a)
  have unchanged (i : Nat) (lo : 100≤i) : y.index i=a.index i := keep i (by omega) (by omega)
  refine ⟨y,p.seq (straight _ _ _ _),⟨root.transport (fun i hi _ => unchanged i hi),
    (unchanged _ (by omega)).trans slot,(keep _ (by decide) (by decide)).trans dst,
    (keep _ (by decide) (by decide)).trans i,(keep _ (by decide) (by decide)).trans o,
    ?_,trail,(keep _ (by decide) (by decide)).trans ((hold _ (by decide)).trans zero),
    (keep _ (by decide) (by decide)).trans (hold _ (by decide)),
    (keep _ (by decide) (by decide)).trans (hold _ (by decide)),
    fun i lo a b => (unchanged _ lo).trans (pr i lo a b),yv.trans v,yf.trans f₁,yr.trans r₁⟩,
    fun i small => (keep i (by omega) (by omega)).trans (stable _ small)⟩
  rw [count,hold _ (by decide)]

theorem lastComplete {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outHi : cutoff+4≤x.index 81)
    (alloc : x.index 60=cutoff) (zero : x.index 84=0) (one : x.index 82=1)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u body x y 51 ∧ Joined x y cutoff f l r item ∧ (∀ i, i<60 → y.index i=x.index i) := by
  obtain ⟨y,p,h,stable⟩ :=
    joinRunComplete (sc:=sc) (u:=u) lo inLo outHi alloc zero il ih tag left label right lt rt
  have test : PortChart.test y (.le 82 84) := by simp [PortChart.test,h.count,h.zero,one]
  exact ⟨y,p.seq (Runs.yes test (Runs.skip sc u y) carry),h,stable⟩

structure Paired (x y : Ctrl F P) (cutoff : Nat) (f : Nat → Nat)
    (l r : Tree Nat Nat) (item : Nat) : Prop where
  root : Resident (cutoff+4) f y.index (join f l item r) cutoff
  slot : y.index (x.index 81)=cutoff
  sep : y.index (x.index 81+1)=x.index (x.index 80+3)
  alloc : y.index 60=cutoff+4
  source : y.index 80=x.index 80+4
  dest : y.index 81=x.index 81+2
  count : y.index 82=x.index 82-2
  trail : y.index 83=1
  zero : y.index 84=0
  base : y.index 96=x.index 96
  nextCount : y.index 99=x.index 99
  frame : ∀ i, 100≤i → (i<cutoff ∨ cutoff+4≤i) →
    i≠x.index 81 → i≠x.index 81+1 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem pairComplete {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outHi : cutoff+4≤x.index 81)
    (alloc : x.index 60=cutoff) (zero : x.index 84=0) (two : 2≤x.index 82)
    (safe : x.index 81≤x.index 80)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u body x y 58 ∧ Paired x y cutoff f l r item ∧ (∀ i, i<60 → y.index i=x.index i) := by
  obtain ⟨a,p,h,stable⟩ :=
    joinRunComplete (sc:=sc) (u:=u) lo inLo outHi alloc zero il ih tag left label right lt rt
  have no : ¬PortChart.test a (.le 82 84) := by rw [PortChart.test,h.count,h.zero];omega
  obtain ⟨y,k,w⟩ := PortIndexBankCarry.carried (sc:=sc) (u:=u) (x:=a)
    (by rw [h.source];omega) (by rw [h.dest];omega)
  have hold (i : Nat) (hi : 100≤i) (sep : i≠x.index 81+1) : y.index i=a.index i := by
    exact w.keep i (by simp;omega) (by rwa [h.dest])
  refine ⟨y,p.seq (Runs.no no k skip),⟨?_,?_,?_,?_,?_,?_,?_,w.trail,?_,?_,?_,?_,
    w.val.trans h.val,w.field.trans h.field,w.res.trans h.res⟩,
    fun i small => (w.keep i (by simp;omega) (by rw [h.dest];omega)).trans (stable _ small)⟩
  · exact h.root.transport (fun i hi lo => hold i hi (by omega))
  · rw [hold _ (by omega) (by omega),h.slot]
  · rw [←h.dest,w.word,h.source,h.frame _ (by omega) (.inr (by omega)) (by omega)]
  · rw [w.keep _ (by decide) (by rw [h.dest];omega),h.alloc]
  · rw [w.i,h.source]
  · rw [w.o,h.dest]
  · rw [w.left,h.count];omega
  · rw [w.keep _ (by decide) (by rw [h.dest];omega),h.zero]
  · rw [w.keep _ (by decide) (by rw [h.dest];omega),h.base]
  · rw [w.keep _ (by decide) (by rw [h.dest];omega),h.nextCount]
  · intro i hi ex n e
    rw [hold i hi e,h.frame i hi ex n]

theorem joinRun {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outHi : cutoff+4≤x.index 81)
    (alloc : x.index 60=cutoff) (zero : x.index 84=0)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u (PortIndexBankJoin.program ;;ₚ block shrink) x y 50 ∧ Joined x y cutoff f l r item := by
  obtain ⟨y,rn,h,_⟩ := joinRunComplete (sc:=sc) (u:=u) lo inLo outHi alloc zero il ih tag left label right lt rt
  exact ⟨y,rn,h⟩

theorem last {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outHi : cutoff+4≤x.index 81)
    (alloc : x.index 60=cutoff) (zero : x.index 84=0) (one : x.index 82=1)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u body x y 51 ∧ Joined x y cutoff f l r item := by
  obtain ⟨y,rn,h,_⟩ := lastComplete (sc:=sc) (u:=u) lo inLo outHi alloc zero one il ih tag left label right lt rt
  exact ⟨y,rn,h⟩

theorem pair {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outHi : cutoff+4≤x.index 81)
    (alloc : x.index 60=cutoff) (zero : x.index 84=0) (two : 2≤x.index 82)
    (safe : x.index 81≤x.index 80)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u body x y 58 ∧ Paired x y cutoff f l r item := by
  obtain ⟨y,rn,h,_⟩ := pairComplete (sc:=sc) (u:=u) lo inLo outHi alloc zero two safe il ih tag left label right lt rt
  exact ⟨y,rn,h⟩

#print axioms pairComplete
#print axioms lastComplete
#print axioms joinRunComplete
#print axioms last
#print axioms pair
end PortIndexBankStep
