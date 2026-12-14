import PortLaneWholeDeadline
import PortLaneOutputRun
import PortLaneScene
import PortLaneScanBill

/-! Scan state whose mathematical index is the unread *stable* stream.
The four bank constructor needs to establish these fields once. The
actual scan body maintains them using the charged cursor/book proof. -/
namespace PortLaneSceneDeadline
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open PortLaneLayout (record)
open PortLaneOrder (ordered)
open PortLaneMatrixFrame (Space)
open PortLaneLiveRows (contents)
open StencilIndexState StencilRankLayout
open TensorBlocks (Table)
open FiveStore (Store)
open ParityPrice (Lex)
open FiveScanIndex (Tree depth extract)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P]

open PortLaneScene
variable {tab : Table} {u : Input F P} {s : Store F} {N w D : Nat}
  {l : HeapLayout d} {origin : Ctrl F P}

variable {sc : Scalars P}

theorem checked (a : Config tab u s N w D l origin) :
    PortLaneOutputRun.Checked (sc:=sc) (u:=u) (State a)
      (fun e => FiveStore.eval s e.2.1 e.2.2) (fun e y => PortLaneWholeOutput.decoded y=e.2 ∧
        PortDeadlineMerge.key y (y.index (y.index 102))=e.1.1 ∧
        128≤y.index 101 ∧ y.index 101=y.index (y.index 102) ∧
        128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3) ∧
        PortScanArena.Protected tab u a.low origin y ∧
        (∀ i,128≤i → i<a.low → y.index i=origin.index i) ∧ y.index 87=a.scratch) tab 102 (budget a) := by
  refine ⟨fun es x state => ⟨state.flag,state.stop⟩,?_,?_⟩
  · intro x state
    obtain ⟨alloc,rows,trees,old,b,h,m,order,_,_,_,_⟩ := state.data
    have halted : x.index l.root=0 := PortLaneBookSelect.exhausted b order
    have root : 100≤x.index 102 := state.root ▸ (by have := a.root; omega)
    obtain ⟨y,e,flag,stop⟩ :=
      PortLaneScanBody.empty (sc:=sc) (u:=u) tab 102 (by decide) root (state.root ▸ halted) state.stop
    exact ⟨y,e.mono (by unfold budget; omega),flag,stop⟩
  · intro e es x state
    obtain ⟨alloc,rows,trees,old,b,h,model,order,allocated,low,birth,capacity,dep⟩ := state.data
    have first : (ordered rows).head?=some e := by rw [order];rfl
    have room (r : Route d) : alloc+4*depth (trees r)≤x.index 87 := by
      have size : 1≤(e::es).length := by simp
      have p := Nat.mul_le_mul_left (4*a.levels) size
      have q := Nat.mul_le_mul_left 4 (dep r)
      rw [state.floor]
      simp only [Nat.mul_one] at p
      omega
    have stack (r : Route d) : x.index 87+2*depth (trees r)≤a.high := by
      rw [state.floor]; have := a.stack; have := dep r; omega
    have send (r : Route d) : 128≤a.send r ∧ x.index (a.send r)=a.forbid r+1 ∧
        x.index (a.send r+1)<N := by
      have p := (state.sender r).1
      obtain ⟨f,g⟩ := state.ptr p
      exact ⟨p.1,f.trans (state.sender r).2,g ▸ p.2.2⟩
    have costKey (r : Route d) (j : Nat) (m : (extract (a.names r) (a.forbid r) (trees r)).1=some j) :
        fee a r j=PortIndexPacket.deadline x (a.send r) j (a.mode r) := by
      have head := (FiveScanIndex.popped (a.names r) (a.forbid r) (b.good r)).2.1
      rw [m] at head
      have mem : j∈FiveScanIndex.remaining (a.names r) (a.forbid r) (trees r) := by
        cases q : FiveScanIndex.remaining (a.names r) (a.forbid r) (trees r) with
        | nil => simp [q] at head
        | cons i ys =>
          have e : j=i := by simpa [q] using head
          simp [e]
      exact (state.weight (model.ids r j (by simp [contents,PortLaneLiveRows.routeList,mem]))).symm
    have fresh (r : Route d) (i : Nat) (il : alloc≤i) (ih : i<alloc+4*depth (trees r)) : a.foot i := by
      have z := room r
      rw [state.floor] at z
      exact a.fresh i (by omega) (by omega)
    have localModel : PortLaneLiveRows.Model old a.names a.forbid trees (PortLaneWholeDeadline.safeId N x) := by
      refine ⟨model.live,?_⟩
      intro r i hi
      have p := model.ids r i hi
      exact ⟨p.1, (state.ptr p).2 ▸ p.2.2⟩
    have edgeRead (r : Route d) (i : Nat) (live : old r=some i) :
        edge a r i=if a.row r then (x.index (a.send r+1),x.index (i+1)) else (x.index (i+1),x.index (a.send r+1)) := by
      have j := model.ids r i (by simp [contents,PortLaneLiveRows.routeList,live])
      have p := (state.ptr j).2
      have q := (state.ptr (state.sender r).1).2
      simp only [edge,p,q]
    obtain ⟨r,k,y,selected,oldHead,edgeEq,trace,value,hit,miss⟩ :=
      PortLaneWholeDeadline.step (sc:=sc) (u:=u) (tab:=tab) b h localModel a.top
        (fun i m => Nat.le_trans (Nat.le_max_left _ _) (a.heap i m)) a.clean (by decide) state.root
        send allocated room state.indexed state.live a.width state.cache a.matrix state.matrixSpace
        a.limit low (fun i m => Nat.le_trans (Nat.le_max_right _ _) (a.heap i m))
        stack costKey fresh state.flag state.stop edgeRead first
    have p := model.ids r k (by simp [contents,PortLaneLiveRows.routeList,oldHead])
    have ⟨_,rEq⟩ := state.ptr p
    have ⟨_,sEq⟩ := state.ptr (state.sender r).1
    have key : y.field 1=FiveStore.eval s e.2.1 e.2.2 := by
      rw [value,edgeEq]
      cases hr : a.row r <;> simp [edge,hr,rEq,sEq]
    have q : StencilRawRead.cost tab w+80*depth (trees r)+28*d+129 ≤ budget a := by
      unfold budget
      have := dep r
      omega
    have reads : (ordered (rows.advance r))=es := by
      obtain ⟨other,found,_,rest,_⟩ := PortLaneTail.leafEntry rows e first
      have eq : other=r := Option.some.inj (found.symm.trans selected)
      rw [eq] at rest
      simpa [order] using rest
    have v : (if a.row r then FiveStore.eval s (x.index (a.send r+1)) (x.index (k+1))
        else FiveStore.eval s (x.index (k+1)) (x.index (a.send r+1)))=FiveStore.eval s e.2.1 e.2.2 :=
      value.symm.trans key
    refine ⟨y,trace.mono q,key,?_,?_⟩
    · intro empty
      obtain ⟨shift,used,exactAlloc,newBook,newHeader,live,mapped,frame,floor,root,flag,stop,loTape⟩ :=
        miss (v.trans empty)
      have too : shift≤4*a.levels := Nat.le_trans used (Nat.mul_le_mul_left _ (dep r))
      have size : alloc+shift+4*a.levels*es.length≤a.scratch := by
        simp only [List.length_cons,Nat.mul_succ] at capacity
        omega
      have bounded q : depth (PortLaneDirectory.replaceAt trees r (extract (a.names r) (a.forbid r) (trees r)).2 q)≤a.levels := by
        by_cases h : q=r
        · subst q
          simpa [PortLaneDirectory.replaceAt] using Nat.le_trans
            (FiveScanIndex.popped (a.names r) (a.forbid r) (b.good r)).2.2.2 (dep r)
        · simpa [PortLaneDirectory.replaceAt,h] using dep q
      refine ⟨⟨alloc+shift,rows.advance r,_,_,newBook,newHeader,model.advance oldHead (b.good r),
        reads,exactAlloc,by omega,by omega,size,bounded⟩,state.spatial.trans frame,
        (fun i lo hi => (loTape i lo hi).trans (state.lowTape i lo hi)),live,mapped,state.sender,
        floor.trans state.floor,root.trans state.root,flag,stop⟩
    · intro no
      obtain ⟨a0,a1,k,root,due,q,rec,le,re,frame,ix,floor⟩ := hit (by rw [v];exact no)
      refine ⟨a0,a1,k,?_,q,?_,le,re,state.spatial.trans frame,?_,floor.trans state.floor⟩
      · rwa [root,state.root]
      · rwa [root,state.root]
      · intro i it il; exact (ix i it il).trans (state.lowTape i it il)


theorem run (a : Config tab u s N w D l origin)
    {es : List (Entry (Lex P) × (Nat×Nat))} {x : Ctrl F P}
    (h : State a es (after sc x PortLaneScanRun.initialise)) :
    ∃ y, Runs sc u (PortLaneScanRun.program tab 102) x y
      ((budget a+2)*PortLaneScanRun.Answer.visits (fun e => FiveStore.eval s e.2.1 e.2.2) es+3) ∧
      y.index 103=(PortLaneScanRun.Answer.find (fun e => FiveStore.eval s e.2.1 e.2.2) es).flag ∧
      (∀ e, PortLaneScanRun.Answer.find (fun e => FiveStore.eval s e.2.1 e.2.2) es=.hit e →
        y.field 1=FiveStore.eval s e.2.1 e.2.2 ∧ PortLaneWholeOutput.decoded y=e.2 ∧
        PortDeadlineMerge.key y (y.index (y.index 102))=e.1.1 ∧
        128≤y.index 101 ∧ y.index 101=y.index (y.index 102) ∧
        128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3) ∧
        PortScanArena.Protected tab u a.low origin y ∧
        (∀ i,128≤i → i<a.low → y.index i=origin.index i) ∧ y.index 87=a.scratch) :=
  PortLaneOutputRun.run (checked (sc:=sc) a) h

#print axioms run
end PortLaneSceneDeadline
