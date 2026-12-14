import PortLaneWholeDeadline
import PortLaneBookDeadlineGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortLaneWholeDeadline
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open PortLaneOrder (ordered)
open PortLaneMatrixFrame (Space)
open StencilIndexState StencilRankLayout
open TensorBlocks (Table)
open FiveStore (Store)
open ParityPrice (Lex)
open FiveScanIndex (Tree depth extract)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
  {N w D low high : Nat} {tab : Table} {store : Store F}

open PortLaneWholeOutput (decoded)

theorem stepGap {l : HeapLayout d} {base alloc border stop root : Nat}
    {rows : Lanes (Lex P) (Nat×Nat) d} {trees : Route d → Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {oldHead : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → Nat×Nat} {foot : Nat → Prop}
    {send : Route d → Nat} {mode row : Route d → Bool} {js : Route d → List Job}
    (b : PortLaneBook.Book l base alloc rows trees names forbid oldHead fee edge foot x)
    (h : PortLaneHeaders.Headers l base border stop alloc send mode row oldHead js x)
    (ids : PortLaneLiveRows.Model oldHead names forbid trees (safeId N x))
    (tall : 128≤border) (heapHigh : ∀ i∈l.cells, 128≤i) (safe : ∀ i, foot i → 128≤i)
    (rootHi : 100≤root) (rootWord : x.index root=l.root)
    (sent : ∀ r, 128≤send r ∧ x.index (send r)=forbid r+1 ∧ x.index (send r+1)<N)
    (allocTrue : x.index 60=alloc) (room : ∀ r, alloc+4*depth (trees r)≤x.index 87)
    (idx : Indexed tab N w D (PortLaneRAMRead.tape x)) (live : Live tab store N w (PortLaneRAMRead.tape x))
    (wide : 128≤StencilPort.header tab) (cache : 128≤x.index (StencilPort.header tab+6))
    (matrixRoom : N≤64*w*w) (space : Space tab N w D low high (PortLaneRAMRead.tape x))
    (endArena : high≤PortScanArena.limit u.n low) (lowStart : low≤alloc)
    (heapLower : ∀ i∈l.cells, low≤i) (stackRoom : ∀ r, x.index 87+2*depth (trees r)≤high)
    (feeExact : ∀ r j, (extract (names r) (forbid r) (trees r)).1=some j →
      fee r j=PortIndexPacket.deadline x (send r) j (mode r))
    (clone : ∀ r i, alloc≤i → i<alloc+4*depth (trees r) → foot i)
    (flagStart : x.index 103=0) (stopFlag : x.index 104=1)
    (edgeRead : ∀ r i, oldHead r=some i → edge r i=if row r then (x.index (send r+1),x.index (i+1))
      else (x.index (i+1),x.index (send r+1)))
    {e : Entry (Lex P) × (Nat×Nat)} (first : (ordered rows).head?=some e) :
    ∃ r k y, PortLaneTail.select rows=some r ∧ oldHead r=some k ∧ e.2=edge r k ∧
      let v := if row r then FiveStore.eval store (x.index (send r+1)) (x.index (k+1))
               else FiveStore.eval store (x.index (k+1)) (x.index (send r+1))
      Runs sc u (PortLaneScanRun.body tab root) x y (StencilRawRead.cost tab w+80*depth (trees r)+28*d+129) ∧
      y.field 1=v ∧
      (v≠0 → y.index 103=2 ∧ y.index 104=1 ∧ decoded y=e.2 ∧
        y.index 102=x.index 102 ∧ PortDeadlineMerge.key y (y.index l.root)=e.1.1 ∧
        128≤y.index 101 ∧ y.index 101=y.index l.root ∧
        128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3) ∧
        PortScanArena.Protected tab u low x y ∧
        (∀ i,128≤i → i<low → y.index i=x.index i) ∧ y.index 87=x.index 87 ∧ PortWorld.Interior (alloc+4*depth (trees r)) x y) ∧
      (v=0 → ∃ shift≤4*depth (trees r), y.index 60=alloc+shift ∧
        PortLaneBook.Book l base (alloc+shift) (rows.advance r)
          (PortLaneDirectory.replaceAt trees r (extract (names r) (forbid r) (trees r)).2) names forbid
          (fun j => if j=r then (extract (names r) (forbid r) (trees r)).1 else oldHead j) fee edge foot y ∧
        PortLaneHeaders.Headers l base border stop (alloc+shift) send mode row
          (fun j => if j=r then (extract (names r) (forbid r) (trees r)).1 else oldHead j) js y ∧
        Live tab store N w (PortLaneRAMRead.tape y) ∧ Indexed tab N w D (PortLaneRAMRead.tape y) ∧
        PortScanArena.Protected tab u low x y ∧ y.index 87=x.index 87 ∧ y.index 102=x.index 102 ∧
        y.index 103=0 ∧ y.index 104=1 ∧ (∀ i, 128≤i → i<low → y.index i=x.index i) ∧
        PortWorld.Interior (alloc+4*depth (trees r)) x y) := by
  obtain ⟨r,z,selected,_,picked,trace,book,headers,ready,zLive,zIndex,zRoot,zLane,keep,weights,rawField,result,
      zero,floor,rootKeep,flagA,stopA⟩ :=
    PortLanePick.pick (sc:=sc) (u:=u) b h tall heapHigh safe rootHi rootWord
      (fun q => ⟨(sent q).1,(sent q).2.1⟩) allocTrue room idx live wide cache first
  obtain ⟨i,old,view,inside⟩ := PortLaneHot.headOf b ids r (e.1.1,e.2) picked
  have score : e.2=edge r i := congrArg Prod.snd view
  obtain ⟨rr,ss,tt⟩ := PortLaneHot.rawAt headers zRoot old
  have aL : PortLaneRawContact.llabel z=z.index (send r+1) := by simp [PortLaneRawContact.llabel,ss]
  have aR : PortLaneRawContact.rlabel z=z.index (i+1) := by simp [PortLaneRawContact.rlabel,rr]
  have lkeep := keep (send r+1) (.inr (by have := (sent r).1;omega))
  have rkeep := keep (i+1) (.inr (by have := inside.1;omega))
  have bound := h.endLo r
  have baseLarge := (PortLaneLayout.interval base r).1
  have recordHi : 128≤record base r := by have := h.borderLo;have := h.arena;omega
  have limit : 104<alloc := by omega
  have su : z.index 100=send r := ready.source.trans (by rw [zLane];exact headers.source r)
  have zSpace : Space tab N w D low high (PortLaneRAMRead.tape z) := by
    have e₀ := keep (StencilPort.header tab+1) (.inr (by omega))
    have e₄ := keep (StencilPort.header tab+4) (.inr (by omega))
    have e₅ := keep (StencilPort.header tab+5) (.inr (by omega))
    have e₆ := keep (StencilPort.header tab+6) (.inr (by omega))
    have e₃ := keep 3 (.inl (by decide))
    exact ⟨space.headerHi,space.labelEnd,by simpa only [PortLaneRAMRead.tape,e₄] using! space.ownersLeft,
      by simpa only [PortLaneRAMRead.tape,e₅] using! space.ownersRight,space.dirStart,space.dirEnd,space.scratch,
      by simpa only [PortLaneRAMRead.tape,e₀] using! space.base,
      by simpa only [PortLaneRAMRead.tape,e₃] using! space.vertical,
      by simpa only [PortLaneRAMRead.tape,e₆] using! space.cache⟩
  have before : PortScanArena.Protected tab u low x z := by
    have mems : z.field=x.field := rawField
    exact ⟨fun i b _ _ => keep i (by omega),fun i _ => congrFun mems i,fun i _ _ => congrFun weights i,result⟩
  obtain ⟨y,call,seen,yLive,yIndex,protect,r0,f0,s0,stableFloor,mid,lowFrame,highFrame,advance⟩ :=
    PortLaneBookDeadline.missGap (sc:=sc) (u:=u) book headers ready zIndex zLive wide
      (by rw [keep _ (.inr (by omega))];omega) matrixRoom zSpace endArena lowStart heapLower
      (by rw [floor];exact stackRoom r) (zLane.trans zRoot.symm) (by rw [zRoot];omega)
      (by rw [ss];have := (sent r).1;omega) (by rw [rr];have := inside.1;omega)
      (by rw [aL,lkeep];exact (sent r).2.2) (by rw [aR,rkeep];exact inside.2)
      (fun j one => by simpa [PortIndexPacket.deadline,PortIndexPacket.price,weights,su] using! feeExact r j one)
      ⟨i,old⟩ (fun i h => by have := safe i h; omega) limit (fun i ih => by have := heapHigh i ih;omega) (by rw [zLane];omega) (clone r)
  let value := if row r then FiveStore.eval store (x.index (send r+1)) (x.index (i+1))
               else FiveStore.eval store (x.index (i+1)) (x.index (send r+1))
  have raw : y.field 1=value := by simpa only [aL,aR,lkeep,rkeep,value] using! seen
  have hold : PortWorld.Interior (alloc+4*depth (trees r)) x y := by
    intro j lo hi
    have := h.endLo r
    obtain ⟨l,w⟩ := mid j lo (by rw [floor];exact hi)
    exact ⟨l.trans (keep j (.inr (by omega))),w.trans (congrFun weights j)⟩
  let Accept := fun t : Ctrl F P => ∃ shift≤4*depth (trees r), t.index 60=alloc+shift ∧
        PortLaneBook.Book l base (alloc+shift) (rows.advance r)
          (PortLaneDirectory.replaceAt trees r (extract (names r) (forbid r) (trees r)).2) names forbid
          (fun j => if j=r then (extract (names r) (forbid r) (trees r)).1 else oldHead j) fee edge foot t ∧
        PortLaneHeaders.Headers l base border stop (alloc+shift) send mode row
          (fun j => if j=r then (extract (names r) (forbid r) (trees r)).1 else oldHead j) js t ∧
        Live tab store N w (PortLaneRAMRead.tape t) ∧ Indexed tab N w D (PortLaneRAMRead.tape t) ∧
        PortScanArena.Protected tab u low x t ∧ t.index 87=x.index 87 ∧ t.index 102=x.index 102 ∧
        t.index 103=0 ∧ t.index 104=1 ∧ (∀ i, 128≤i → i<low → t.index i=x.index i) ∧
        PortWorld.Interior (alloc+4*depth (trees r)) x t
  have stay : value=0 → Accept y := by
    intro gone
    have same : (if row r then FiveStore.eval store (PortLaneRawContact.llabel z) (PortLaneRawContact.rlabel z)
      else FiveStore.eval store (PortLaneRawContact.rlabel z) (PortLaneRawContact.llabel z))=0 := by
      simpa only [aL,aR,lkeep,rkeep,value] using! gone
    obtain ⟨d,small,used,b,h⟩ := advance same
    exact ⟨d,small,used,b,h,yLive,yIndex,before.trans protect,stableFloor.trans floor,
      r0.trans rootKeep,f0.trans flagA |>.trans flagStart,s0.trans stopA |>.trans stopFlag,
      (fun i lo hi => (lowFrame i lo hi).trans (keep i (.inr lo))),hold⟩
  obtain ⟨final,exec,ret,drop,exit⟩ := PortLaneDispatchDeadline.head Accept value trace
    (by rw [zRoot];omega) zero call raw (f0.trans flagA |>.trans flagStart) (s0.trans stopA |>.trans stopFlag) stay
  refine ⟨r,i,final,selected,old,score,exec,ret,?_,drop⟩
  intro nonzero
  obtain ⟨hitFlag,stopFlag,unchanged,unchangedF,unchangedR,written⟩ := exit nonzero
  have sameNZ : (if row r then FiveStore.eval store (PortLaneRawContact.llabel z) (PortLaneRawContact.rlabel z)
    else FiveStore.eval store (PortLaneRawContact.rlabel z) (PortLaneRawContact.llabel z))≠0 := by
    simpa only [aL,aR,lkeep,rkeep,value] using! nonzero
  rcases highFrame sameNZ with ⟨hTree,hIx⟩
  have same (j : Nat) (hi : 100≤j) (off : j≠103) : final.index j=z.index j :=
    (written j off).trans (hIx j hi)
  have zBase : final.index 101=z.index 83 :=
    (same 101 (by decide) (by decide)).trans (zLane.trans zRoot.symm)
  have tag := headers.flags r
  rw [←zRoot] at tag
  have fence : 128≤z.index 83 := by rw [zRoot];exact recordHi
  have L : 128≤z.index (z.index 83+2) := by rw [ss];exact (sent r).1
  have R : 128≤z.index (z.index 83+3) := by rw [rr];exact inside.1
  have heap : l.state final=l.state x := by
    calc
      l.state final=l.state y := by
        apply l.state_same
        intro j hj
        simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,written j (by have := heapHigh j hj;unfold PortLaneScanRun.flag;omega),
          unchanged]
      _=l.state z := hTree
      _=l.state x := by rw [book.heap,b.heap]
  have witness : (l.state final).best=some e.1 := by rw [heap,b.heap,←PortLaneOrder.head rows,first];rfl
  have resultKey : (PortDeadlineMerge.key final (final.index l.root),final.index l.root)=e.1 := by
    rw [l.state_best] at witness
    unfold PortDeadlineMerge.cell at witness
    split at witness
    · contradiction
    · exact Option.some.inj witness
  have due := congrArg Prod.fst resultKey
  obtain ⟨r',sel,slot,_,_⟩ := PortLaneTail.leafEntry rows e first
  have rr' := Option.some.inj (sel.symm.trans selected)
  have recEq : final.index 101=final.index l.root := by
    have addr : final.index l.root=e.1.2 := congrArg Prod.snd resultKey
    rw [zBase,zRoot,addr,←slot,rr',b.slot]
  have saved : PortScanArena.Protected tab u low y final := by
    refine ⟨?_,fun i _ => congrFun unchangedF i,fun i _ _ => congrFun unchanged i,unchangedR⟩
    intro j use _ _
    apply written
    unfold PortLaneScanRun.flag
    rcases use with j | j | j <;> omega
  refine ⟨hitFlag,stopFlag,?_,(same 102 (by decide) (by decide)).trans rootKeep,due,
    zBase ▸ fence,recEq,?_,?_,before.trans (protect.trans saved),?_,?_,?_⟩
  · dsimp only [decoded] 
    rw [zBase,same (z.index 83+2) (by omega) (by omega),
      same (z.index 83+3) (by omega) (by omega),
      same (z.index (z.index 83+2)+1) (by omega) (by omega),
      same (z.index (z.index 83+3)+1) (by omega) (by omega),
      same (z.index 83+5) (by omega) (by omega),
      tag,ss,rr,lkeep,rkeep,score,edgeRead _ _ old]
    cases mode r <;> cases row r <;> rfl

  · rwa [zBase,same _ (by omega) (by omega)]
  · rwa [zBase,same _ (by omega) (by omega)]
  · intro j lo hi
    exact (same j (by omega) (by omega)).trans (keep j (.inr lo))
  · exact (written 87 (by decide)).trans (stableFloor.trans floor)
  · intro j lo hi
    obtain ⟨l,v⟩ := hold j lo hi
    exact ⟨(written j (by unfold PortLaneScanRun.flag;omega)).trans l,(congrFun unchanged j).trans v⟩


#print axioms stepGap

end PortLaneWholeDeadline
