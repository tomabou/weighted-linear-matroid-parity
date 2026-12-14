import PortLaneWholeProbe
import PortLaneScanBill

/-! Scan state whose mathematical index is the unread *stable* stream.
The four bank constructor needs to establish these fields once. The
actual scan body maintains them using the charged cursor/book proof. -/
namespace PortLaneScene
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

structure Config (tab : Table) (u : Input F P) (s : Store F) (N w D : Nat)
    (l : HeapLayout d) (origin : Ctrl F P) where
  low : Nat
  high : Nat
  base : Nat
  border : Nat
  stop : Nat
  cloneFloor : Nat
  scratch : Nat
  levels : Nat
  send : Route d → Nat
  mode : Route d → Bool
  row : Route d → Bool
  names : Route d → Nat → Nat
  forbid : Route d → Nat
  jobs : Route d → List Job
  foot : Nat → Prop
  clean : ∀ i, foot i → 128≤i
  fresh : ∀ i, cloneFloor≤i → i<scratch → foot i
  width : 128≤StencilPort.header tab
  top : 128≤border
  heap : ∀ i∈l.cells, max 128 low≤i
  cache : 128≤origin.index (StencilPort.header tab+6)
  limit : high≤PortScanArena.limit u.n low
  matrix : N≤64*w*w
  stack : scratch+2*levels≤high
  root : 128≤l.root
  memSpace : Space tab N w D low high (PortLaneRAMRead.tape origin)
  beforeBanks : ∀ i, i=3 ∨ (StencilPort.header tab≤i ∧ i≤StencilPort.header tab+6) →
    (i<PortChart.queueBase tab u ∨ PortChart.positions tab u≤i) ∧ i<low

variable {tab : Table} {u : Input F P} {s : Store F} {N w D : Nat}
  {l : HeapLayout d} {origin : Ctrl F P}

def pointer (a : Config tab u s N w D l origin) (_r : Route d) (p : Nat) :=
  128≤p ∧ p+1<a.low ∧ origin.index (p+1)<N

def fee (a : Config tab u s N w D l origin) (r : Route d) (p : Nat) :=
  PortIndexPacket.deadline origin (a.send r) p (a.mode r)

def edge (a : Config tab u s N w D l origin) (r : Route d) (p : Nat) : Nat×Nat :=
  if a.row r then (origin.index (a.send r+1),origin.index (p+1))
  else (origin.index (p+1),origin.index (a.send r+1))

structure State (a : Config tab u s N w D l origin)
    (es : List (Entry (Lex P) × (Nat×Nat))) (x : Ctrl F P) : Prop where
  data : ∃ (alloc : Nat) (rows : Lanes (Lex P) (Nat×Nat) d)
    (trees : Route d → Tree Nat Nat) (old : Route d → Option Nat),
    PortLaneBook.Book l a.base alloc rows trees a.names a.forbid old (fee a) (edge a) a.foot x ∧
    PortLaneHeaders.Headers l a.base a.border a.stop alloc a.send a.mode a.row old a.jobs x ∧
    PortLaneLiveRows.Model old a.names a.forbid trees (pointer a) ∧
    ordered rows=es ∧ x.index 60=alloc ∧ a.low≤alloc ∧ a.cloneFloor≤alloc ∧
    alloc+4*a.levels*es.length≤a.scratch ∧ (∀ r, depth (trees r)≤a.levels)
  spatial : PortScanArena.Protected tab u a.low origin x
  lowTape : ∀ i, 128≤i → i<a.low → x.index i=origin.index i
  live : Live tab s N w (PortLaneRAMRead.tape x)
  indexed : Indexed tab N w D (PortLaneRAMRead.tape x)
  sender : ∀ r, pointer a r (a.send r) ∧ origin.index (a.send r)=a.forbid r+1
  floor : x.index 87=a.scratch
  root : x.index 102=l.root
  flag : x.index 103=0
  stop : x.index 104=1

theorem State.ptr {a : Config tab u s N w D l origin}
    {x : Ctrl F P} {es : List (Entry (Lex P) × (Nat×Nat))} (h : State a es x)
    {r : Route d} {p : Nat} (hp : pointer a r p) :
    x.index p=origin.index p ∧ x.index (p+1)=origin.index (p+1) := by
  obtain ⟨lo,hi,_⟩ := hp
  exact ⟨h.lowTape p lo (by omega),h.lowTape (p+1) (by omega) hi⟩

theorem State.weight {a : Config tab u s N w D l origin}
    {x : Ctrl F P} {es : List (Entry (Lex P) × (Nat×Nat))} (h : State a es x)
    {r : Route d} {p : Nat} (hp : pointer a r p) :
    PortIndexPacket.deadline x (a.send r) p (a.mode r)=fee a r p := by
  have left := (h.sender r).1
  obtain ⟨s₁,s₂,_⟩ := left
  obtain ⟨p₁,p₂,_⟩ := hp
  exact PortLaneHot.nextPrice (x:=origin) (y:=x) ⟨by omega,s₂⟩ ⟨by omega,p₂⟩ h.spatial.val

theorem State.matrixSpace {a : Config tab u s N w D l origin}
    {x : Ctrl F P} {es : List (Entry (Lex P) × (Nat×Nat))} (h : State a es x) :
    Space tab N w D a.low a.high (PortLaneRAMRead.tape x) := by
  have frame (i : Nat) (b : i=3 ∨ (StencilPort.header tab≤i ∧ i≤StencilPort.header tab+6)) :
      x.index i=origin.index i := by
    obtain ⟨rest,lower⟩ := a.beforeBanks i b
    exact h.spatial.idx i (by omega) rest (.inl lower)
  have k₁ := frame (StencilPort.header tab+1) (.inr (by omega))
  have k₄ := frame (StencilPort.header tab+4) (.inr (by omega))
  have k₅ := frame (StencilPort.header tab+5) (.inr (by omega))
  have k₆ := frame (StencilPort.header tab+6) (.inr (by omega))
  have k₃ := frame 3 (.inl rfl)
  exact ⟨a.memSpace.headerHi,a.memSpace.labelEnd,
    by simpa only [PortLaneRAMRead.tape,k₄] using a.memSpace.ownersLeft,
    by simpa only [PortLaneRAMRead.tape,k₅] using a.memSpace.ownersRight,
    a.memSpace.dirStart,a.memSpace.dirEnd,a.memSpace.scratch,
    by simpa only [PortLaneRAMRead.tape,k₁] using a.memSpace.base,
    by simpa only [PortLaneRAMRead.tape,k₃] using a.memSpace.vertical,
    by simpa only [PortLaneRAMRead.tape,k₆] using a.memSpace.cache⟩

theorem State.cache {a : Config tab u s N w D l origin}
    {x : Ctrl F P} {es : List (Entry (Lex P) × (Nat×Nat))} (h : State a es x) :
    128≤x.index (StencilPort.header tab+6) := by
  have ⟨b,c⟩ := a.beforeBanks (StencilPort.header tab+6) (.inr (by omega))
  rw [h.spatial.idx _ (.inr (.inr (by omega))) b (.inl c)]
  exact a.cache

def budget (a : Config tab u s N w D l origin) := StencilRawRead.cost tab w+80*a.levels+28*d+129

variable {sc : Scalars P}

theorem checked (a : Config tab u s N w D l origin) :
    PortLaneScanRun.Checked (sc:=sc) (u:=u) (State a)
      (fun e => FiveStore.eval s e.2.1 e.2.2) tab 102 (budget a) := by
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
    have localModel : PortLaneLiveRows.Model old a.names a.forbid trees (PortLaneWholeProbe.safeId N x) := by
      refine ⟨model.live,?_⟩
      intro r i hi
      have p := model.ids r i hi
      exact ⟨p.1, (state.ptr p).2 ▸ p.2.2⟩
    obtain ⟨r,k,y,selected,oldHead,edgeEq,trace,value,hit,miss⟩ :=
      PortLaneWholeProbe.step (sc:=sc) (u:=u) (tab:=tab) b h localModel a.top
        (fun i m => Nat.le_trans (Nat.le_max_left _ _) (a.heap i m)) a.clean (by decide) state.root
        send allocated room state.indexed state.live a.width state.cache a.matrix state.matrixSpace
        a.limit low (fun i m => Nat.le_trans (Nat.le_max_right _ _) (a.heap i m))
        stack costKey fresh state.flag state.stop first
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
    refine ⟨y,trace.mono q,key,?_,fun no => hit (by rw [v];exact no)⟩
    intro empty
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

theorem run (a : Config tab u s N w D l origin)
    {es : List (Entry (Lex P) × (Nat×Nat))} {x : Ctrl F P}
    (h : State a es (after sc x PortLaneScanRun.initialise)) :
    ∃ y, Runs sc u (PortLaneScanRun.program tab 102) x y
      ((budget a+2)*PortLaneScanRun.Answer.visits (fun e => FiveStore.eval s e.2.1 e.2.2) es+3) ∧
      y.index 103=(PortLaneScanRun.Answer.find (fun e => FiveStore.eval s e.2.1 e.2.2) es).flag ∧
      (∀ e, PortLaneScanRun.Answer.find (fun e => FiveStore.eval s e.2.1 e.2.2) es=.hit e →
        y.field 1=FiveStore.eval s e.2.1 e.2.2) :=
  PortLaneScanRun.runExact (checked (sc:=sc) a) h

#print axioms run
#print axioms State.ptr
#print axioms State.weight
end PortLaneScene
