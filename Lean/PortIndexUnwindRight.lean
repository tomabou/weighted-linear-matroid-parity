import PortIndexPop

/-! Allocate the shared-tree replacement path bottom up from the real
continuation tape, with shared left subtrees. The allocator never writes the old immutable nodes
or the continuation tape. -/
namespace PortIndexUnwindRight
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree join)
open PortIndexPhysical (Resident)
open PortIndexPath (Frame)
open PortIndexLoop (Stack)
open PortDeadlineWalk (words)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def prep : List Atom := [.lit 65 0,.mov 95 61,.mov 61 63,.mov 63 95]
def returnTail : List Atom := [.mov 86 60,.dec 86,.dec 86,.dec 86,.dec 86]
def step : Cmd := block PortIndexPop.readFrame ;;ₚ block prep ;;ₚ PortIndexNode.program ;;ₚ block returnTail
def loop : Cmd := PortChart.loop (.le 93 87) step
def restoreRight (f : Nat → Nat) : Tree Nat Nat → List (Frame Nat Nat) → Tree Nat Nat
  | t,[] => t
  | t,a::s => restoreRight f (join f a.right a.label t) s

variable {F P : Type}

theorem Resident.extend {a b : Nat} {f x : Nat → Nat} (le : a≤b) {t : Tree Nat Nat} {p : Nat}
    (h : Resident a f x t p) : Resident b f x t p := by
  induction h with
  | nil => exact .nil
  | @node m l r item q lp rp low hi low' hi' t v w e c _ _ il ir =>
    exact .node low (by omega) low' (by omega) t v w e c il ir

theorem Stack.transfer {cutoff new base : Nat} {f a b : Nat → Nat}
    {s : List (Frame Nat Nat)} {q : Nat} (old : Stack cutoff f a s q)
    (wide : cutoff≤new) (safe : new≤base)
    (layout : q=base+2*s.length) (frame : ∀ i, 100≤i → i<cutoff ∨ base≤i → b i=a i) :
    Stack new f b s q := by
  induction old with
  | nil =>
    simp at layout
    exact .nil (by omega)
  | @push p v s R rp prev right vL vH tag va ra ih =>
    have pbase : p=base+2*s.length := by simp only [List.length_cons,Nat.mul_succ] at layout;omega
    have stable (i : Nat) (a : 100≤i) (b : i<cutoff) : _ := frame i a (.inl b)
    refine .push (ih pbase) (Resident.extend wide (right.transport stable)) vL (by omega) ?_ ?_ ?_
    · rwa [frame _ vL (.inl vH)]
    · rwa [frame _ (by omega) (.inr (by omega))]
    · rwa [frame _ (by omega) (.inr (by omega))]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

theorem returned (h : 4≤x.index 60) :
    let y := after sc x returnTail
    y.index 86=x.index 60-4 ∧ (∀ i, i≠86 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · simp [returnTail,after,act,setI,put] <;> omega
  · intro i ih; simp [returnTail,after,act,setI,put,ih]

structure FrameWrite (x y : Ctrl F P) (alloc base : Nat) : Prop where
  ptr : y.index 60=alloc+4
  stack : y.index 93=x.index 93-2
  basePtr : y.index 87=base
  found : y.index 83=x.index 83
  retained : ∀ i, 100≤i → i<alloc ∨ alloc+4≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem stage {cutoff base p lptr rptr : Nat} {f : Nat → Nat} {l r : Tree Nat Nat} {v : Nat}
    (cut : 100≤cutoff) (start : x.index 93=p+2) (sp : base≤p)
    (dst : x.index 60=cutoff) (space : cutoff+4≤base)
    (bd : x.index 87=base) (tail : x.index 86=rptr)
    (left : Resident cutoff f x.index l lptr) (right : Resident cutoff f x.index r rptr)
    (vl : 100≤v) (vu : v<cutoff) (blk : x.index v=f v+1) (lbl : x.index p=v)
    (rhs : x.index (p+1)=lptr) :
    ∃ y, Runs sc u step x y 52 ∧
      Resident (cutoff+4) f y.index (join f l v r) (y.index 86) ∧ FrameWrite x y cutoff base := by
  obtain ⟨a,ra,stack⟩ := PortIndexPop.run (sc:=sc) (u:=u) start (by omega) (by omega)
  let b := after sc a prep
  have b65 : b.index 65=0 := by simp [b,prep,after,act,setI,put]
  have bp (i : Nat) (h : i∉[65,95,61,63]) : b.index i=a.index i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at h
    simp [b,prep,after,act,setI,put, *]
  have preserves (i : Nat) (lo : 100≤i) : b.index i=x.index i := by
    rw [bp _ (by simp; omega),stack.frame _ (by simp;omega)]
  have bdst : b.index 60=cutoff := by rw [bp _ (by decide),stack.frame _ (by decide),dst]
  have bl : b.index 61=lptr := by
    have eq : b.index 61=a.index 63 := by simp [b,prep,after,act,setI,put]
    rw [eq,stack.right,rhs]
  have br : b.index 63=rptr := by
    have eq : b.index 63=a.index 61 := by simp [b,prep,after,act,setI,put]
    rw [eq,stack.left,tail]
  have bv : b.index 62=v := by rw [bp _ (by decide),stack.label,lbl]
  have bt : b.index 64=f v+1 := by rw [bp _ (by decide),stack.tag,lbl,blk]
  have b89 : b.index 83=x.index 83 := by rw [bp _ (by decide),stack.frame _ (by decide)]
  have b87 : b.index 87=base := by rw [bp _ (by decide),stack.frame _ (by decide),bd]
  have b93 : b.index 93=p := by rw [bp _ (by decide),stack.top]
  have hl : Resident cutoff f b.index l (b.index 61) :=
    bl ▸ left.transport (fun i lo _ => preserves i lo)
  have hr : Resident cutoff f b.index r (b.index 63) :=
    br ▸ right.transport (fun i lo _ => preserves i lo)
  obtain ⟨c,rc,node,next,keep,v₁,f₁,r₁,c93,c86,c87,c83,_⟩ :=
    PortIndexNode.cached (sc:=sc) (u:=u) (x:=b) f l r v (by rwa [bdst]) b65 bv bt hl.child hr.child
  let y := after sc c returnTail
  obtain ⟨lift,pres,v₂,f₂,r₂⟩ := returned (sc:=sc) (x:=c) (by rw [next,bdst];omega)
  have pos : y.index 86=cutoff := by rw [lift,next,bdst];omega
  have old (i : Nat) (hi : 100≤i) (room : i<cutoff ∨ cutoff+4≤i) : y.index i=x.index i := by
    rw [pres i (by omega),keep _ hi (by rwa [bdst]),preserves i hi]
  have getWords : words y cutoff=⟨lptr,v,rptr,PortIndexNode.word (join f l v r)⟩ := by
    rw [bdst,bl,br] at node
    unfold words at node ⊢
    rw [pres _ (by omega),pres _ (by omega),pres _ (by omega),pres _ (by omega)]
    exact node
  have snap : y.index cutoff=lptr ∧ y.index (cutoff+1)=v ∧
      y.index (cutoff+2)=rptr ∧ y.index (cutoff+3)=PortIndexNode.word (join f l v r) := by
    exact ⟨congrArg PortDeadlineWalk.Job.dst getWords,congrArg PortDeadlineWalk.Job.left getWords,
      congrArg PortDeadlineWalk.Job.right getWords,congrArg PortDeadlineWalk.Job.next getWords⟩
  have ready : Resident (cutoff+4) f y.index (join f l v r) cutoff := by
    unfold join
    exact .node cut (by omega) vl (by omega) (by rw [old _ vl (.inl vu),blk]) snap.1 snap.2.1 snap.2.2.1
      snap.2.2.2 (Resident.extend (by omega) (left.transport (fun i h lo => old i h (.inl lo))))
      (Resident.extend (by omega) (right.transport (fun i h lo => old i h (.inl lo))))
  refine ⟨y,ra.seq ((straight sc u a prep).seq (rc.seq (straight _ _ _ _))),pos ▸ ready,
    ⟨?_,?_,?_,?_,old,?_,?_,?_⟩⟩
  · rw [pres _ (by decide),next,bdst]
  · rw [pres _ (by decide),c93,b93,start];omega
  · rw [pres _ (by decide),c87,b87]
  · rw [pres _ (by decide),c83,b89]
  · exact v₂.trans (v₁.trans stack.val)
  · exact f₂.trans (f₁.trans stack.field)
  · exact r₂.trans (r₁.trans stack.res)


theorem run {f : Nat → Nat} {base alloc : Nat} {t : Tree Nat Nat}
    {frames : List (Frame Nat Nat)}
    (lo : 100≤alloc) (room : alloc+4*frames.length≤base)
    (dst : x.index 60=alloc) (bottom : x.index 87=base)
    (stacked : x.index 93=base+2*frames.length)
    (stack : Stack alloc f x.index frames (x.index 93))
    (resident : Resident alloc f x.index t (x.index 86)) :
    ∃ y, Runs sc u loop x y (54*frames.length+1) ∧
      Resident (alloc+4*frames.length) f y.index (restoreRight f t frames) (y.index 86) ∧
      y.index 93=base ∧ y.index 60=alloc+4*frames.length ∧ y.index 83=x.index 83 ∧
      (∀ i, 100≤i → i<alloc ∨ alloc+4*frames.length≤i → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  induction frames generalizing x alloc t with
  | nil =>
    have same : x.index 93=base := by simpa using stacked
    have done : test x (.le 93 87) := by simp [test,same,bottom]
    exact ⟨x,(Runs.stop sc u done step).mono (by simp),by simpa [restoreRight] using resident,
      same,by simpa using dst,rfl,fun _ _ _ => rfl,rfl,rfl,rfl⟩
  | cons frame parts ih =>
    cases hx : x.index 93 with
    | zero =>
      have cut := stack.room
      omega
    | succ ptr =>
      have top := stack
      rw [hx] at top
      cases top with
      | @push p item _ r rp under rr ilow ihigh tag it side =>
        have descend : p=base+2*parts.length := by
          simp only [List.length_cons,Nat.mul_succ] at stacked
          omega
        have entered : x.index 93=p+2 := hx
        have go : ¬test x (.le 93 87) := by
          change ¬x.index 93≤x.index 87
          omega
        have cap : alloc+4≤base := by simp only [List.length_cons,Nat.mul_succ] at room;omega
        obtain ⟨a,lead,now,w⟩ :=
          stage (sc:=sc) (u:=u) lo entered (by omega) dst cap bottom rfl rr resident ilow ihigh tag it side
        have top' : a.index 93=p := by rw [w.stack,entered];omega
        have remain := Stack.transfer under (by omega) cap descend
          (fun i hi lim => w.retained i hi (by omega))
        rw [←top'] at remain
        obtain ⟨y,tail,next,bottom',end',ans,data,v,f₁,r₁⟩ := ih (x:=a) (alloc:=alloc+4) (t:=join f r item t)
          (by omega) (by simp only [List.length_cons,Nat.mul_succ] at room;omega)
          w.ptr w.basePtr (top'.trans descend) remain now
        have adj : alloc+4+4*parts.length=alloc+4*(1+parts.length) := by omega
        have total : alloc+4+4*parts.length=alloc+4*(parts.length+1) := by omega
        have runtime : 52+2+(54*parts.length+1)≤54*(Frame.mk item r::parts).length+1 := by
          simp only [List.length_cons,Nat.mul_succ]
          omega
        have next' : Resident (alloc+4*(Frame.mk item r::parts).length) f y.index
            (restoreRight f t (Frame.mk item r::parts)) (y.index 86) := by
          simp only [List.length_cons,restoreRight,total] at next ⊢
          exact next
        refine ⟨y,(Runs.again go lead tail).mono runtime,next',bottom',
          by simpa only [List.length_cons,total] using end',ans.trans w.found,?_ ,
          v.trans w.val,f₁.trans w.field,r₁.trans w.res⟩
        intro i hi lim
        rw [data _ hi (by simp only [List.length_cons] at lim;omega),w.retained _ hi (by simp only [List.length_cons] at lim;omega)]

#print axioms run
#print axioms stage
end PortIndexUnwindRight
