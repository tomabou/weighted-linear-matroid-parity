import PortIndexBankInit
import PortIndexUnwind
import PortIndexPhysical

/-! The physical adjacent-subtree join used by the bottom-up builder.
Three real queue slots are read first; then the cached node is written
in a distinct append-only arena, and its pointer is written back. -/
namespace PortIndexBankJoin
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree join)
open PortIndexPhysical (Resident)
open PortDeadlineWalk (words Job)
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def readGroup : List Atom :=
  [.get 61 80,.inc 80,.get 62 80,.inc 80,.get 63 80,.inc 80,.get 64 62,.mov 86 60,.lit 65 0]
def publish : List Atom := [.save 81 86,.inc 81]
def program : Cmd := block readGroup ;;ₚ PortIndexNode.program ;;ₚ block publish

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Group (x y : Ctrl F P) : Prop where
  left : y.index 61=x.index (x.index 80)
  item : y.index 62=x.index (x.index 80+1)
  right : y.index 63=x.index (x.index 80+2)
  next : y.index 80=x.index 80+3
  tag : y.index 64=x.index (x.index (x.index 80+1))
  ptr : y.index 86=x.index 60
  zero : y.index 65=0
  keep : ∀ i, i∉[61,62,63,64,65,80,86] → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem read (lo : 100≤x.index 80) (label : 100≤x.index (x.index 80+1)) :
    Group x (after sc x readGroup) := by
  have no (i : Nat) (h : i<100) (j : Nat) : x.index 80+j≠i := by omega
  have no₀ (i : Nat) (h : i<100) : x.index 80≠i := by omega
  have nm (i : Nat) (h : i<100) : x.index (x.index 80+1)≠i := by omega
  have h₂ : x.index 80+1+1=x.index 80+2 := by omega
  have h₃ : x.index 80+1+1+1=x.index 80+3 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i hi
  all_goals simp [readGroup,after,act,setI,put,h₂,h₃,
    no₀ 61 (by decide),no₀ 80 (by decide),no 61 (by decide) 1,no 80 (by decide) 1,
    no 61 (by decide) 2,no 62 (by decide) 2,no 80 (by decide) 2,
    nm 61 (by decide),nm 62 (by decide),nm 63 (by decide),nm 80 (by decide)]
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at hi
  all_goals simp [*]

theorem save (lo : 100≤x.index 81) :
    let y := after sc x publish
    y.index (x.index 81)=x.index 86 ∧ y.index 81=x.index 81+1 ∧
      (∀ i, i≠81 → i≠x.index 81 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  have a : x.index 81≠81 := by omega
  have b : (81:Nat)≠x.index 81 := by omega
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i ea eb
  all_goals simp [publish,after,act,setI,put,a,b, *]

theorem runComplete {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outLo : 100≤x.index 81)
    (outHi : cutoff+4≤x.index 81) (alloc : x.index 60=cutoff)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u program x y 48 ∧
      Resident (cutoff+4) f y.index (join f l item r) cutoff ∧
      y.index 80=x.index 80+3 ∧ y.index 81=x.index 81+1 ∧ y.index 60=cutoff+4 ∧
      y.index (x.index 81)=cutoff ∧
      (∀ i, 100≤i → (i<cutoff ∨ cutoff+4≤i) → i≠x.index 81 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i∈[82,83,84,87,96,99] → y.index i=x.index i) ∧ (∀ i, i<60 → y.index i=x.index i) := by
  let a := after sc x readGroup
  have s : Group x a := read inLo (by rwa [label])
  have ll : a.index 61=lp := s.left.trans left
  have rr : a.index 63=rp := s.right.trans right
  have aa : a.index 60=cutoff := (s.keep 60 (by decide)).trans alloc
  have cached : a.index 64=f item+1 := by rw [s.tag,label,tag]
  have st (i : Nat) (lo : 100≤i) : a.index i=x.index i := s.keep i (by simp;omega)
  have la : Resident cutoff f a.index l (a.index 61) := ll ▸ lt.transport (fun i lo _ => st i lo)
  have ra : Resident cutoff f a.index r (a.index 63) := rr ▸ rt.transport (fun i lo _ => st i lo)
  obtain ⟨b,j,node,next,keep,bv,bf,br,b93,b86,b87,b83,bLow⟩ :=
    PortIndexNode.cached (sc:=sc) (u:=u) (x:=a) f l r item (by rwa [aa])
      s.zero (s.item.trans label) cached la.child ra.child
  let y := after sc b publish
  have wb : b.index 81=x.index 81 := (bLow _ (by decide) (.inr (by decide)) (by decide) (by decide) (by decide)).trans
    (s.keep _ (by decide))
  obtain ⟨out,moved,replace,yv,yf,yr⟩ := save (sc:=sc) (x:=b) (by rwa [wb])
  have frame (i : Nat) (hi : 100≤i) (apart : i<cutoff ∨ cutoff+4≤i)
      (other : i≠x.index 81) : y.index i=x.index i := by
    rw [replace i (by omega) (by rwa [wb]),keep i hi (by rwa [aa]),st i hi]
  have finish : words y cutoff=⟨lp,item,rp,PortIndexNode.word (join f l item r)⟩ := by
    rw [aa,ll,rr] at node
    unfold words at node ⊢
    rw [replace _ (by omega) (by rw [wb];omega),
      replace _ (by omega) (by rw [wb];omega),replace _ (by omega) (by rw [wb];omega),
      replace _ (by omega) (by rw [wb];omega)]
    exact node
  have frameSmall (i : Nat) (hi : 100≤i) (lo : i<cutoff) : y.index i=x.index i :=
    frame i hi (.inl lo) (by omega)
  have fit : Resident (cutoff+4) f y.index (join f l item r) cutoff := by
    unfold join
    exact .node lo (by omega) il (by omega) (by rw [frameSmall _ il ih,tag])
      (congrArg Job.dst finish) (congrArg Job.left finish) (congrArg Job.right finish) (congrArg Job.next finish)
      (PortIndexUnwind.Resident.extend (by omega) (lt.transport frameSmall))
      (PortIndexUnwind.Resident.extend (by omega) (rt.transport frameSmall))
  refine ⟨y,(straight sc u x readGroup).seq (j.seq (straight _ _ _ _)),fit,?_,?_,?_,?_,frame,
    yv.trans (bv.trans s.val),yf.trans (bf.trans s.field),yr.trans (br.trans s.res),?_,?_⟩
  · rw [replace _ (by decide) (by rw [wb];omega),
      bLow _ (by decide) (.inr (by decide)) (by decide) (by decide) (by decide),s.next]
  · rw [moved,wb]
  · rw [replace _ (by decide) (by rw [wb];omega),next,aa]
  · rw [←wb,out,b86,s.ptr,alloc]
  · intro i m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [replace _ (by decide) (by rw [wb];omega),
        bLow _ (by decide) (.inr (by decide)) (by decide) (by decide) (by decide),s.keep _ (by decide)]

  · intro i hi
    rw [replace _ (by omega) (by rw [wb];omega),
      bLow _ (by omega) (.inl hi) (by omega) (by omega) (by omega),
      s.keep _ (by simp;omega)]

theorem run {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outLo : 100≤x.index 81)
    (outHi : cutoff+4≤x.index 81) (alloc : x.index 60=cutoff)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (lt : Resident cutoff f x.index l lp) (rt : Resident cutoff f x.index r rp) :
    ∃ y, Runs sc u program x y 48 ∧
      Resident (cutoff+4) f y.index (join f l item r) cutoff ∧
      y.index 80=x.index 80+3 ∧ y.index 81=x.index 81+1 ∧ y.index 60=cutoff+4 ∧
      y.index (x.index 81)=cutoff ∧
      (∀ i, 100≤i → (i<cutoff ∨ cutoff+4≤i) → i≠x.index 81 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i∈[82,83,84,87,96,99] → y.index i=x.index i) := by
  obtain ⟨y,r,h,src,dst,al,slot,k,v,fi,res,z,_⟩ := runComplete (sc:=sc) (u:=u) lo inLo outLo outHi alloc il ih tag left label right lt rt
  exact ⟨y,r,h,src,dst,al,slot,k,v,fi,res,z⟩

#print axioms runComplete
#print axioms run
end PortIndexBankJoin
