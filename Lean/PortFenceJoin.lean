import PortIndexFootprint
import PortIndexBankJoin

/-! Every physical join preserves a noncontiguous footprint including the endpoint tag. -/
namespace PortFence
open PortIndexFootprint (Safe)
variable {fr : Nat → Prop}
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree join)
open PortDeadlineWalk (words Job)
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

open PortIndexBankJoin (program readGroup Group read publish save)
theorem extend {a b : Nat} {t : Tree Nat Nat} {p : Nat} {f ix : Nat → Nat}
    (grow : a≤b) (h : Safe fr a f ix t p) : Safe fr b f ix t p :=
  h.transport grow (fun _ _ _ _ => rfl) (fun _ => id)

theorem runComplete {cutoff item lp rp : Nat} {f : Nat → Nat} {l r : Tree Nat Nat}
    (lo : 100≤cutoff) (inLo : 100≤x.index 80) (outLo : 100≤x.index 81)
    (outHi : cutoff+4≤x.index 81) (alloc : x.index 60=cutoff)
    (il : 100≤item) (ih : item<cutoff) (tag : x.index item=f item+1)
    (left : x.index (x.index 80)=lp) (label : x.index (x.index 80+1)=item)
    (right : x.index (x.index 80+2)=rp)
    (above : ∀ i, cutoff≤i → fr i) (tagged : fr item)
    (lt : Safe fr cutoff f x.index l lp) (rt : Safe fr cutoff f x.index r rp) :
    ∃ y, Runs sc u program x y 48 ∧
      Safe fr (cutoff+4) f y.index (join f l item r) cutoff ∧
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
  have la : Safe fr cutoff f a.index l (a.index 61) := ll ▸ lt.same (fun i lo _ => st i lo)
  have ra : Safe fr cutoff f a.index r (a.index 63) := rr ▸ rt.same (fun i lo _ => st i lo)
  obtain ⟨b,j,node,next,keep,bv,bf,br,b93,b86,b87,b83,bLow⟩ :=
    PortIndexNode.cached (sc:=sc) (u:=u) (x:=a) f l r item (by rwa [aa])
      s.zero (s.item.trans label) cached la.resident.child ra.resident.child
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
  have fit : Safe fr (cutoff+4) f y.index (join f l item r) cutoff := by
    unfold join
    exact .node lo (by omega) il (by omega) tagged
      (above _ (by omega)) (above _ (by omega)) (above _ (by omega)) (above _ (by omega))
      (by rw [frameSmall _ il ih,tag])
      (congrArg Job.dst finish) (congrArg Job.left finish) (congrArg Job.right finish) (congrArg Job.next finish)
      (extend (by omega) (lt.same frameSmall))
      (extend (by omega) (rt.same frameSmall))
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


#print axioms extend
#print axioms runComplete

end PortFence
