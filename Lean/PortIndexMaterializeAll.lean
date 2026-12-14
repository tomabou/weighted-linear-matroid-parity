import PortIndexMaterialize
import PortIndexBankAll

/-! The full fixed command consumes the same number of steps while
preserving everything outside the old scratch words and the two
allocated subintervals, in particular the aligned store directory. -/
namespace PortIndexMaterializeAll
open PortIndexMaterialize (program material)
open Lean.Grind PortChart ParityCode
open PortIndexBuild (Forest stack)
open PortIndexBankPass (Stored)
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree Good items depth)
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem runAll {alloc base : Nat} (f : Nat → Nat) (labels : List Nat)
    (lo : 100≤alloc) (input : 100≤x.index 80) (room : alloc+4*labels.length≤base)
    (sep : x.index 87≤base) (srcEnd : x.index 87=x.index 80+labels.length)
    (dst : x.index 81=base) (bank : x.index 96=base) (queue : x.index 99=labels.length)
    (ready : x.index 60=alloc) (zero : x.index 65=0) (zz : x.index 84=0)
    (read : ∀ i (h : i<labels.length), x.index (x.index 80+i)=labels[i])
    (present : ∀ i∈labels, 100≤i ∧ i<alloc ∧ x.index i=f i+1) :
    ∃ y t, Runs sc u program x y (174*labels.length+7) ∧ y.index 60=alloc+4*labels.length ∧
      Resident (alloc+4*labels.length) f y.index t (y.index base) ∧
      Good f t ∧ items t=labels ∧ depth t≤labels.length.log2+1 ∧ (∀ i, i<60 ∨ 100≤i ∧ (i<alloc ∨ base+2*labels.length<i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨a,p,last,strip,ar,av,af,ares,low⟩ := PortIndexBankInit.runWithFrame (sc:=sc) (u:=u)
    input zero srcEnd (by rwa [dst])
  let b := after sc a PortIndexBank.rewind
  obtain ⟨r,w,n,trail,keep,bv,bf,bres⟩ := PortIndexBank.reset sc a
  have unchanged (i : Nat) (iLo : 100≤i) : b.index i=a.index i := keep _ (by simp;omega)
  have bk : a.index 96=base := (low _ (by decide) (by decide) (by decide) (by decide)).trans bank
  have nn : b.index 82=labels.length := n.trans ((low _ (by decide) (by decide) (by decide) (by decide)).trans queue)
  have tree : Stored alloc f b.index (stack labels) base := by
    refine material labels ?_ ?_ ?_
    · intro i h
      rw [unchanged _ (by omega)]
      rcases Nat.lt_or_eq_of_le h with less|rfl
      · have eq := (strip i less).1
        rwa [dst] at eq
      · simpa [dst] using last
    · intro i h
      rw [unchanged _ (by omega)]
      simpa [dst,read i h] using (strip i h).2
    · intro i m
      obtain ⟨l,lim,e⟩ := present i m
      refine ⟨l,lim,?_⟩
      rw [unchanged i l,ar i l (.inl (by omega)),e]
  obtain ⟨valid,list,sz,ht⟩ := PortIndexBuild.stack_model f labels
  have inputs : PortIndexBank.Ready b base alloc f (stack labels) :=
    ⟨lo,by rwa [sz],(keep _ (by decide)).trans ((low _ (by decide) (by decide) (by decide) (by decide)).trans ready),
      r.trans bk,w.trans bk,nn.trans sz.symm,(keep _ (by decide)).trans bk,trail,
      (keep _ (by decide)).trans ((low _ (by decide) (by decide) (by decide) (by decide)).trans zz),tree⟩
  have szBound : (stack (K:=Nat) labels).size<2^(labels.length.log2+1) := sz ▸ Nat.lt_log2_self
  obtain ⟨y,t,q,alloc',image,wf,items',height,stable,yv,yf,yr⟩ :=
    PortIndexBankAll.runAll (sc:=sc) (u:=u) (labels.length.log2+1) szBound inputs valid
  refine ⟨y,t,(p.seq ((straight sc u a PortIndexBank.rewind).seq q)).mono ?_,
    by simpa [sz] using alloc',by simpa [sz] using image,wf,items'.trans list,by simpa [ht] using height,?_,
    yv.trans (bv.trans av),yf.trans (bf.trans af),yr.trans (bres.trans ares)⟩
  · simp [PortIndexBank.rewind,sz]
    omega
  · intro i side
    refine (stable i (by rwa [sz])).trans ((keep i (by simp;omega)).trans ?_)
    rcases side with h|⟨hi,li⟩
    · exact low i (by omega) (by omega) (by omega) (by omega)
    exact ar i hi (by omega)

#print axioms runAll
end PortIndexMaterializeAll
