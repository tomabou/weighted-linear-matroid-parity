import WordClockGatherLoop
import WordAuditPaper
import WordAuditStroke

namespace WordAudit.Clock.Gather
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
variable {s u:Slots} {i j q p k:Nat} {xs:List Nat} {name:Nat→Nat}




variable {lo hi l h d:Nat} {ok:Bool} {filter:Nat→Bool}


open Squeeze (row)
def closing:=Plot.loop 8 22 (emitAt 8 10 ⋈ₛ inc 8)
def full:=clear 10 ⋈ₛ gather ⋈ₛ Plot.test 8 21 (copy 8 13) closing

theorem replicate_run (low:22<s 8) (last:s 8+k=s 22):
    ∃u,Paint closing s u (4*k+1) ∧ u 8=s 22 ∧
      (∀i<k,u (s 8+i)=s 10) ∧
      ∀i,i≠8→(i<s 8∨s 22≤i)→u i=s i:=by
  induction k generalizing s with
  | zero=>
    refine ⟨s,⟨_,.done (by omega),by decide⟩,by omega,?_,fun _ _ _=>rfl⟩
    intro i m;omega
  | succ k ih=>
    let v:=write s (s 8) (s 10)
    let t:=write v 8 (v 8+1)
    have a:Paint (emitAt 8 10) s v 1:=.act _ _
    have b:Paint (inc 8) v t 1:=.act _ _
    have k₀:t 8=s 8+1:=by simp [t,v,write,show 8≠s 8 by omega]
    have fixed (i:Nat)(ne:i≠8)(lo:i≠s 8):t i=s i:=by simp [t,v,write,ne,lo]
    have k₁:=fixed 22 (by decide) (by omega)
    obtain ⟨u,p,r,h,y⟩:=ih (s:=t) (by omega) (by omega)
    refine ⟨u,(Paint.more (i:=8) (j:=22) (by omega) (a.join b) p).le (by omega),r.trans k₁,?_,?_⟩
    · intro i lt
      cases i with
      | zero=>rw [Nat.add_zero,y _ (by omega) (.inl (by omega))];simp [t,v,write,show s 8≠8 by omega]
      | succ i=>rw [show s 8+i.succ=t 8+i by omega,h i (by omega),fixed _ (by decide) (by omega)]
    intro j ne off
    exact (y j ne (by omega)).trans (fixed _ ne (by omega))

def seeded (u:Slots) (q src:Nat) (name:Nat→Nat) (xs:List Nat) (n:Nat):=
  (xs=[] ∧ u 10=0 ∧ u 8=q) ∨ ∃ys i k, xs=ys++[i] ∧ u 10=name i ∧ u 8=src+n ∧
    xs.length+k=n ∧ row u src name (pad xs i k)

theorem finish (low:22<s 8) (pin:s 21=s 8) (last:s 8+k=s 22) (fit:xs.length≤k)
    (e:u 8=s 8+xs.length) (r:row u (s 8) name xs)
    (m:u 10=(xs.getLast?.map name).getD 0)
    (f:∀j,safe j→(j<s 8∨s 8+xs.length≤j)→u j=s j):
    ∃t,Paint (Plot.test 8 21 (copy 8 13) closing) u t (4*k+3) ∧
      seeded t (s 13) (s 8) name xs k ∧
      ∀j,safe j→(j<s 8∨s 22≤j)→t j=s j:=by
  have k₂₁: u 21=s 8:=(f 21 (by unfold safe;decide) (.inl (by omega))).trans pin
  have k₂₂:=f 22 (by unfold safe;decide) (.inl (by omega))
  by_cases h:xs=[]
  · subst xs
    let t:=write u 8 (u 13)
    have c:Paint (copy 8 13) u t 1:=.act _ _
    have sm:u 8≤u 21:=by simpa [k₂₁] using Nat.le_of_eq e
    refine ⟨t,(Paint.branch_yes (d':=closing) sm c).le (by omega),.inl ⟨rfl,?_,?_⟩,?_⟩
    · simpa [t,write] using m
    · simp [t,write,f 13 (by unfold safe;decide) (.inl (by omega))]
    intro j v b;simp [t,write,v.2.1,f j v (by omega)]
  let y:=xs.dropLast
  let i:=xs.getLast h
  have split:xs=y++[i]:=(List.dropLast_concat_getLast h).symm
  have z: u 10=name i:=by rw [m,List.getLast?_eq_some_getLast h];rfl
  have large:=List.length_pos_iff.mpr h
  obtain ⟨t,g,t8,h₁,y'⟩:=replicate_run (s:=u) (k:=k-xs.length) (by omega) (by omega)
  have same:=y' 10 (by decide) (.inl (by omega))
  refine ⟨t,(Paint.branch_no (i:=8) (j:=21) (c':=copy 8 13) (by omega) g).le (by omega),
    .inr ⟨y,i,k-xs.length,split,same.trans z,by omega,by omega,?_⟩,?_⟩
  · intro d j hit
    unfold pad at hit
    by_cases lt:d<xs.length
    · rw [List.getElem?_append_left lt] at hit
      exact (y' _ (by omega) (.inl (by omega))).trans (r d j hit)
    rw [List.getElem?_append_right (by omega)] at hit
    have a:j=i:=(List.mem_replicate.mp (List.mem_of_getElem? hit)).2
    have b:d-xs.length<k-xs.length:=by simpa using (List.getElem?_eq_some_iff.mp hit).choose
    rw [show s 8+d=u 8+(d-xs.length) by omega,h₁ _ b,z,a]
  intro j ok off
  exact (y' j ok.2.1 (by omega)).trans (f j ok (by omega))


def cost (m k:Nat):=16*m+4*k+5

theorem fill (a:Table s xs name filter) (low:22<s 8)
    (endAt:s 6+xs.length=s 7) (pin:s 21=s 8) (last:s 8+k=s 22)
    (fit:(xs.filter filter).length≤k):
    ∃t,Paint full s t (cost xs.length k) ∧
      seeded t (s 13) (s 8) name (xs.filter filter) k ∧
      ∀j,safe j→(j<s 8∨s 22≤j)→t j=s j:=by
  let z:=write s 10 0
  have run:Paint (clear 10) s z 1:=.act _ _
  have read (j:Nat) (h:j≠10):z j=s j:=by simp [z,write,h]
  have q:Table z xs name filter:=by
    intro j i hit
    obtain ⟨h,d,e⟩:=a j i hit
    have p:=e.a₀;have p':=e.a₁;have p'':=e.a₂
    rw [read 6 (by decide),read 8 (by decide)]
    exact ⟨h,d,p,p',p'',(read _ (by omega)).trans e.head,
      by rw [read _ (by omega),read _ (by decide)];exact e.mark,
      (read _ (by omega)).trans e.dest,(read _ (by omega)).trans e.value,e.clean⟩
  obtain ⟨u,ev,_,r,l,t,frame⟩:=sweep q (by rw [read _ (by decide)];omega)
    (by rw [read _ (by decide),read _ (by decide),endAt])
  rw [read 8 (by decide)] at r l frame
  rw [show z 10=0 by simp [z,write]] at t
  obtain ⟨v,g,out,same⟩:=finish low pin last fit r l t
    (fun j ok off=>(frame j ok off).trans (read _ ok.2.2.2.1))
  exact ⟨v,(run.join (ev.join g)).le (by unfold cost;omega),out,same⟩

#print axioms fill
end WordAudit.Clock.Gather
