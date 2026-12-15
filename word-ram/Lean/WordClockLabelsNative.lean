import WordClockLabels
namespace WordRAM.FieldCPU.Repair.Reseat.LabelMap
open Ordinary Native Probe WordAudit.Foreign.Weave ParityCode
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j n z :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b}
    {s t y:Slots}

def beginMap:=copy 10 24 ⋈ₛ copy 11 25

theorem prepare (s:Slots) :
    ∃t,Paint beginMap s t 2 ∧ t 10=s 24 ∧ t 11=s 25 ∧
      ∀i,i≠10→i≠11→t i=s i:=by
  let v:=write s 10 (s 24)
  let t:=write v 11 (v 25)
  have h:Paint (copy 10 24) s v 1:=.act _ _
  have g:Paint (copy 11 25) v t 1:=.act _ _
  exact ⟨t,h.join g,rfl,rfl,fun i x y=>by simp [t,v,write,x,y]⟩

structure Shadow (σ τ:State b f) (p q d n:Nat):Prop where
  lookup:∀i<n,index τ (p+i)=d+2*i
  stored:∀i<n,index τ (q+i)=index σ (p+i)
  frame:∀i,Small b i→fixed i→(i<p ∨ p+n≤i)→(i<q ∨ q+n≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem publish (L:Lines b pc (emit save pc) prog) (pos:σ.pc.val=pc)
    (size:Capped (index σ) z) (room:Small b (z+(8*n+3)))
    (low:26<p) (sep:p+n≤q) (cap:Small b (q+n))
    (r24:index σ 24=p) (r25:index σ 25=q) (r26:index σ 26=p+n) (r13:index σ 13=d):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤8*n+3 ∧ τ.pc.val=pc+width save ∧
      Shadow σ τ p q d n:=by
  obtain ⟨t,h,a,b',e⟩:=prepare (index σ)
  obtain ⟨v,g,l,k⟩:=saved low sep (a.trans r24) (b'.trans r25)
    ((e _ (by decide) (by decide)).trans r13) ((e _ (by decide) (by decide)).trans r26)
  have e₁:Paint save (index σ) v (8*n+3):=(h.join g).le (by omega)
  obtain ⟨τ,j,run,cost,fin,actual,data,out⟩:=realize (C:=C) (I:=I) (H:=H) e₁ L
    (cap.down (by change 26≤q+n;omega)) pos size room
  refine ⟨τ,j,run,cost,fin,⟨?_,?_,?_,data,out⟩⟩
  · intro i m
    exact (actual _ (cap.down (by omega))).trans (l i m).1
  · intro i m
    exact (actual _ (cap.down (by omega))).trans ((l i m).2.trans (e _ (by omega) (by omega)))
  intro i sm f x y
  exact (actual _ sm).trans ((k _ f x y).trans (e _ f.1 f.2.1))

theorem retire (L:Lines b pc (emit restore pc) prog) (pos:τ.pc.val=pc)
    (size:Capped (index τ) z) (room:Small b (z+(5*n+3)))
    (low:26<p) (sep:p+n≤q) (cap:Small b (q+n))
    (r24:index τ 24=p) (r25:index τ 25=q) (r26:index τ 26=p+n)
    (archive:∀i<n,index τ (q+i)=index σ (p+i)):
    ∃υ j,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) j ∧ j≤5*n+3 ∧ υ.pc.val=pc+width restore ∧
      (∀i,Small b i→fixed i→index υ i=if p≤i ∧ i<p+n then index σ i else index τ i) ∧
      υ.data=τ.data ∧ υ.out=τ.out:=by
  obtain ⟨t,h,a,b',e⟩:=prepare (index τ)
  obtain ⟨v,g,l,k⟩:=restored low sep (a.trans r24) (b'.trans r25)
    ((e _ (by decide) (by decide)).trans r26)
  have e₁:Paint restore (index τ) v (5*n+3):=(h.join g).le (by omega)
  obtain ⟨υ,j,run,cost,fin,actual,data,out⟩:=realize (C:=C) (I:=I) (H:=H) e₁ L
    (cap.down (by change 26≤q+n;omega)) pos size room
  refine ⟨υ,j,run,cost,fin,?_,data,out⟩
  intro i sm f
  rw [actual _ sm]
  split
  next h=>
    obtain ⟨j,hj,rfl⟩:∃j,j<n ∧ i=p+j:=⟨i-p,by omega,by omega⟩
    exact (l j hj).trans ((e _ (by omega) (by omega)).trans (archive j hj))
  exact (k _ f (by omega)).trans (e _ f.1 f.2.1)

#print axioms publish
#print axioms retire
end WordRAM.FieldCPU.Repair.Reseat.LabelMap
