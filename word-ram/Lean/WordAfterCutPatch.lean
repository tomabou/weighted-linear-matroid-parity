import WordAuditStroke

namespace WordAudit.Foreign.Weave.Refresh
set_option maxHeartbeats 750000
set_option maxRecDepth 6400

variable {s t v w:Slots} {d a r j n x z e m k p q u l i o N D : Nat}

/-- Erase the slot marker on a retired physical record. -/
def erase (r:Nat):Plot :=
  copy 23 r ⋈ₛ inc 23 ⋈ₛ inc 23 ⋈ₛ emitAt 23 22

theorem eraseRun (pos:s r=a) (_low:26<a) (val:s 22=n) :
    ∃t,Paint (erase r) s t 4 ∧ t (a+2)=n ∧
       ∀i,i≠23→i≠a+2→t i=s i := by
  let t:=write s 23 a
  let v:=write t 23 (a+1)
  let w:=write v 23 (a+2)
  let x:=write w (a+2) n
  have h₀:Paint (copy 23 r) s t 1:=by unfold t;rw [←pos];exact .act _ _
  have h₁:Paint (inc 23) t v 1:=.act _ _
  have h₂:Paint (inc 23) v w 1:=.act _ _
  have h₃:Paint (emitAt 23 22) w x 1:=by unfold x;rw [←val];exact .act _ _
  refine ⟨x,h₀.join (h₁.join (h₂.join h₃)),by simp [x,write],?_⟩
  intro i y z
  simp [x,w,v,t,write,y,z]

def eraseBoth : Plot:=copy 22 1 ⋈ₛ inc 22 ⋈ₛ erase 17 ⋈ₛ erase 18

theorem eraseBothRun (num:s 1=N) (row:s 17=a) (col:s 18=d)
    (lr:26<a) (lc:26<d) :
    ∃t,Paint eraseBoth s t 10 ∧ t (a+2)=N+1 ∧ t (d+2)=N+1 ∧
      ∀i,i≠22→i≠23→i≠a+2→i≠d+2→t i=s i:=by
  let t:=write s 22 N
  let v:=write t 22 (N+1)
  have h:Paint (copy 22 1) s t 1:=by unfold t;rw [←num];exact .act _ _
  have z:Paint (inc 22) t v 1:=.act _ _
  obtain ⟨w,j,a₁,s₁⟩:=eraseRun (s:=v) (r:=17) (a:=a) row lr (n:=N+1) rfl
  obtain ⟨x,k,a₂,s₂⟩:=eraseRun (r:=18) ((s₁ _ (by decide) (by omega)).trans col) lc
    (show w 22=N+1 from s₁ _ (by decide) (by omega))
  refine ⟨x,h.join (z.join (j.join k)),?_,a₂,?_⟩
  · by_cases g:a=d
    · exact g.symm ▸ a₂
    exact (s₂ _ (by omega) (by omega)).trans a₁
  intro i p q m n
  rw [s₂ i q n,s₁ i q m]
  simp [v,t,write,p]

/-- Store one logical pointer, orientation, and physical number. -/
def install (r j:Nat):Plot:=
  emitAt j r ⋈ₛ copy 23 r ⋈ₛ inc 23 ⋈ₛ emitAt 23 22 ⋈ₛ inc 23 ⋈ₛ emitAt 23 14

theorem installRun (dest:s j=d) (low:26<d) (rsmall:r≤26)
    (src:s r=a) (lo:26<a) (ok:a+2<d) (side:s 22=x) (slot:s 14=z):
    ∃t,Paint (install r j) s t 6 ∧ t d=a ∧ t (a+1)=x ∧ t (a+2)=z ∧
      ∀i,i≠23→i≠d→i≠a+1→i≠a+2→t i=s i := by
  let u:=write s d a
  let t:=write u 23 a
  let v:=write t 23 (a+1)
  let w:=write v (a+1) x
  let p:=write w 23 (a+2)
  let b:=write p (a+2) z
  have h₀:Paint (emitAt j r) s u 1:=by unfold u;rw [←dest,←src];exact .act _ _
  have h₁:Paint (copy 23 r) u t 1:=by
    have e:u r=a:=by simp [u,write,show r≠d by omega,src]
    unfold t;rw [←e];exact .act _ _
  have h₂:Paint (inc 23) t v 1:=.act _ _
  have h₃:Paint (emitAt 23 22) v w 1:=by
    have e:v 22=x:=by simp [v,t,u,write,show 22≠d by omega,side]
    unfold w;rw [←e];exact .act _ _
  have h₄:Paint (inc 23) w p 1:=by
    have e:w 23=a+1:=by simp [w,v,write,show 23≠a+1 by omega]
    change Paint (inc 23) w (write w 23 ((a+1)+1)) 1
    rw [←e];exact .act _ _
  have h₅:Paint (emitAt 23 14) p b 1:=by
    have e:p 14=z:=by simp [p,w,v,t,u,write,show 14≠d by omega,show 14≠a+1 by omega,slot]
    unfold b;rw [←e];exact .act _ _
  refine ⟨b,h₀.join (h₁.join (h₂.join (h₃.join (h₄.join h₅)))),?_,?_,by simp [b,write],?_⟩
  · simp [b,p,w,v,t,u,write,show d≠23 by omega,show d≠a+1 by omega,show d≠a+2 by omega]
  · simp [b,p,w,write,show a+1≠23 by omega]
  intro i h₁ h₂ h₃ h₄
  simp [b,p,w,v,t,u,write,h₁,h₂,h₃,h₄]

def attach:Plot:=clear 22 ⋈ₛ install 19 12 ⋈ₛ inc 22 ⋈ₛ inc 14 ⋈ₛ install 20 13

structure Fresh (s t:Slots) (a d j k z:Nat):Prop where
  rowPtr:t j=a
  colPtr:t k=d
  rowSide:t (a+1)=0
  colSide:t (d+1)=1
  rowSlot:t (a+2)=z
  colSlot:t (d+2)=z+1
  frame:∀i,i≠14→i≠22→i≠23→i≠j→i≠k→i≠a+1→i≠a+2→i≠d+1→i≠d+2→t i=s i

theorem attachRun (row:s 19=a) (col:s 20=d) (keyR:s 12=j) (keyC:s 13=k)
    (top:s 14=z) (lo:26<a) (next:a+2<d) (jr:d+2<j) (kc:d+2<k) (ne:j≠k):
    ∃t,Paint attach s t 15 ∧ Fresh s t a d j k z:=by
  let u:=write s 22 0
  have set:Paint (clear 22) s u 1:=.act _ _
  obtain ⟨v,one,p₁,q₁,r₁,f⟩:=installRun (s:=u) (j:=12) keyR (by omega) (r:=19)
    (by decide) row lo (by omega) (x:=0) rfl top
  have n:v 22=0:=f _ (by decide) (by omega) (by omega) (by omega)
  have m:v 14=z:=(f _ (by decide) (by omega) (by omega) (by omega)).trans top
  let w:=write v 22 1
  let y:=write w 14 (z+1)
  have bump:Paint (inc 22) v w 1:=by
    change Paint (inc 22) v (write v 22 (0+1)) 1
    rw [←n];exact .act _ _
  have step:Paint (inc 14) w y 1:=by unfold y;rw [←m];exact .act _ _
  have z₁:y 20=d:=(f _ (by decide) (by omega) (by omega) (by omega)).trans col
  have z₂:y 13=k:=(f _ (by decide) (by omega) (by omega) (by omega)).trans keyC
  obtain ⟨t,two,p₂,q₂,r₂,g⟩:=installRun z₂ (by omega) (by decide) z₁ (by omega) kc
    (x:=1) rfl (z:=z+1) rfl
  refine ⟨t,set.join (one.join (bump.join (step.join two))),?_,p₂,?_,q₂,?_,r₂,?_⟩
  · rw [g _ (by omega) ne (by omega) (by omega)]
    simp [y,w,write,show j≠14 by omega,show j≠22 by omega,p₁]
  · rw [g _ (by omega) (by omega) (by omega) (by omega)]
    simp [y,w,write,show a+1≠14 by omega,show a+1≠22 by omega,q₁]
  · rw [g _ (by omega) (by omega) (by omega) (by omega)]
    simp [y,w,write,show a+2≠14 by omega,show a+2≠22 by omega,r₁]
  intro i a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉
  rw [g _ a₃ a₅ a₈ a₉]
  simp [y,w,u,write,a₁,a₂,f i a₃ a₄ a₆ a₇]

#print axioms eraseBothRun
#print axioms attachRun
end WordAudit.Foreign.Weave.Refresh
