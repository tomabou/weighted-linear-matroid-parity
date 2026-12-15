import WordAuditPaper
import WordAuditStroke
namespace WordRAM.FieldCPU.Repair.Reseat.LabelMap
open Ordinary Native Probe WordAudit.Foreign.Weave ParityCode
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j n z :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b}
    {s t y:Slots}

def saveCell:= Plot.op (.mov (.ptr 11) (.ptr 10)) ⋈ₛ emitAt 10 13 ⋈ₛ inc 10 ⋈ₛ inc 11 ⋈ₛ inc 13 ⋈ₛ inc 13
def restoreCell:= Plot.op (.mov (.ptr 10) (.ptr 11)) ⋈ₛ inc 10 ⋈ₛ inc 11
def saveLoop:= Plot.loop 10 26 saveCell
def restoreLoop:= Plot.loop 10 26 restoreCell
def save:= (copy 10 24 ⋈ₛ copy 11 25) ⋈ₛ saveLoop
def restore:= (copy 10 24 ⋈ₛ copy 11 25) ⋈ₛ restoreLoop
def fixed (i:Nat):Prop:=i≠10 ∧ i≠11 ∧ i≠13

theorem once (a:26<s 10) (e:s 10<s 11):
    ∃t,Paint saveCell s t 6 ∧ t 10=s 10+1 ∧ t 11=s 11+1 ∧ t 13=s 13+2 ∧
      t (s 10)=s 13 ∧ t (s 11)=s (s 10) ∧
      ∀i,fixed i→i≠s 10→i≠s 11→t i=s i:=by
  let v:=write s (s 11) (s (s 10))
  let w:=write v (s 10) (s 13)
  let a₀:=write w 10 (w 10+1)
  let b₀:=write a₀ 11 (a₀ 11+1)
  let c₀:=write b₀ 13 (b₀ 13+1)
  let t:=write c₀ 13 (c₀ 13+1)
  have fst:Paint (.op (.mov (.ptr 11) (.ptr 10))) s v 1:=.act _ _
  have snd:Paint (emitAt 10 13) v w 1:=by
    have l:v 10=s 10:=by simp [v,write,show 10≠s 11 by omega]
    have r:v 13=s 13:=by simp [v,write,show 13≠s 11 by omega]
    unfold w;rw [←l,←r];exact .act _ _
  have h₀:Paint (inc 10) w a₀ 1:=.act _ _
  have h₁:Paint (inc 11) a₀ b₀ 1:=.act _ _
  have h₂:Paint (inc 13) b₀ c₀ 1:=.act _ _
  have h₃:Paint (inc 13) c₀ t 1:=.act _ _
  refine ⟨t,fst.join (snd.join (h₀.join (h₁.join (h₂.join h₃)))),?_,?_,?_,?_,?_,?_⟩
  all_goals simp [t,c₀,b₀,a₀,w,v,write,fixed] <;> grind

theorem back (a:26<s 10):
    ∃t,Paint restoreCell s t 3 ∧ t 10=s 10+1 ∧ t 11=s 11+1 ∧ t (s 10)=s (s 11) ∧
      ∀i,fixed i→i≠s 10→t i=s i:=by
  let v:=write s (s 10) (s (s 11))
  let w:=write v 10 (v 10+1)
  let t:=write w 11 (w 11+1)
  have a₀:Paint (.op (.mov (.ptr 10) (.ptr 11))) s v 1:=.act _ _
  have b₀:Paint (inc 10) v w 1:=.act _ _
  have c₀:Paint (inc 11) w t 1:=.act _ _
  refine ⟨t,a₀.join (b₀.join c₀),?_,?_,?_,?_⟩
  all_goals simp [t,w,v,write,fixed] <;> grind

theorem saved (a:26<p) (e:p+n≤q) (left:s 10=p) (right:s 11=q) (src:s 13=d) (last:s 26=p+n):
    ∃t,Paint saveLoop s t (8*n+1) ∧ (∀i<n,t (p+i)=d+2*i ∧ t (q+i)=s (p+i)) ∧
      ∀i,fixed i→(i<p ∨ p+n≤i)→(i<q ∨ q+n≤i)→t i=s i:=by
  induction n generalizing p q d s with
  | zero=>exact ⟨s,⟨1,.done (by omega),by omega⟩,by simp,fun _ _ _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨y,Z,v,w,b,l,r,stay⟩:=once (s:=s) (by omega) (by omega)
    rw [left,src] at l
    rw [left,right] at r stay
    obtain ⟨t,T,c,k⟩:=ih (p:=p+1) (q:=q+1) (d:=d+2) (s:=y)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [stay 26 (by unfold fixed;decide) (by omega) (by omega),last];omega)
    refine ⟨t,(Paint.more (i:=10) (j:=26) (by omega) Z T).le (by omega),?_,?_⟩
    · intro i h
      cases i with
      | zero=>
        simp only [Nat.add_zero,Nat.mul_zero]
        rw [k p (by unfold fixed;omega) (by omega) (by omega),
          k q (by unfold fixed;omega) (by omega) (by omega),l,r];exact ⟨rfl,rfl⟩
      | succ i=>
        obtain ⟨u,m⟩:=c i (by omega)
        rw [show p+(i+1)=p+1+i by omega,show q+(i+1)=q+1+i by omega,u,m,
          stay _ (by unfold fixed;omega) (by omega) (by omega)]
        exact ⟨by omega,rfl⟩
    intro i f l r
    exact (k i f (by omega) (by omega)).trans (stay i f (by omega) (by omega))

theorem restored (a:26<p) (e:p+n≤q) (left:s 10=p) (right:s 11=q) (last:s 26=p+n):
    ∃t,Paint restoreLoop s t (5*n+1) ∧ (∀i<n,t (p+i)=s (q+i)) ∧
      ∀i,fixed i→(i<p ∨ p+n≤i)→t i=s i:=by
  induction n generalizing p q s with
  | zero=>exact ⟨s,⟨1,.done (by omega),by omega⟩,by simp,fun _ _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨y,Z,v,w,l,stay⟩:=back (s:=s) (by omega)
    rw [left,right] at l
    rw [left] at stay
    obtain ⟨t,T,c,k⟩:=ih (p:=p+1) (q:=q+1) (s:=y)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [stay 26 (by unfold fixed;decide) (by omega),last];omega)
    refine ⟨t,(Paint.more (i:=10) (j:=26) (by omega) Z T).le (by omega),?_,?_⟩
    · intro i h
      cases i with
      | zero=>
        simp only [Nat.add_zero]
        exact (k p (by unfold fixed;omega) (by omega)).trans l
      | succ i=>
        rw [show p+(i+1)=p+1+i by omega,show q+(i+1)=q+1+i by omega,c i (by omega)]
        exact stay _ (by unfold fixed;omega) (by omega)
    intro i f l
    exact (k i f (by omega)).trans (stay i f (by omega))

#print axioms saved
#print axioms restored
end WordRAM.FieldCPU.Repair.Reseat.LabelMap
