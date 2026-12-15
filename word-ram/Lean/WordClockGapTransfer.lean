import WordClockGapSwitch
namespace WordAudit.Clock.Agenda.Gap
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


namespace Switch
variable {forward:Bool} {p q:Nat}
structure Transfer (s t:Slots) (p q a N:Nat) (forward:Bool):Prop where
  write:∀i<N,t (p+2*i)=q+step forward*i
  rest:forward=true→∀i<N,t (q+step forward*i)=a+i
  frame:∀j,kept j→(∀i<N,j≠p+2*i)→(forward=true→∀i<N,j≠q+step forward*i)→t j=s j

theorem sweep (N:Nat) (lo:31<p) (hi:31<q)
    (sep:∀i<N,∀j<N,p+2*i≠q+step forward*j)
    (left:s 22=p) (limit:s 23=p+2*N) (right:s 24=q) (tag:s 25=a):
    ∃t,Paint (script forward) s t (12*N+1) ∧ Transfer s t p q a N forward:=by
  induction N generalizing s p q a with
  | zero=>
    exact ⟨s,⟨_,.done (by omega),by omega⟩,by constructor<;>simp⟩
  | succ N ih=>
    have pos:0<step forward:=by cases forward<;>decide
    obtain ⟨v,draw,ptr,adv,inc,w,r,f⟩:=unit s forward (by omega) (by omega)
      (by simpa [left,right] using sep 0 (by omega) 0 (by omega))
    rw [left,right] at f w
    rw [right,tag] at r
    obtain ⟨t,d,g⟩:=ih (s:=v) (p:=p+2) (q:=q+step forward) (a:=a+1)
      (by omega) (by omega)
      (by
        intro i mi j mj
        have ne:=sep (i+1) (by omega) (j+1) (by omega)
        rw [Nat.mul_succ,Nat.mul_succ] at ne
        omega)
      (by omega) (by rw [f 23 ⟨by decide,by decide,by decide⟩ (by omega) (by omega)];omega)
      (by rw [adv,right]) (by omega)
    refine ⟨t,(Paint.more (i:=22) (j:=23) (by omega) (show Paint (action₀ forward) s v 10 from
      ⟨10,draw,by omega⟩) d).le (by omega),?_,?_,?_⟩
    · intro i mi
      cases i with
      | zero=>
        simp
        rw [g.frame p ⟨by omega,by omega,by omega⟩ (by intros;omega)
          (fun _ j mj=>by
            have tail:=sep 0 (by omega) (j+1) (by omega)
            rw [Nat.mul_zero,Nat.mul_succ] at tail
            omega),w]
      | succ i=>
        have h:=g.write i (by omega)
        rw [Nat.mul_succ,Nat.mul_succ]
        rw [show p+(2*i+2)=p+2+2*i by omega,h];omega
    · intro on i mi
      cases i with
      | zero=>
        simp
        rw [g.frame q ⟨by omega,by omega,by omega⟩
          (fun i mi=>by
            have:=sep (i+1) (by omega) 0 (by omega)
            rw [Nat.mul_succ,Nat.mul_zero] at this
            omega) (by intros;omega),r on]
      | succ i=>
        have h:=g.rest on i (by omega)
        rw [Nat.mul_succ]
        rw [show q+(step forward*i+step forward)=q+step forward+step forward*i by omega,h];omega
    intro j keep a b
    rw [g.frame _ keep (fun i mi=>by have:=a (i+1) (by omega);omega)
      (fun on i mi=>by have:=b on (i+1) (by omega);rw [Nat.mul_succ] at this;omega)]
    exact f j keep (by simpa using a 0 (by omega)) (fun on=>by simpa using b on 0 (by omega))
#print axioms sweep
end Switch
end WordAudit.Clock.Agenda.Gap
