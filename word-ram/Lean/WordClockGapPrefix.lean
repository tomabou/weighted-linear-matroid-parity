import WordClockGapPull
import WordClockGapArray
import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Agenda.Gap.Pull
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {stop tag color base amount low high:Nat}
def branch (_pc stop:Nat):List Code:=[.ordinary (.le (.reg 13) (.reg 24) stop)]
def prefixCode (lane:Bool) (pc stop:Nat):List Code:= emit block pc ++ (branch pc stop ++ emit (tape lane) (pc+6))
def intact (i:Nat):Prop:=keeps i ∧ protects i

structure ReadyAt (s:Slots) (lane:Bool) (tag color base amount low high:Nat):Prop where
  hgt:26<base
  two:s 24=2
  aux:26<s 23
  baseEq:s (s 22)=base
  role:s (base+1)=tag
  colorEq:s base=color
  live:2<tag→ 26<s (base+2) ∧ 26<s (s 23) ∧
    (if lane then s (s (base+2)+1) else s (s (s 23)))=amount ∧
    dest s lane false=low ∧ dest s lane true=high

theorem run
    (L:Lines b pc (prefixCode lane pc stop) prog) (atPc:σ.pc.val=pc) (exit:Small b stop)
    (r:ReadyAt (index σ) lane tag color base amount low high)
    (bound:Capped (index σ) n) (sm:Small b (n+16)) (slots:Small b 26):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤17 ∧
      τ.pc.val=(if tag≤2 then stop else pc+17) ∧
      (2<tag→index τ 14=base ∧ index τ 5=color ∧ index τ 11=amount ∧
        index τ 6=low ∧ index τ 4=high) ∧
      (∀j,Small b j→intact j→index τ j=index σ j) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  have cap:=L.cap
  rw [prefixCode,List.length_append,List.length_append,span,span,
    show width block=5 by rfl,show width (tape lane)=11 by cases lane<;>decide,
    show (branch pc stop).length=1 by rfl] at cap
  rw [prefixCode] at L
  obtain ⟨l,B⟩:=Foreign.Notify.segments L
  rw [span,show width block=5 by rfl] at B
  obtain ⟨l',l''⟩:=Foreign.Notify.segments B
  obtain ⟨v,d,a,b',tag',frame⟩:=front (index σ) (by rw [r.baseEq];exact r.hgt)
  have begin₀:=d.compile (C:=C) (I:=I) (σ:=σ) (H:=H) l
    (slots.down (by decide)) bound (sm.down (by omega))
  unfold Printed at begin₀
  rw [reset atPc] at begin₀
  have safe:=d.boundary bound
  have leap:=select (C:=C) (I:=I) (σ:=σ) (H:=H) l' (slots.down (by decide)) safe (sm.down (by omega))
  rw [tag',r.baseEq,r.role,frame 24 (by unfold keeps;decide),r.two] at leap
  by_cases no:tag≤2
  · rw [ite_eq_left no] at leap
    exact ⟨_,_,begin₀.append leap,by omega,(pc_val exit).trans (ite_eq_left no).symm,
      by omega,fun j sj h=>(index_at sj (sm.down (Nat.le_trans (safe j) (by omega)))).trans (frame j h.1),rfl,rfl⟩
  rw [ite_eq_right no] at leap
  have yes:2<tag:=by omega
  obtain ⟨tagLo,priceLo,weight,lt,ht⟩:=r.live yes
  rw [r.baseEq] at a b'
  rw [r.colorEq] at b'
  have f (i:Nat) (h:26<i):v i=index σ i:=frame i (by unfold keeps;omega)
  have key:v (v 23)=index σ (index σ 23):=by
    rw [frame 23 (by unfold keeps;decide)]
    exact f _ r.aux
  obtain ⟨t,d',p',g,h,fr⟩:=fetch v lane (by rw [a];exact r.hgt)
    (by rw [a,f _ (by have:=r.hgt;omega)];exact tagLo) (by rw [key];exact priceLo)
  have issue:=(begin₀.append leap).append (d'.compile l'' (slots.down (by cases lane<;>decide)) safe sm)
  rw [show width (tape lane)=11 by cases lane<;>decide] at issue
  have price:priceAt v lane=amount:=by
    rw [priceAt,key,a,f (base+2) (by have:=r.hgt;omega),
      f (index σ (base+2)+1) (by omega),f (index σ (index σ 23)) priceLo]
    exact weight
  have terms (up:Bool):dest v lane up=dest (index σ) lane up:=by
    unfold dest
    rw [key,f _ (by omega)]
  have cap' :=d'.boundary safe
  have out (i:Nat) (z:i≤26):index (view σ t (pc+5+1+11)) i=t i:=index_at (slots.down z) (sm.down (cap' i))
  refine ⟨_,_,issue,by omega,(pc_val cap).trans (ite_eq_right no).symm,?_,?_,rfl,rfl⟩
  · intro _
    rw [out 14 (by decide),out 5 (by decide),out 11 (by decide),out 6 (by decide),out 4 (by decide)]
    exact ⟨(fr 14 (by unfold protects;decide)).trans a,(fr 5 (by unfold protects;decide)).trans b',
      p'.trans price,g.trans ((terms false).trans lt),h.trans ((terms true).trans ht)⟩
  exact fun j sj f=> (index_at sj (sm.down (cap' j))).trans ((fr j f.2).trans (frame j f.1))

#print axioms run
end WordAudit.Clock.Agenda.Gap.Pull
