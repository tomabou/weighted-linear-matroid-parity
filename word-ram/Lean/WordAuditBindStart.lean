import WordGiftShift
import WordAuditBindSlots
import WordFieldDeckRestore
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open Agenda (shift)
open Agenda.Selector (headerAt load plus)
def start (h:Nat):=lower ⋈ₛ headerAt h ⋈ₛ load 18 17 46 ⋈ₛ load 21 17 48
def tariff (N:Nat):=227*N+39
def pinned (i:Nat):=i≠2 ∧ (i<17 ∨ 26<i) ∧ (i<35 ∨ 40<i)

variable {h:Nat}
theorem startHeight (wide:40<h):peak (start h)≤h+5:=by
  have a:peak lower=40:=by decide
  have b:=Agenda.Selector.ceiling (h:=h) (by omega)
  have c:peak (load 18 17 46)=22:=by decide
  have d:peak (load 21 17 48)=22:=by decide
  change max (peak lower) (max (peak (headerAt h)) (max
      (peak (load 18 17 46)) (peak (load 21 17 48)))) ≤ h+5
  omega

structure Entry (s t:Slots) (D N:Nat):Prop where
  saved:Saved s t
  zero:t 2=0
  first:t 17=D+11*N
  second:t 18=D+57*N
  num:t 19=N
  bias:t 20=Agenda.shift D N
  spare:t 21=D+59*N
  frame:∀i,pinned i→t i=s i

theorem plan (s:Slots) (wide:40<h) (ptr:s (h+5)+N=D) (num:s 1=N):
    ∃t,Paint (start h) s t (tariff N) ∧ Entry s t D N:=by
  obtain ⟨u,p,k,m,r⟩:=prep s
  obtain ⟨v,a,f,z,b,g⟩:=Agenda.Selector.draw (h:=h) (s:=u) (N:=N) (D:=D)
    (by omega) (by rw [r _ (by omega) (by omega),ptr]) ((r _ (by decide) (by decide)).trans num)
  obtain ⟨w,c,l,same⟩:=plus v 18 17 46 (by decide) (by decide)
  obtain ⟨t,d,e,fix⟩:=plus w 21 17 48 (by decide) (by decide)
  have w₁:w 19=N:=(same _ (by decide) (by decide)).trans z
  have w₂:w 17=D+11*N:=(same _ (by decide) (by decide)).trans f
  rw [z] at c
  rw [w₁] at d
  rw [f,z] at l
  rw [w₁,w₂] at e
  have ff (i:Nat) (off:i<17 ∨ 26<i):t i=u i:=
    (fix _ (by omega) (by omega)).trans ((same _ (by omega) (by omega)).trans
      (g i (by unfold Agenda.Selector.safe Agenda.Selector.outside;omega)))
  refine ⟨t,(p.join (a.join (c.join d))).le (by unfold tariff Agenda.Selector.warm;omega),
    ?_,(ff _ (by decide)).trans k,(fix _ (by decide) (by decide)).trans w₂,?_,
    (fix _ (by decide) (by decide)).trans w₁,?_,by omega,?_⟩
  · intro i q;have:=range q;exact (ff _ (by omega)).trans (m _ q)
  · rw [fix _ (by decide) (by decide)];omega
  · rw [fix _ (by decide) (by decide),same _ (by decide) (by decide),b]
  intro i info
  exact (ff _ info.2.1).trans (r i info.1 info.2.2)

#print axioms plan
end WordAudit.Clock.Bind
