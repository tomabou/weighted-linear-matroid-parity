import WordAuditBindSlots
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} {shift:Nat}

theorem extent (g:40<h):peak (finish h)≤h+5:=by
  have m:peak raise=40:=by decide
  have a:peak (copy 19 1)=19:=by decide
  have c:peak (Agenda.Selector.advance 17 12)=22:=by decide
  have e:peak (Agenda.Selector.load 21 17 48)=22:=by decide
  have d:peak (Agenda.Selector.load 17 (h+5) 12)≤h+5:=by
    change max (max 17 (h+5)) (peak (Agenda.Selector.advance 17 12))≤h+5
    omega
  change max (peak raise)
    (max (peak (copy 19 1)) (max (peak (Agenda.Selector.load 17 (h+5) 12))
      (peak (Agenda.Selector.load 21 17 48))))≤h+5
  omega

theorem beginAt (L:Lines b pc (emit lower pc) prog)
    (pos:σ.pc.val=pc) (bound:Capped (index σ) n) (sm:Small b (n+7)) (reg:Small b 40):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤7 ∧ τ.pc.val=pc+7 ∧ index τ 2=0 ∧
      Saved (index σ) (index τ) ∧
      (∀i,Small b i→i≠2→(i<35 ∨ 40<i)→index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨s,g,p,m,w⟩:=prep (index σ)
  obtain ⟨τ,j,ev,pay,v,r,data,out⟩:=realize (C:=C) (I:=I) (H:=H) g L
    (by exact reg.down (by decide)) pos bound sm
  refine ⟨τ,j,ev,pay,v,(r _ (reg.down (by decide))).trans p,?_,fun i si d e=>(r _ si).trans (w i d e),data,out⟩
  intro i l;exact (r _ (reg.down (range l).2)).trans (m i l)

def free (i:Nat):=away i ∧ ¬low i

structure Retired (σ τ δ:State b f) (D N:Nat):Prop where
  first:index τ 17=D+11*N
  size:index τ 19=N
  last:index τ 21=D+59*N
  recover:∀i,low i→index τ i=index δ i
  frame:∀i,Small b i→free i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem tweak (L:Lines b pc (emit (finish h) pc) prog)
    (pos:σ.pc.val=pc) (bound:Capped (index σ) n) (sm:Small b (n+price N)) (reg:Small b (h+5))
    (a:Saved (index δ) (index σ)) (wide:40<h) (base:index σ (h+5)+N=D) (num:index σ 1=N):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤price N ∧
      τ.pc.val=pc+width (finish h) ∧ Retired σ τ δ D N:=by
  obtain ⟨s,g,p,m,w,u,v⟩:=detach a wide base num
  obtain ⟨τ,j,ev,pay,bk,r,data,o⟩:=realize (C:=C) (I:=I) (H:=H) g L (reg.down (extent wide))
    pos bound sm
  refine ⟨τ,j,ev,pay,bk,(r _ (reg.down (by omega))).trans p,
    (r _ (reg.down (by omega))).trans m,(r _ (reg.down (by omega))).trans w,?_,
    fun i si f=>(r _ si).trans (v _ f.1 f.2),data,o⟩
  intro i l;exact (r _ (reg.down (by unfold low at l;omega))).trans (u i l)

#print axioms beginAt
#print axioms tweak
end WordAudit.Clock.Bind
