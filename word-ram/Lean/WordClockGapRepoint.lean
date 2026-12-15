import WordClockGapTransfer
import WordClockGapArray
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
def Guard (σ τ:State b f) (D N:Nat) (forward:Bool):Prop:=
  τ.data=σ.data ∧ τ.out=σ.out ∧
  ∀j,Small b j→kept j→(∀i<N,j≠D+57*N+2*i)→(forward=true→∀i<N,j≠D+96*N+5*i)→index τ j=index σ j

theorem load (L:Lines b pc (emit (script true) pc) prog)
    (atPc:σ.pc.val=pc) (lo:31<D+57*N) (cap:Small b (D+101*N))
    (a:index σ 22=D+57*N) (b₀:index σ 23=D+59*N)
    (c:index σ 24=D+96*N) (d:index σ 25=p+N)
    (slots:∀i<N,index σ (D+57*N+2*i+1)=p+i)
    (low:Capped (index σ) n) (sm:Small b (n+(12*N+1))):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤12*N+1 ∧ τ.pc.val=pc+12 ∧
      Guard σ τ D N true ∧ Loaded τ D N p:=by
  obtain ⟨t,draw,out⟩:=sweep (forward:=true) N lo (show 31<D+96*N by omega)
    (by change ∀i<N,∀j<N,D+57*N+2*i≠D+96*N+5*j;intros;omega)
    a (by omega) c d
  obtain ⟨τ,q,r,cost,pos,eq,data,out'⟩:=realize (C:=C) (I:=I) (H:=H) draw L
    (cap.down (Nat.le_trans (show peak (script true)≤31 by decide) (by omega))) atPc low sm
  have g:Guard σ τ D N true:=⟨data,out',fun j sj off o h=>(eq _ sj).trans (out.frame _ off o h)⟩
  refine ⟨τ,q,r,cost,pos,g,lo,fun i mi=>(eq _ (cap.down (by omega))).trans (out.write i mi),?_,
    fun i mi=>(eq _ (cap.down (by omega))).trans (out.rest rfl i mi)⟩
  intro i mi
  rw [g.2.2 _ (cap.down (by omega)) (by unfold kept;omega) (by intros;omega) (by intros;omega)]
  exact slots i mi

theorem unload (L:Lines b pc (emit (script false) pc) prog)
    (atPc:σ.pc.val=pc) (lo:31<D+11*N) (cap:Small b (D+60*N))
    (a:index σ 22=D+57*N) (b₀:index σ 23=D+59*N)
    (c:index σ 24=D+11*N)
    (low:Capped (index σ) n) (sm:Small b (n+(12*N+1))):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤12*N+1 ∧ τ.pc.val=pc+12 ∧
      Guard σ τ D N false ∧ ∀i<N,index τ (D+57*N+2*i)=D+11*N+3*i:=by
  obtain ⟨t,draw,out⟩:=sweep (forward:=false) N (show 31<D+57*N by omega) lo
    (by change ∀i<N,∀j<N,D+57*N+2*i≠D+11*N+3*j;intros;omega)
    a (by omega) c rfl
  obtain ⟨τ,q,r,cost,pos,eq,data,out'⟩:=realize (C:=C) (I:=I) (H:=H) draw L
    (cap.down (Nat.le_trans (show peak (script false)≤31 by decide) (by omega))) atPc low sm
  exact ⟨τ,q,r,cost,pos,⟨data,out',fun j sj off o h=>(eq _ sj).trans (out.frame _ off o (by simp))⟩,
    fun i mi=>(eq _ (cap.down (by omega))).trans (out.write i mi)⟩

#print axioms load
#print axioms unload
end Switch
end WordAudit.Clock.Agenda.Gap
