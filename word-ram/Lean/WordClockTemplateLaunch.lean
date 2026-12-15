import WordClockTemplateStart
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


theorem launch (L:Lines b pc (emit blank pc) prog) (here:σ.pc.val=pc)
    (addr:index σ 17=D+11*N) (count:index σ 18=k) (size:index σ 19=N)
    (zero₀:index σ 2=0) (pos:0<k) (up:k≤N) (lo:34<D+11*N)
    (bound:Capped (index σ) n) (room:Small b (n+price N))
    (cap:Small b (D+39*N+cells k+3)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤price N ∧
      τ.pc.val=pc+width blank ∧ Assigned (index τ) D N k ∧
      (∀i,Small b i → preserved i → (i<D+39*N+cells k ∨ D+39*N+cells k+4≤i) →
          index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨t,v,g,a⟩:=draw (index σ) addr count size zero₀ pos up lo
  have small:Small b 34:=cap.down (by omega)
  have ceil:peak blank≤34:=by decide
  obtain ⟨τ,j,u,d,y,eq,e,x⟩:=realize (C:=C) (I:=I) (H:=H) v L (small.down ceil) here bound room
  have h (i:Nat) (hi:i≤34):index τ i=t i:=eq _ (small.down hi)
  exact ⟨τ,j,u,d,y,⟨(h _ (by decide)).trans g.cell,(h _ (by decide)).trans g.row,
    (h _ (by decide)).trans g.latch,(h _ (by decide)).trans g.done,(h _ (by decide)).trans g.start,
    ⟨(h _ (by decide)).trans g.ptr.pos,(h _ (by decide)).trans g.ptr.rank,
      (h _ (by decide)).trans g.ptr.even⟩,(h _ (by decide)).trans g.two,g.packet.lift cap eq⟩,
    fun i si l y=>(eq _ si).trans (a _ l y),e,x⟩

theorem landAt (L:Lines b pc (emit (copy 8 34) pc) prog) (here:σ.pc.val=pc)
    (sm:Small b 34) (bound:Capped (index σ) n) (room:Small b (n+1)):
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ τ.pc.val=pc+1 ∧
      index τ 8=index σ 34 ∧
      (∀i,Small b i → i≠8 → index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  have ev:=Draw.op (index σ) (.mov (.reg 8) (.reg 34))
  have g:=ev.compile (C:=C) (I:=I) (H:=H) (σ:=σ) L (sm.down (by decide)) bound room
  unfold Printed at g;rw [reset here] at g
  have cap:=L.cap;rw [span] at cap
  refine ⟨_,g,pc_val cap,?_,?_,rfl,rfl⟩
  · exact index_at (sm.down (by decide)) (room.down (ev.boundary bound 8))
  intro i si ni
  rw [index_at si (room.down (ev.boundary bound i))]
  simp [action,Foreign.Weave.target,port,write,ni]
#print axioms launch
#print axioms landAt
end WordAudit.Clock.Template
