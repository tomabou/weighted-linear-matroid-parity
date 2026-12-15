import WordClockPrimerReady
namespace WordAudit.Clock.Agenda.Primer
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false


structure Live (σ τ:State b f) (D N g p:Nat):Prop where
  left:index τ 6=index σ 8
  right:index τ 7=index σ 9
  ports:Shelf.Ports τ (Shelf.cells D N) (height g) (lbuf D N g) (rbuf D N g)
  handle:Handle τ D N p (D+53*N) (D+56*N)
  same:∀i,Small b i→safe i ∨ i=20→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem warm (L:Lines b pc (emit (script h) pc) prog) (here:σ.pc.val=pc)
    (lo:26<h) (start:index σ (h+5)+N=D) (size:index σ h=N) (num:index σ 19=N)
    (low:26<D+63*N) (first:index σ (D+63*N)=z) (last:index σ (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (pos:0<g) (smallg:32*g≤N)
    (zero:index σ 2=0) (ptr:index σ 20=p+N) (maxp:p≤52*N)
    (cap:Small b (h+5)) (bound:Capped (index σ) n) (sm:Small b (n+expense N)):
    ∃τ fee, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤expense N ∧
      τ.pc.val=pc+width (script h) ∧ Live σ τ D N g p:=by
  obtain ⟨t,a,r⟩:=arrange lo start size num low first last small eqg pos smallg zero ptr maxp
  obtain ⟨τ,j,ev,pay,exit,eq,data,out⟩:=realize (C:=C) (I:=I) (H:=H) a L
    (cap.down (upper h lo)) here bound sm
  have e (i:Nat) (em:i≤26):index τ i=t i:=eq _ (cap.down (by omega))
  refine ⟨τ,j,ev,pay,exit,(e _ (by decide)).trans r.first,(e _ (by decide)).trans r.last,
    ⟨(e _ (by decide)).trans r.base,(e _ (by decide)).trans r.stop,
     (e _ (by decide)).trans r.zero,(e _ (by decide)).trans r.active,
     (e _ (by decide)).trans r.r,(e _ (by decide)).trans r.rEnd,?_,?_⟩,
    ⟨(e _ (by decide)).trans r.bank,(e _ (by decide)).trans r.line,
     (e _ (by decide)).trans r.aliasStart,(e _ (by decide)).trans r.backup,(e _ (by decide)).trans r.aliasEnd⟩,
    fun i si u=>(eq _ si).trans (r.unchanged _ u),data,out⟩
  · rw [e _ (by decide),e _ (by decide),r.begin]
  rw [e _ (by decide),e _ (by decide),r.edge];rfl

theorem Live.atlas (v:Live σ τ D N g p) (a:Shelf.Atlas σ D N g):Shelf.Atlas τ D N g:=by
  have y:=Shelf.layout (D₀:=D) a.okay a.small
  have q:=Shelf.small g a.okay
  unfold rbuf lbuf mark at y
  have:=a.small;have:=a.okay
  apply a.keep
  intro i l u
  unfold Shelf.cells at l
  exact v.same i (a.room.down (by omega)) (.inl (by unfold safe;omega))
#print axioms warm
end WordAudit.Clock.Agenda.Primer
