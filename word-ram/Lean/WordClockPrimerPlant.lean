import WordClockPrimerWarm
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


def fresh (h:Nat):=pre h ⋈ₛ placement
theorem plant (L:Lines b pc (emit (fresh h) pc) prog) (here:σ.pc.val=pc)
    (lo:26<h) (start:index σ (h+5)+N=D) (size:index σ h=N)
    (low:26<D+63*N) (first:index σ (D+63*N)=z) (last:index σ (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (pos:0<g) (smallg:32*g≤N)
    (cap:Small b (h+5)) (bound:Capped (index σ) n) (sm:Small b (n+(632*N+480))):
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤632*N+480 ∧
      τ.pc.val=pc+width (fresh h) ∧ 
      Begin (index τ) (mark D N g) (Shelf.cells D N) (Shelf.links D N g) 
        (lbuf D N g) (rbuf D N g) (height g) ∧
      (∀i,Small b i → safe i → index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨v,a,k,l,r,q⟩:=before lo start size low first last small eqg pos smallg
  obtain ⟨w,b₁,j,_,f⟩:=place v k l r pos smallg
  have lim:peak (fresh h)≤h+5:=by
    have up:=upper h lo
    change max (peak (pre h)) (peak placement) ≤ h+5
    change max (peak (pre h)) (max (peak placement) (max (peak orientation) (max (peak finish) (peak sockets)))) ≤ h+5 at up
    omega
  obtain ⟨τ,c,path,pay,done,eq,data,out⟩:=realize (C:=C) (I:=I) (H:=H) (a.join b₁)
    L (cap.down lim) here bound (sm.down (by omega))
  have reg(i:Nat)(r:i≤26):index τ i=w i:=eq _ (cap.down (by omega))
  exact ⟨τ,c,path,by omega,done,
    ⟨(reg _ (by decide)).trans j.cut,(reg _ (by decide)).trans j.jobs,
     (reg _ (by decide)).trans j.top,(reg _ (by decide)).trans j.left,
     (reg _ (by decide)).trans j.right,(reg _ (by decide)).trans j.stop⟩,
    fun i si u=>(eq _ si).trans ((f i (.inl u)).trans (q.keep _ u)),data,out⟩
#print axioms plant
end WordAudit.Clock.Agenda.Primer
