import WordGrowDeckEnd
namespace WordAudit.Foreign.Weave.Decking
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index Lines)
open WordOrbit.Address (axes)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open FieldCPU.Repair.Reseat (At)
open StencilPort (header)
open StencilRelink (Buffer)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8300
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x:Sheet F P} {pc top b f k h D N n B g:Nat}
  {σ τ υ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X:RollCode.Tape F} {name:Nat→Nat} {xs:List Nat} {c:Plot} {s:Slots}
variable {T:TensorBlocks.Table} {G:Ctrl F P} {S:FiveStore.Store F} {w:Nat}

theorem prime (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:At pc (primeAt (header T) pc) prog) (sm:Small b (pc+1176)) (start:σ.pc.val=pc)
    (auth:Ready sc u x) (even:u.m%2=0) (model:WordOrbit.Address.Fits x name top)
    (lim:top≤N) (len:(axes x).length≤6*grand u)
    (dir:Pane.Directory b B D N X x.line name)
    (st:Clock.Bind.Primed C G T D N u X n k σ)
    (buf:Buffer T S N w D X)
    (atlas:Atlas σ D N (grand u)) (low:40<header T) (high:header T≤D)
    (evidence:Low32.Flat.Switch.Evidence H.main k (name (Notify.entry x k)))
    (short:name (Notify.entry x k)<N) (room:Small b (n+primeFee N)):
    ∃τ J j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) j ∧ j≤primeFee N ∧
      τ.pc.val=pc+1176 ∧ Exact.Pane.Setup τ (header T) D N (grand u) k name (axes x) ∧
      Capped (index τ) (n+primeFee N) ∧ Clock.Bind.Saved (index σ) (index τ) ∧
      index τ 16=name (Notify.entry x k) ∧ index τ 19=N ∧ index τ 25=D+60*N ∧
      (∀i,Small b i→wide D N i→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out ∧ J.main=H.main ∧ J.aux=H.aux:=by
  have thin:=atlas.small
  have positive:=atlas.okay
  have size:N≤n:=by
    have si:Small b 1:=atlas.room.down (by omega)
    have dim:=st.shown.low _ si
    rw [st.shown.keep _ si (.inl (by decide)),buf.live.factors.dim] at dim
    exact dim
  have h:Small b (header T+5):=atlas.room.down (by omega)
  have ptr:index σ (header T+5)+N=D:=by
    rw [st.shown.keep _ h (by unfold FieldCPU.Arena.pinned;omega),←buf.ptr]
  have within:Small b (D+64*N):=room.down (by
    have:=st.shown.low _ h
    unfold primeFee;omega)
  have small:Small b 66:=within.down (by omega)
  obtain ⟨f,g,d,c⟩:=primeSites site sm
  obtain ⟨η,J,m,p₁,e₁,fix,entry,main,aux,fee₁⟩:=
    Low32.Flat.Switch.load (C:=C) (I:=I) f st.parent small evidence start
  have cap₀:Capped (index η) n:=by
    apply shifted
    intro i si
    by_cases eq:i=16
    · subst i;omega
    rw [fix.untouched i si eq];exact st.shown.low _ si
  obtain ⟨v,paid,_,saved,rest⟩:=Clock.Bind.prep (index η)
  obtain ⟨θ,j,p₂,fee₂,e₂,eq₂,data₂,out₂⟩:=realize (C:=C) (I:=I) (H:=J) paid g
    (small.down (by decide)) e₁ cap₀ (room.down (by unfold primeFee;omega))
  have cap₁:=capAfter paid cap₀ eq₂
  have eq (i:Nat) (si:Small b i) (ne:i≠2) (far:i<35 ∨ 40<i):index θ i=index η i:=
    (eq₂ _ si).trans (rest _ ne far)
  have keep (i:Nat) (si:Small b i) (ok:i≤1 ∨ i=14 ∨ 40<i):index θ i=index σ i:=
    (eq i si (by omega) (by omega)).trans (fix.untouched i si (by omega))
  have resident:Atlas θ D N (grand u):=covered atlas (by omega)
    (fun i si ok=>keep _ si (by unfold wide at ok;omega))
  have on:OnHeader θ X D N:=by
    intro i a b;exact (keep i (within.down (by omega)) (by omega)).trans (st.live _ a b)
  have num:index θ 1=N:=by
    have si:=small.down (show 1≤66 by decide)
    rw [keep 1 si (by omega),st.shown.keep _ si (.inl (by decide)),buf.live.factors.dim]
  have width:index θ (header T)=N:=by
    have si:Small b (header T):=h.down (by omega)
    rw [keep _ si (by omega),st.shown.keep _ si (by unfold FieldCPU.Arena.pinned;omega),buf.live.dim]
  have right:index θ (header T+5)+N=D:=by rw [keep _ h (by omega),ptr]
  have preserved (i:Nat) (lo:40<i) (hi:i≤D+64*N):index θ i=index σ i:=
    keep i (within.down hi) (by omega)
  have room₁:Small b (n+7+cost N+1):=room.down (by unfold primeFee cost;omega)
  obtain ⟨ζ,l,p₃,fee₃,e₃,setup,cap₂,r₃,data₃,out₃,pt⟩:=
    point (C:=C) (I:=I) (H:=J) auth even model lim len dir on resident (by omega) high
      right width num ((keep 14 (small.down (by decide)) (by omega)).trans st.parent)
      ((preserved _ (by omega) (by omega)).trans st.known)
      ((preserved _ (by omega) (by omega)).trans st.dims) d e₂ cap₁ (room₁.down (by omega))
  obtain ⟨τ,q,p₄,fee₄,e₄,ready,cap₃,dim,slot,r₄,data₄,out₄⟩:=
    closing (C:=C) (I:=I) (H:=J) setup pt low high within cap₂ room₁ c e₃
  have keep₀ (i:Nat) (si:Small b i) (ok:fixed i) (off:i<D+60*N∨D+61*N≤i):
      index τ i=index θ i:=
    (r₄ i si (by unfold fixed at ok;omega)).trans (r₃ i si ok off)
  refine ⟨τ,J,_,((p₁.append p₂).append p₃).append p₄,?_,e₄,ready,?_,?_,?_,dim,slot,?_,
    data₄.trans (data₃.trans (data₂.trans fix.data)),out₄.trans (out₃.trans (out₂.trans fix.out)),main,aux⟩
  · unfold cost at fee₃;unfold primeFee;omega
  · exact fun i=>Nat.le_trans (cap₃ i) (by unfold cost primeFee;omega)
  · intro i hi
    have r:=Clock.Bind.range hi
    have si:Small b (Clock.Bind.slot i):=small.down (by omega)
    rw [keep₀ _ si (by unfold fixed;omega) (by omega),eq₂ _ si,saved _ hi,fix.untouched _ _ _]
    · unfold Clock.Bind.low at hi;exact small.down (by omega)
    · unfold Clock.Bind.low at hi;omega
  · have si:=small.down (show 16≤66 by decide)
    rw [keep₀ 16 si (by unfold fixed;decide) (by omega),eq 16 si (by decide) (by omega),entry]
  intro i si ok
  exact (keep₀ i si (by unfold wide at ok;unfold fixed;omega) ok.2).trans
    (keep i si (by unfold wide at ok;omega))

#print axioms prime
end WordAudit.Foreign.Weave.Decking
