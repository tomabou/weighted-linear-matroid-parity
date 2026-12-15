import WordGrowDeckBroad
import WordAuditBindReal
namespace WordAudit.Anchor.Primer
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {ev : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {hh:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}

open WordAudit.Pairs
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordOrbit.Raw (Stable LowBank)
open Chrono
open WordRAM.Ordinary
open Probe (Lines index)
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
variable {N r w top m base K:Nat} {V:Store} {M:Nat→Int} {H Y:File b} {buf:Nat→Nat→Int}




open FieldCPU.Repair.Reseat (At)
open WordBootAuxCPU (atPC)
open FieldCPU.Arena (Low)
open Foreign.Weave (Capped)
open Foreign.Exact.Pane (Setup Held fence)
open Foreign.Exact.Pane.Children (total)
variable {f₀ pc h addr n:Nat} {σ τ:State b f₀} {C:Codec F f₀} {I:InputROM b f₀} {prog:List Code}

open StencilPort (header)
open Foreign.Weave (OnHeader)
open StencilRelink (Buffer)
open Clock.Agenda.Shelf (Atlas)
open FieldCPU.Arena (Shown)
open RollCode (Tape)
variable {B W:Nat} {S:FiveStore.Store F} {T:TensorBlocks.Table} {X:Tape F} {G:Ctrl F P}

theorem issuedFull (C:Codec F f₀) (I:InputROM b f₀)
    (site:At pc (line (header T) pc) prog) (limit:Small b (pc+width (header T))) (start:σ.pc.val=pc)
    (s:Master sc u z x buf k t H name top r w N base m V)
    (track:Tracked u x D) (paid:Debit a D y E ev) (origin:Issued u x ev D E t)
    (key:t.key=some (k,δ)) (count:x.book.cs.length≤N) (len:(axes x).length≤6*grand u)
    (dir:Pane.Directory b B addr N X x.line name) (st:Clock.Bind.Primed C G T addr N u X n k σ)
    (cache:Buffer T S N W addr X) (atlas:Atlas σ addr N (grand u))
    (lo:40<header T) (hd:header T≤addr) (high:addr+64*N≤X.ix (header T+1))
    (floor:∀i,(M i).natAbs≤K) (lit:Address.static (FieldCPU.erase prog)≤n)
    (sz:Small b (n+bill N (grand u) r w t.children.length)):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧ q≤bill N (grand u) r w t.children.length ∧
      τ.pc.val=pc+width (header T) ∧
      Shown C G T N addr X τ (n+bill N (grand u) r w t.children.length) ∧
      OnHeader τ X addr N ∧ Atlas τ addr N (grand u) ∧
      index τ 19=N ∧ index τ 26=addr+60*N ∧ Posted sc u x k t H Y name N m r w K V M ∧
      ∀i,Small b i→addr+63*N ≤ i→i<addr+64*N→index τ i=index σ i:=by
  have thin:=atlas.small
  have gt:=atlas.okay
  obtain ⟨p,_,_,_,endAt⟩:=decode site limit
  have room:Small b (addr+63*N+1):=sz.down (by
    have baseBound:=st.shown.low (header T+5) (atlas.room.down (by omega))
    rw [st.shown.keep _ (atlas.room.down (by omega)) (by unfold FieldCPU.Arena.pinned;omega)] at baseBound
    have:=cache.ptr
    unfold bill;omega)
  have arithmetic:Foreign.Weave.Decking.primeFee N + mid N (grand u) r w t.children.length+7≤
      bill N (grand u) r w t.children.length:=by
    unfold Foreign.Weave.Decking.primeFee mid bill;omega
  obtain ⟨θ,J,j,first,pay,where₁,setup,capped,saved,en,dim,addr₀,kept,data,out,main,aux⟩:=
    Foreign.Weave.Decking.prime C I H p (limit.down (by unfold width;omega)) start
      s.auth s.auth.state.even s.age s.range len dir st cache atlas lo hd s.switch
      (s.input.live _ (Stripe.identities s.real s.same).1) (sz.down (by omega))
  have low:Low θ (n+Foreign.Weave.Decking.primeFee N):=by
    intro i
    have d:=capped i.val
    rw [index,show idx b i.val=i from Fin.ext (idx_eq i.isLt)] at d
    exact d
  have data₀:=s.carry (Y:=J) main aux
  have lit₀:=Nat.le_trans lit (Nat.le_add_right n (Foreign.Weave.Decking.primeFee N))
  obtain ⟨υ,Y,p₀,inside,fee,where₂,held,now,number,posted⟩:=
    middle (C:=C) (I:=I) site limit data₀ track paid origin key count lo hd room floor low lit₀
      where₁ setup en dim (sz.down (by omega))
  have low₂:=FieldCPU.Arena.bound (s:=⟨θ,J⟩) low lit₀ inside
  let o:=n+bill N (grand u) r w t.children.length-7
  have closed:o+7=n+bill N (grand u) r w t.children.length:=by unfold o;omega
  have control:Capped (index υ) o:=fun i=>(low₂ (idx b i)).trans (by unfold o;omega)
  obtain ⟨τ,j₀,finish,short,where₃,shown,look,current,v₀,v₁,_,_,extra⟩:=
    Foreign.Weave.Decking.closeFull C I Y endAt (limit.down (by unfold width stopAt;omega)) where₂
      st lo hd high saved addr₀ kept data out held now number control (by rw [closed];exact sz)
  rw [closed] at shown
  have ticket:Posted sc u x k t H Y name N m r w K V M:=
    ⟨posted.arms,main ▸ posted.kept,posted.replies,posted.backed,posted.witness⟩
  exact ⟨τ,Y,_,(first.append inside).append finish,by omega,
    by unfold width;unfold stopAt at where₃;omega,shown,look,current,v₀,v₁,ticket,extra⟩

#print axioms issuedFull
end WordAudit.Anchor.Primer
