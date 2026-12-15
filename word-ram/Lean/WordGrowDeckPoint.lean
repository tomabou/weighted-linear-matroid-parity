import WordGrowDeckDraw
import WordAuditStashRead
import WordAuditBindPassage
namespace WordAudit.Foreign.Weave.Decking
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index Lines)
open WordOrbit.Address (axes)
open WordAudit.Clock.Agenda.Shelf (Atlas)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x:Sheet F P} {pc top b f k h D N n B:Nat}
  {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X:RollCode.Tape F} {name:Nat→Nat}

def fixed (i:Nat):Prop:=i≤1 ∨ 3≤i∧i≤6 ∨ i=9 ∨ i=14 ∨ i=16 ∨ 27≤i

theorem drawPoint {s:Slots} {xs:List Nat} {g m:Nat} (hdr:26<h) (start:s (h+5)+N=D) (size:s h=N)
    (low:26<D+11*N) (nd:(xs.map name).Nodup) (live:WidthScan.Live s D N (xs.map name))
    (below:∀j∈xs.map name,j<N) (first:s (D+63*N)=g) (last:s (D+63*N+1)=g+m)
    (thin:m≤N) (len:xs.length≤N) (cat:Catalog s (D+15*N) (D+60*N) name xs) :
    ∃t,Paint (populate h) s t (cost N) ∧ t 15=g+m+2*m ∧ t 25=D+60*N ∧
      t 24=D+60*N+xs.length ∧ t 2=0 ∧ (∀j i,xs[j]?=some i→t (D+60*N+j)=name i) ∧
      ∀i,fixed i→(i<D+60*N ∨ D+61*N≤i)→t i=s i:=by
  let x:=write s 12 (s 16)
  have save:Paint (copy 12 16) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠12 by omega,start]
  have room:x h=N:=by simp [x,write,show h≠12 by omega,size]
  have lit:WidthScan.Live x D N (xs.map name):=by
    intro z hz
    simp only [x,write,show D+11*N+3*z+2≠12 by omega,ite_false]
    exact live z hz
  obtain ⟨y,scan,len₀,count,_,safe⟩:=WidthScan.charged (m:=m) (g:=g) hdr cap room low nd lit below
    (by simp [x,write,show D+63*N≠12 by omega,first])
    (by simp [x,write,show D+63*N+1≠12 by omega,last]) thin
  rw [List.length_map] at len₀
  have keep (i:Nat) (li:26<i):y i=s i:=by
    rw [safe _ (by unfold WidthScan.saved WidthScan.quiet;omega)]
    simp [x,write,show i≠12 by omega]
  obtain ⟨u,shift,_,dst,src,frame⟩:=place hdr (s:=y) (D:=D) (N:=N)
    (by rw [keep _ (by omega),start]) (by rw [keep _ (by omega),size])
  have uh (i:Nat) (li:26<i):u i=s i:=
    (frame _ (by omega) (by omega) (by omega) (by omega)).trans (keep _ li)
  obtain ⟨v,step,p,q,data,lastF⟩:=copy_run (transport uh cat) src dst
    ((frame 24 (by decide) (by decide) (by decide) (by decide)).trans len₀)
  let w:=write v 16 (v 12)
  let t:=write w 2 0
  have reset:Paint (copy 16 12) v w 1:=.act _ _
  have wipe:Paint (clear 2) w t 1:=.act _ _
  have f (i:Nat) (si:Safe i) (off:i<D+60*N ∨ D+61*N≤i) (a:i≠25):v i=y i:=by
    rw [lastF i si (by omega),frame _ (by unfold Safe Quiet at si;omega)
      (by unfold Safe Quiet at si;omega) a (by unfold Safe Quiet at si;omega)]
  refine ⟨t,(save.join (scan.join (shift.join (step.join (reset.join wipe))))).le
    (by unfold cost WidthScan.rate cacheCost WidthScan.fee addressPrice;omega),?_,p,q,rfl,?_,?_⟩
  · exact (f 15 (by unfold Safe Quiet;decide) (.inl (by omega)) (by decide)).trans count
  · intro j i m
    simp only [t,w,write,show D+60*N+j≠2 by omega,show D+60*N+j≠16 by omega,ite_false]
    exact data j i m
  intro i a off
  unfold fixed at a
  by_cases e:i=16
  · subst i
    change v 12=s 16
    rw [f 12 (by unfold Safe Quiet;decide) (.inl (by omega)) (by decide),
      safe _ (by unfold WidthScan.saved WidthScan.quiet;decide)]
    rfl
  simp only [t,w,write,e,show i≠2 by omega,ite_false]
  rw [f _ (by unfold Safe Quiet;omega) off (by omega),
    safe _ (by unfold WidthScan.saved WidthScan.quiet;omega)]
  simp [x,write,show i≠12 by omega]

theorem point (auth:Ready sc u x) (even:u.m%2=0) (model:WordOrbit.Address.Fits x name top)
    (lim:top≤N) (len:(axes x).length≤6*grand u)
    (dir:Pane.Directory b B D N X x.line name) (on:OnHeader σ X D N)
    (atlas:Atlas σ D N (grand u)) (low:26<h) (high:h≤D)
    (ptr:index σ (h+5)+N=D) (size:index σ h=N) (orig:index σ 1=N)
    (key:index σ 14=k) (first:index σ (D+63*N)=u.g)
    (last:index σ (D+63*N+1)=ParityPriceDigits.count u)
    (L:Lines b pc (emit (populate h) pc) prog) (start:σ.pc.val=pc)
    (cap:Capped (index σ) n) (room:Small b (n+cost N)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤cost N ∧
      τ.pc.val=pc+1158 ∧ Exact.Pane.Setup τ h D N (grand u) k name (axes x) ∧
      Capped (index τ) (n+cost N) ∧
      (∀i,Small b i→fixed i→(i<D+60*N ∨ D+61*N≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out ∧ index τ 25=D+60*N:=by
  have thin:=atlas.small
  have pos:=atlas.okay
  have nd:(axes x).Nodup:=auth.state.mounted.st.armed.ready.table.sparse.1
  have mapped:=WidthScan.unique _ nd model.inj
  have below:∀i∈axes x,name i<N:=fun i m=>Nat.lt_of_lt_of_le (model.lt _ m) lim
  have valid:∀i∈(axes x).map name,i<N:=by
    intro i m
    obtain ⟨j,mj,rfl⟩:=List.mem_map.mp m
    exact below j mj
  have short:u.m/2≤N:=by unfold grand ParityPriceDigits.count at thin;omega
  have within:Small b (D+64*N):=room.down (by have:=cap (h+5);unfold cost;omega)
  obtain ⟨t,paid,ct,p,q,zero,entries,kept⟩:=drawPoint low ptr size (by omega) mapped
    (WidthScan.directory dir on) valid first last short (by omega) (collect dir on below (by omega) (by omega))
  have total:u.g+u.m/2+2*(u.m/2)=grand u:=by unfold grand ParityPriceDigits.count;omega
  obtain ⟨τ,j,path,fee,after,eq,data,out⟩:=realize (C:=C) (I:=I) (H:=H) paid L
    (within.down (by have:=peak_ok low;omega)) start cap room
  rw [popLen] at after
  have keep (i:Nat) (si:Small b i) (ok:fixed i) (off:i<D+60*N ∨ D+61*N≤i):
      index τ i=index σ i:=(eq i si).trans (kept i ok off)
  have small (i:Nat) (le:i≤26):Small b i:=within.down (by omega)
  have resident:Atlas τ D N (grand u):=by
    have box:=WordAudit.Clock.Agenda.Shelf.layout (D₀:=D) pos thin
    unfold WordAudit.Clock.Agenda.Shelf.rbuf WordAudit.Clock.Agenda.Shelf.lbuf WordAudit.Clock.Agenda.Shelf.mark at box
    apply atlas.keep
    intro i lo hi
    unfold WordAudit.Clock.Agenda.Shelf.cells at lo
    exact keep i (within.down (by omega)) (by unfold fixed;omega) (by omega)
  have pin (i:Nat) (lo:26<i) (hi:i<D+60*N):index τ i=index σ i:=
    keep _ (within.down (by omega)) (by unfold fixed;omega) (.inl hi)
  have dims (i:Nat) (lo:D+61*N≤i) (hi:i≤D+64*N):index τ i=index σ i:=
    keep _ (within.down hi) (by unfold fixed;omega) (.inr lo)
  have p₀: index τ 25=D+60*N:=(eq _ (small _ (by decide))).trans p
  refine ⟨τ,j,path,fee,after,⟨resident,len,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,keep,data,out,p₀⟩
  · rw [pin _ (by omega) (by omega),ptr]
  · rw [pin _ (by omega) (by omega),size]
  · exact (keep _ (small 1 (by decide)) (by unfold fixed;decide) (by omega)).trans orig
  · exact (keep _ (small 14 (by decide)) (by unfold fixed;decide) (by omega)).trans key
  · exact (eq 15 (small _ (by decide))).trans (ct.trans total)
  · exact (eq 2 (small _ (by decide))).trans zero
  · exact ⟨u.g,u.m/2,(dims _ (by omega) (by omega)).trans first,
      (dims _ (by omega) (by omega)).trans last,short,total⟩
  · rw [p₀];omega
  · rw [p₀,eq 24 (small _ (by decide)),q]
  · intro a i hit
    have le: a<(axes x).length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [p₀,eq _ (within.down (by omega))]
    exact entries _ _ hit
  obtain ⟨l,r,le⟩:=paid
  intro i
  have v:=(eq _ (idx b i).isLt).trans_le (Nat.le_trans (r.boundary cap _) (Nat.add_le_add_left le n))
  rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at v
  exact v

#print axioms point
end WordAudit.Foreign.Weave.Decking
