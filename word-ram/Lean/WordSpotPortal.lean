import WordSpotAssembly

namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

def entrance:=copy 46 2 ⋈ₛ clear 2 ⋈ₛ Selector.load 18 17 46 ⋈ₛ Selector.load 21 17 48
def loading (N:Nat):=102*N+8
def spareIx (i:Nat):Prop:=i≠2 ∧ i≠46 ∧ i≠18 ∧ i≠21 ∧ i≠22

structure LowEntry (s t:Slots) (D N p:Nat):Prop where
  first:t 17=D+11*N
  second:t 18=D+57*N
  num:t 19=N
  bias:t 20=p
  spare:t 21=D+59*N
  saved:t 46=s 2
  zero:t 2=0
  keep:∀i,spareIx i→t i=s i

theorem entry (s:Slots) (num:s 19=N) (low:s 17=D+11*N) (bias:s 20=p):
    ∃t,Paint entrance s t (loading N) ∧ LowEntry s t D N p:=by
  let u:=write s 46 (s 2)
  let v:=write u 2 0
  have x:Paint (copy 46 2) s u 1:=.act _ _
  have y:Paint (clear 2) u v 1:=.act _ _
  have m:v 19=N:=num
  have n:v 17=D+11*N:=low
  obtain ⟨q,a,e,r⟩:=Selector.plus v 18 17 46 (by decide) (by decide)
  obtain ⟨t,b,g,w⟩:=Selector.plus q 21 17 48 (by decide) (by decide)
  have q₁:q 17=D+11*N:=(r _ (by decide) (by decide)).trans n
  have q₂:q 19=N:=(r _ (by decide) (by decide)).trans m
  rw [m] at a
  rw [n,m] at e
  rw [q₂] at b
  rw [q₁,q₂] at g
  have f (i) (a:i≠18) (b:i≠21) (c:i≠22):t i=v i:=
    (w _ b c).trans (r _ a c)
  refine ⟨t,(x.join (y.join (a.join b))).le (by unfold loading;omega),
    (f _ (by decide) (by decide) (by decide)).trans n,?_,
    (f _ (by decide) (by decide) (by decide)).trans m,
    (f _ (by decide) (by decide) (by decide)).trans bias,by omega,
    f _ (by decide) (by decide) (by decide),f _ (by decide) (by decide) (by decide),?_⟩
  · rw [w _ (by decide) (by decide)];omega
  intro i h
  obtain ⟨a,b,c,d,e⟩:=h
  rw [f i c d e];simp [v,u,write,a,b]

structure Admission (σ:State b f) (H:File b) (X:RollCode.Tape F) (D N g:Nat) (tab:TensorBlocks.Table)
    (x:Sheet F P) (name:Nat→Nat):Prop where
  small:Small b (D+120*N)
  low:header tab+5≤D
  bound:3*N≤D
  base:index σ (header tab+5)+N=D
  size:index σ (header tab)=N
  num:index σ 1=N
  archived:∃z m,index σ (D+63*N)=z ∧ index σ (D+63*N+1)=z+m ∧ z+m+2*m=g
  atlas:Shelf.Atlas σ D N g
  regs:index σ 17=D+11*N ∧ index σ 19=N ∧ index σ 20=shift D N
  pane:∃n,Pane.Directory b n D N X x.line name
  on:OnHeader σ X D N
  given:Deck.Given σ H D N x.line name
  co:Low32.Const H.env
  len:(task x).xs.length≤6*g

structure Saved (σ τ:State b f):Prop where
  kept:∀i,Small b i→spareIx i→index τ i=index σ i
  saved:index τ 46=index σ 2
  zero:index τ 2=0
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem enter (a:Admission σ H X D N g tab x name) (L₀:Lines b pc (emit entrance pc) prog)
    (pos:σ.pc.val=pc) (lo:Arena.Low σ n) (room:Small b (n+loading N)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤loading N ∧
      τ.pc.val=pc+width entrance ∧ Saved σ τ ∧ Deck.Base τ H D N (shift D N) x.line name:=by
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have low:=a.low
  have c:=a.given
  have sm:=a.small
  have cap:Small b 46:=sm.down (by omega)
  obtain ⟨t,r,q⟩:=entry _ a.regs.2.1 a.regs.1 a.regs.2.2
  obtain ⟨τ,j,run,le,z,u,data,out⟩:=realize (C:=C) (I:=I) (H:=H) r L₀
    (cap.down (by decide)) pos (fun _=>lo _) room
  have keep (i) (si:Small b i) (k:spareIx i):index τ i=index σ i:=(u i si).trans (q.keep i k)
  have e (i) (l:i<N) (j) (j₂:j≤2):
      index τ (address D N i+j)=index σ (address D N i+j):=
    keep _ (sm.down (by unfold address;omega)) (by unfold spareIx address;omega)
  have given:Deck.Given τ H D N x.line name:=by
    refine ⟨c.low,c.extent,c.bound,?_,?_⟩
    · intro i m
      rw [e _ (c.bound _ m) _ (by decide),e _ (c.bound _ m) _ (by decide)]
      exact c.ready _ m
    intro i l off
    rw [e _ l _ (by decide)];exact c.absent i l off
  have sh:=(Agenda.separate D N a.bound).2.1
  exact ⟨τ,j,run,le,z,⟨keep,(u _ cap).trans q.saved,(u _ (cap.down (by decide))).trans q.zero,data,out⟩,
    given,sm.down (by omega),a.co,(u _ (cap.down (by decide))).trans q.first,
    (u _ (cap.down (by decide))).trans q.second,(u _ (cap.down (by decide))).trans q.num,
    (u _ (cap.down (by decide))).trans q.bias,(u _ (cap.down (by decide))).trans q.spare⟩

#print axioms enter
end WordAudit.Clock.Agenda.Send


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open WordBootAuxCPU (atPC)
variable {α:State b f}

theorem afterLoad (a:Admission σ H X D N g tab x name)
    (s:Saved σ α)
    (base:Deck.Given α H D N x.line name)
    (e:Deck.Result α β D N (shift D N) x.line name):
    Origin β D N (shift D N) g tab x name:=by
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have low:=a.low
  have cap:=a.small
  have pulse:=a.atlas.okay
  have room:=a.atlas.small
  have l:=Agenda.separate D N a.bound
  have keep (i) (si:Small b i) (hi:i=1 ∨ (49≤i ∧ i<D+11*N) ∨ D+60*N≤i):
      index β i=index σ i:=
    (e.same i si (by unfold Deck.Clear Deck.away;omega)).trans (s.kept i si (by unfold spareIx;omega))
  have ptr:OnHeader α X D N:=fun i l u=>(s.kept _ (cap.down (by omega)) (by unfold spareIx;omega)).trans (a.on i l u)
  obtain ⟨_,dir⟩:=a.pane
  have len:=a.len
  refine ⟨cap,by omega,by omega,a.bound,?_,?_,?_,
    (e.same _ (cap.down (by omega)) (by unfold Deck.Clear Deck.away;omega)).trans s.zero,e.final.tag,?_,
    fromDeck e base dir ptr (by omega) (by omega),?_,a.atlas.keep ?_⟩
  · rw [keep _ (cap.down (by omega)) (by omega)];exact a.base
  · rw [keep _ (cap.down (by omega)) (by omega)];exact a.size
  · rw [keep _ (cap.down (by omega)) (by omega)];exact a.num
  · obtain ⟨z,m,ar,ag,eq⟩:=a.archived
    exact ⟨z,m,(keep _ (cap.down (by omega)) (by omega)).trans ar,
      (keep _ (cap.down (by omega)) (by omega)).trans ag,eq⟩
  · intro i m f
    exact (e.absent i m f).2.trans (base.absent _ m f)
  · intro j a₁ a₂
    have k:=Shelf.small g pulse
    unfold Shelf.links at a₂
    unfold Shelf.cells at a₁ a₂
    have q:=cap.down (show j≤D+120*N by omega)
    exact (e.same _ q (by unfold Deck.Clear Deck.away;omega)).trans (s.kept j q (by unfold spareIx;omega))

def loadTotal (N:Nat):=loading N+(3+224*N)
def loadedPc (pc:Nat):=pc+width entrance+28

theorem launch (a:Admission σ H X D N g tab x name)
    (L₁:Lines b pc (emit entrance pc) prog)
    (L₂:Lines b (pc+width entrance) (Deck.code (pc+width entrance)) prog)
    (pos:σ.pc.val=pc) (lo:Arena.Low σ n) (sm:Small b (n+loading N)):
    ∃α β J j,Run C I prog ⟨σ,H⟩ (.step ⟨β,J⟩) j ∧ j≤loadTotal N ∧
      β.pc.val=loadedPc pc ∧ Saved σ α ∧ Deck.Given α H D N x.line name ∧
      Deck.Result α β D N (shift D N) x.line name ∧ Deck.Still H J ∧
      Origin β D N (shift D N) g tab x name:=by
  obtain ⟨α,i,r,v,beg,s,base⟩:=enter (C:=C) (I:=I) a L₁ pos lo sm
  obtain ⟨β,J,j,t,c,d,h⟩:=Deck.load (C:=C) (I:=I) L₂ base
  have at₀:atPC α H (pc+width entrance)=⟨α,H⟩:=by
    have p₀:idx b (pc+width entrance)=α.pc:=Fin.ext (by rw [←beg];exact idx_eq α.pc.isLt)
    simp [atPC,go,p₀]
  rw [at₀] at t
  have e:Deck.Result α (go β (loadedPc pc)) D N (shift D N) x.line name:=
    ⟨d.data,d.output,d.same,d.heads,d.live,d.slots,d.absent,d.final.hdr,d.final.slot,
      d.final.count,d.final.tag,d.final.backup,d.final.here,d.final.zero⟩
  exact ⟨α,_,_,_,r.append t,Nat.add_le_add v c,idx_eq L₂.cap,s,base.toGiven,e,h,afterLoad a s base.toGiven e⟩

#print axioms launch
end WordAudit.Clock.Agenda.Send


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open WordRAM.FieldCPU.Repair.Reseat

theorem shiftTags (q:Quoted sc u x A H dec m R w K p N V M L U)
    (h:Panel H V M m R w K L U (rows p N)) (d:Deck.Still H B):
    Quoted sc u x A B dec m R w K p N V M L U ∧ Panel B V M m R w K L U (rows p N):=by
  have t:=h.tags
  have e:Virtual.StateOf B V M m R w K L U (rows p N):=by
    refine ⟨⟨?_,?_,?_,?_,t.store.norm,t.store.size⟩,?_,?_⟩
    · unfold atReg;rw [d.regs _ (by decide)];exact t.store.br
    · unfold atReg;rw [d.regs _ (by decide)];exact t.store.bw
    · rw [d.aux];exact t.store.aux
    · rw [d.main];exact t.store.main
    · rw [d.main];exact t.tags
    · rw [d.aux];exact t.aux
  refine ⟨⟨?_,q.sender,q.focus,q.origin,q.direct⟩,e,h.max,h.room⟩
  intro lane side
  have f:=q.equipped lane side
  exact ⟨e.table,f.stored,f.order,f.covers,f.size,f.room⟩

theorem ordered (site:SortAt tab b pc prog)
    (ready:ReadyClock sc u x)
    (initial:Origin σ D N (Agenda.shift D N) (grand u) tab x name)
    (len:(task x).xs.length≤6*grand u)
    (eq:Broadcast x H (aliasOf (Agenda.shift D N) name) dec m R w (grand u) K V M sc)
    (here:σ.pc.val=pc)
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+through x N R w (grand u))):
    ∃τ Y j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) j ∧ j≤through x N R w (grand u) ∧
      τ.pc.val=orderDone tab pc ∧ Stock σ τ D N (Agenda.shift D N) x name ∧
      Scratch.Washed H Y ∧ Arena.Low τ (n+j) ∧ Shelf.Atlas τ D N (grand u):=by
  unfold through at room
  obtain ⟨δ,k,a,l,p,start,h⟩:=warmup (C:=C) (I:=I) (H:=H) ready site.toStartAt initial here lo lit
    (room.down (by omega))
  have side:=initial.atlas.small
  have low:=initial.bound
  have nz:=initial.atlas.okay
  have s:=Agenda.split (grand u) nz side low (line:=D+53*N) (Nat.le_refl _) (by omega)
  have lt:3*(task x).xs.length≤N:=by omega
  have cap:(task x).xs.length≤2^height (grand u):=
    Nat.le_trans len (Nat.le_of_lt (Shelf.small _ nz).1)
  have bnd:=Nat.le_trans lit (Nat.le_add_right n k)
  obtain ⟨ρ,Y,c,J,e,z,t,_,v,handle,clean,ok,wallet⟩:=
    wireAll (C:=C) (I:=I) ready site.place site.exit start.condition.card s
      (by unfold rbuf;omega) start.handle start.first start.last start.stream lt cap
      (Shelf.pattern start.condition.atlas start.ports) eq p h bnd (room.down (by omega))
  have q:=initial.lowest
  have ep:peak (relay reset)≤36:=by decide
  obtain ⟨τ,j,ev,le,last,r,_⟩:=relayRun (C:=C) (I:=I) (H:=Y) site.resetHere z
    (initial.small.down (by omega)) ok
    (Nat.le_trans lit (by omega)) (room.down (by change n+k+c+2≤_;omega))
  change j≤2 at le
  have run:=(a.append e).append ev
  refine ⟨τ,Y,_,run,by unfold through;omega,last,stock start lt v t handle r,
    clean,Arena.bound (s:=⟨σ,H⟩) lo lit run,start.condition.atlas.keep ?_⟩
  intro i a₁ a₂
  have l:=Shelf.small _ nz
  unfold Shelf.lbuf Shelf.mark Shelf.links
    at *
  unfold Shelf.cells at *
  have si:=initial.small.down (show i≤D+120*N by omega)
  exact (r.keep i si (by simp [reset];omega)).trans (v.ix _ si (by unfold hush;omega) (by unfold far Cycle.loc;omega))

#print axioms ordered
end WordAudit.Clock.Agenda.Send
