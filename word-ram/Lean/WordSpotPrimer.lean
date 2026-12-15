import WordSpotRelay
import WordSpotSpread
import WordSpotRows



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
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


def intact (D N i:Nat):Prop:= (i≤2 ∨ i=20 ∨ 46≤i) ∧ (i<D+80*N ∨ D+90*N≤i)
structure Within (σ τ:State b f) (D N:Nat):Prop where
  words:∀i,Small b i→intact D N i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Within.trans (a:Within σ τ D N) (b:Within τ υ D N):Within σ υ D N:=
  ⟨fun i s q=>(b.words i s q).trans (a.words i s q),b.data.trans a.data,b.out.trans a.out⟩

theorem Within.card (q:Within σ τ D N) (c:Card σ D N p x name)
    (low:46≤D):Card τ D N p x name:=by
  have pass (i:Nat) (l:D≤i) (r:i<D+60*N):index τ i=index σ i:=
    q.words i (c.cap.down (by omega)) (by unfold intact;omega)
  refine ⟨c.low,c.cap,c.size,c.pos,c.bound,c.inject,?_,?_⟩
  · intro j i h
    have:=c.size
    have lt:j<(task x).xs.length:=(List.getElem?_eq_some_iff.mp h).choose
    rw [pass _ (by omega) (by omega)]
    exact c.addr _ _ h
  intro i mem
  have l:=c.bound i mem
  have same (z) (r:z≤2):index τ (address D N (name i)+z)=index σ (address D N (name i)+z):=
    pass _ (by unfold address;omega) (by unfold address;omega)
  rw [same 1 (by decide),same 2 (by decide),pass (D+57*N+2*name i) (by omega) (by omega),
    pass (D+57*N+2*name i+1) (by omega) (by omega),pass (address D N (name i))
    (by unfold address;omega) (by unfold address;omega)]
  exact c.slot i mem

theorem Within.vacant (q:Within σ τ D N) (v:Vacant σ x name D N)
    (low:46≤D) (cap:Small b (D+60*N)):Vacant τ x name D N:=by
  intro i lt no
  rw [q.words _ (cap.down (by unfold address;omega)) (by unfold intact address;omega)]
  exact v i lt no

theorem Within.atlas (q:Within σ τ D N) (a:Shelf.Atlas σ D N g)
    (low:46≤D):Shelf.Atlas τ D N g:=by
  have y:=Shelf.layout (D₀:=D) a.okay a.small
  unfold rbuf lbuf Shelf.mark at y
  apply a.keep
  intro i l r
  unfold Shelf.cells at l
  exact q.words _ (a.room.down (by omega)) (by unfold intact;omega)

theorem Copied.within {r:List Route} (a:Copied σ τ r) (ok:r=park ∨ r=align ∨ r=reset):
    Within σ τ D N:=by
  refine ⟨fun i hi w=>a.keep i hi ?_,a.data,a.out⟩
  unfold intact at w
  rcases ok with rfl|rfl|rfl
  · simp [park];omega
  · simp [align];omega
  simp [reset];omega

theorem rawWithin (a:Raw.Display σ τ D N p x name):Within σ τ D N:=
  ⟨fun i hi w=>a.same i hi (by have:=w.1;unfold Raw.kept;omega) w.2,a.data,a.out⟩

theorem primerWithin (a:Primer.Live σ τ D N g p):Within σ τ D N:=
  ⟨fun i hi w=>a.same i hi (by have:=w.1;unfold Primer.safe;omega),a.data,a.out⟩

structure Origin (σ:State b f) (D N p g:Nat) (tab:TensorBlocks.Table)
    (x:Sheet F P) (name:Nat→Nat):Prop where
  small:Small b (D+120*N)
  low:header tab≤D
  shift:p≤52*N
  bound:3*N≤D
  base:index σ (header tab+5)+N=D
  size:index σ (header tab)=N
  num:index σ 1=N
  zero:index σ 2=0
  ptr:index σ 20=p+N
  archived:∃z m,index σ (D+63*N)=z ∧ index σ (D+63*N+1)=z+m ∧ z+m+2*m=g
  card:Card σ D N p x name
  vacant:Vacant σ x name D N
  atlas:Shelf.Atlas σ D N g

theorem Origin.lowest (r:Origin σ D N p g tab x name):49≤D:=by
  apply Nat.le_trans _ r.low
  unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega

theorem Origin.pos (r:Origin σ D N p g tab x name):32≤N:=by
  have:=r.atlas.okay
  have:=r.atlas.small
  omega

theorem Origin.move (r:Origin σ D N p g tab x name) (e:Within σ τ D N):
    Origin τ D N p g tab x name:=by
  have lo:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have:=r.pos
  have:=r.low
  have l:=r.lowest
  have keep (i) (safe:i≤2 ∨ i=20 ∨ 46≤i) (lt:i<D+80*N):index τ i=index σ i:=
    e.words _ (r.small.down (by omega)) ⟨safe,.inl lt⟩
  refine ⟨r.small,r.low,r.shift,r.bound,?_,?_,?_,?_,?_,?_,e.card r.card (by omega),
    e.vacant r.vacant (by omega) r.card.cap,e.atlas r.atlas (by omega)⟩
  · rw [keep _ (by omega) (by omega)];exact r.base
  · rw [keep _ (by omega) (by omega)];exact r.size
  · rw [keep _ (by omega) (by omega)];exact r.num
  · rw [keep _ (by omega) (by omega)];exact r.zero
  · rw [keep _ (by omega) (by omega)];exact r.ptr
  obtain ⟨j,k,r₁,r₂,r₃⟩:=r.archived
  exact ⟨j,k,(keep _ (by omega) (by omega)).trans r₁,(keep _ (by omega) (by omega)).trans r₂,r₃⟩

#print axioms Origin.move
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
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)

structure Receipts (τ:State b f) (D N p:Nat) (x:Sheet F P) (name:Nat→Nat):Prop where
  entry:∀r j i,(Raw.targets x r)[j]?=some i→
    index τ (Raw.line D N r+3*j)=address D N (name i) ∧
    index τ (Raw.line D N r+3*j+1)=p+name i ∧ index τ (Raw.line D N r+3*j+2)=p+2*N
  sentinel:∀r,index τ (Raw.line D N r+3*(Raw.targets x r).length)=0

theorem Receipts.move (a:Receipts σ D N p x name) (count:(task x).xs.length≤N) (pos:0<N)
    (e:∀i,D+82*N≤i→i<D+90*N→index τ i=index σ i):
    Receipts τ D N p x name:=by
  have line (r:Bool):D+82*N≤Raw.line D N r ∧ Raw.line D N r≤D+86*N:=by cases r<;>simp [Raw.line]<;>omega
  have size(r:Bool):(Raw.targets x r).length≤N:=Nat.le_trans (List.length_filter_le _ _) count
  constructor
  · intro r j i l
    have:=line r
    have:=size r
    have lt:j<(Raw.targets x r).length:=(List.getElem?_eq_some_iff.mp l).choose
    rw [e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]
    exact a.entry r _ _ l
  intro r
  have:=line r
  have:=size r
  rw [e _ (by omega) (by omega)]
  exact a.sentinel r

structure Primed (σ τ:State b f) (D N p g:Nat) (tab:TensorBlocks.Table)
    (x:Sheet F P) (name:Nat→Nat):Prop where
  condition:Origin τ D N p g tab x name
  keep:Within σ τ D N
  park:Parked σ τ
  ptr:index τ 32=D+11*N
  start:index τ 34=D+80*N
  stop:index τ 33=D+80*N+(population x).length
  first:index τ 6=D+80*N
  last:index τ 7=D+80*N+(united x).length
  stream:Merge.Loaded τ (D+80*N) (aliasOf p name) (united x)
  ports:Shelf.Ports τ (Shelf.cells D N) (height g) (lbuf D N g) (rbuf D N g)
  handle:Handle τ D N p (D+53*N) (D+56*N)
  hits:Receipts τ D N p x name

theorem priming {ρ α:State b f} (s:Origin σ D N p g tab x name)
    (a:Copied σ ρ park) (v:Raw.Display ρ δ D N p x name)
    (q:Copied δ α align) (r:Primer.Live α τ D N g p):
    Primed σ τ D N p g tab x name:=by
  have low:=s.lowest
  have pos:=s.pos
  have sm:=s.small
  have eq:Within σ τ D N:=(a.within (.inl rfl)).trans ((rawWithin v).trans
    ((q.within (.inr (.inl rfl))).trans (primerWithin r)))
  have m (i) (lo:26<i) (hi:i<D+90*N):index τ i=index α i:=
    r.same i (sm.down (by omega)) (.inl (by unfold Primer.safe;omega))
  have keep (i) (lo:29≤i) (hi:i≤36) (j:¬(i=32 ∨ i=33 ∨ i=34)):index τ i=index ρ i:=by
    rw [m _ (by omega) (by omega)]
    rw [q.keep _ (sm.down (by omega)) (by simp [align];omega)]
    exact v.same i (sm.down (by omega)) (by unfold Raw.kept;omega) (.inl (by omega))
  have e (i) (l:D+80*N≤i) (h:i<D+90*N):index τ i=index δ i:=
    (m i (by omega) h).trans (q.keep i (sm.down (by omega)) (by simp [align];omega))
  have len:(population x).length=(Raw.targets x true).length:=(Spot.sorted x).exactList.length_eq
  have park₀:=a.parked (sm.down (by omega))
  have save:Parked σ τ:=by
    constructor<;>rw [keep _ (by decide) (by decide) (by decide)]<;>exact (by cases park₀;assumption)
  refine ⟨s.move eq,eq,save,?_,?_,?_,?_,?_,?_,r.ports,r.handle,?_⟩
  · rw [m _ (by decide) (by omega),q.words _ (sm.down (by omega))];exact v.reg
  · rw [m _ (by decide) (by omega),q.words _ (sm.down (by omega))];exact v.start
  · rw [m _ (by decide) (by omega),q.words _ (sm.down (by omega)),len];exact v.stop
  · rw [r.left,q.words _ (sm.down (by omega))];exact v.start
  · rw [r.right,q.words _ (sm.down (by omega))];exact v.stop
  · intro j i l
    have lt:j<(united x).length:=(List.getElem?_eq_some_iff.mp l).choose
    have sz:(united x).length≤N:=Nat.le_trans (List.length_filter_le _ _) s.card.size
    rw [e _ (by omega) (by omega)]
    exact v.raw _ _ l
  exact Receipts.move ⟨v.entry,v.sentinel⟩ s.card.size (by omega) (fun i l h=>e i (by omega) h)
#print axioms priming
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
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)

def ask (pc:Nat):=pc+width (relay park)
def prepare (tab:TensorBlocks.Table) (pc:Nat):=ask pc+width (Raw.script (header tab))
def prime (tab:TensorBlocks.Table) (pc:Nat):=prepare tab pc+width (relay align)
def endPc (tab:TensorBlocks.Table) (pc:Nat):=prime tab pc+width (Primer.script (header tab))
def feeStart (N:Nat):=6+Raw.price N+4+Primer.expense N

structure StartAt (tab:TensorBlocks.Table) (b pc:Nat) (prog:List Code):Prop where
  parkHere:Lines b pc (emit (relay park) pc) prog
  rawHere:Lines b (ask pc) (emit (Raw.script (header tab)) (ask pc)) prog
  alignHere:Lines b (prepare tab pc) (emit (relay align) (prepare tab pc)) prog
  primerHere:Lines b (prime tab pc) (emit (Primer.script (header tab)) (prime tab pc)) prog

theorem warmup (ready:ReadyClock sc u x) (site:StartAt tab b pc prog)
    (initial:Origin σ D N p (grand u) tab x name) (here:σ.pc.val=pc)
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+feeStart N)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤feeStart N ∧
      τ.pc.val=endPc tab pc ∧ Primed σ τ D N p (grand u) tab x name ∧ Arena.Low τ (n+j):=by
  have low:=initial.lowest
  have size:=initial.pos
  have sm:=initial.small
  unfold feeStart at room
  have g:Small b 36:=sm.down (by omega)
  obtain ⟨ρ,i,e,l,start,a,c⟩:=relayRun (C:=C) (I:=I) (H:=H) site.parkHere here
    (g.down (by decide)) lo lit (room.down (by change n+6≤_;omega))
  change i≤6 at l
  have r:=initial.move (a.within (.inl rfl))
  obtain ⟨v,j,f,k,pos,q⟩:=Raw.serve (C:=C) (I:=I) (H:=H) site.rawHere
    ready r.card r.vacant r.low r.base r.num r.zero r.ptr (by omega)
    (sm.down (by omega)) start (capped c) (room.down (by omega))
  have cv:=LowNext (Nat.le_trans lit (Nat.le_add_right n i)) c f
  obtain ⟨y,l',d,t,w,b',cy⟩:=relayRun (C:=C) (I:=I) (H:=H) site.alignHere pos
    (g.down (by decide)) cv (Nat.le_trans lit (by omega)) (room.down (by change n+i+j+4≤_;omega))
  change l'≤4 at t
  have h:=r.move ((rawWithin q).trans (b'.within (.inr (.inl rfl))))
  obtain ⟨z,m,u₁,u₂,gz⟩:=h.archived
  have ng:=h.atlas.small
  have hh:=h.low
  have h0:26<header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  obtain ⟨τ,o,ev,pay,endAt,arr⟩:=Primer.warm (C:=C) (I:=I) (H:=H) site.primerHere w
    h0 h.base h.size (by rw [b'.words _ (g.down (by decide))];exact q.num)
    (by omega) u₁ u₂ (by omega) gz h.atlas.okay ng h.zero h.ptr h.shift
    (sm.down (by omega)) (capped cy) (room.down (by omega))
  have now:=((e.append f).append d).append ev
  exact ⟨τ,_,now,by unfold feeStart;omega,endAt,priming initial a q b' arr,LowNext lit lo now⟩

#print axioms warmup
end WordAudit.Clock.Agenda.Send
