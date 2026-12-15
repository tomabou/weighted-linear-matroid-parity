import WordSpotPrimer
import WordSpotDouble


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


variable {J:Nat→Nat}

def bank (D N i:Nat):Prop:=
  i≤2 ∨ (46≤i ∧ i<D+42*N) ∨ (D+48*N≤i ∧ i<D+53*N) ∨
    (D+57*N≤i ∧ i<D+80*N) ∨ D+116*N≤i

structure Stock (σ τ:State b f) (D N p:Nat) (x:Sheet F P) (name:Nat→Nat):Prop where
  input:Input (index τ) D N p (population x) name
  park:Parked σ τ
  hits:Receipts τ D N p x name
  words:∀i,Small b i→bank D N i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem stock (start:Primed σ δ D N p g tab x name)
    (size:3*(task x).xs.length≤N)
    (v:Kept δ υ D N (lbuf D N g) (D+53*N) (population x).length)
    (array:Cycle.Array υ (D+53*N) (population x) x.line.desk.s.g.block J (pointer D N name))
    (handle:Handle υ D N p (D+53*N) (D+56*N))
    (r:Copied υ τ reset):
    Stock σ τ D N p x name:=by
  have s:=start.condition
  have pos:=s.pos
  have low:=s.lowest
  have sm:=s.small
  have eq (i) (si:Small b i) (hi:i≠19):index τ i=index υ i:=
    r.keep i si (by simp [reset,hi])
  have len:= (spreadMembers x).2
  have lb:D+42*N≤lbuf D N g:=by unfold lbuf Shelf.mark Shelf.links Shelf.cells;omega
  have w (i) (si:Small b i) (q:i≤2 ∨ 26<i)
      (h:i<D+42*N ∨ (D+48*N≤i ∧ i<D+53*N) ∨ D+57*N≤i):
      index τ i=index δ i:=
    (eq _ si (by omega)).trans (v.ix _ si (by unfold hush;omega) (by unfold far loc;omega))
  have cfg:Mounted (index τ) D N p (population x).length:=by
    refine ⟨(eq _ (sm.down (by omega)) (by decide)).trans handle.r17,
      (eq _ (sm.down (by omega)) (by decide)).trans handle.r18,?_,
      (eq _ (sm.down (by omega)) (by decide)).trans handle.r26,?_,?_,?_⟩
    · rw [r.words _ (sm.down (by omega))]
      change index υ 1=N
      rw [v.ix _ (sm.down (by omega)) (by unfold hush;omega) (by unfold far loc;omega)]
      exact s.num
    · rw [w _ (sm.down (by omega)) (by omega) (by omega)];exact start.ptr
    · rw [w _ (sm.down (by omega)) (by omega) (by omega)];exact start.stop
    rw [w _ (sm.down (by omega)) (by omega) (by omega)];exact start.start
  refine ⟨⟨cfg,by omega,by omega,fun i mi=>s.card.bound i ((spreadMembers x).1 mi),?_,?_⟩,
    start.park.move (fun i a b=>w i (sm.down (by omega)) (by omega) (by omega)),
    start.hits.move s.card.size (by omega) (fun i a b=>w i (sm.down (by omega)) (by omega) (by omega)),
    ?_,r.data.trans (v.data.trans start.keep.data),r.out.trans (v.out.trans start.keep.out)⟩
  · intro j i hit
    have l:j<(population x).length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [eq _ (sm.down (by omega)) (by omega),show D+53*N+2+3*j=loc (D+53*N) j+2 by unfold loc;omega]
    exact (array.cells _ _ hit).2.2
  · intro i mi
    have mem:=(spreadMembers x).1 mi
    have l:=s.card.bound _ mem
    rw [w _ (sm.down (by unfold pointer;omega)) (by unfold pointer;omega) (by unfold pointer;omega)]
    exact (s.card.slot _ mem).2.2.2.1
  intro i si bi
  unfold bank at bi
  rw [w _ si (by omega) (by omega)]
  exact start.keep.words _ si (by unfold intact;omega)

#print axioms stock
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


open WordRAM.FieldCPU.Repair.Reseat
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int}

def sortedHere (tab:TensorBlocks.Table) (pc:Nat):=settledPcAll (endPc tab pc)
def orderDone (tab:TensorBlocks.Table) (pc:Nat):=sortedHere tab pc+width (relay reset)
def through (x:Sheet F P) (N R w g:Nat):=feeStart N +
  feeAll x R w (height g) N (population x).length + 2

structure SortAt (tab:TensorBlocks.Table) (b pc:Nat) (prog:List Code):Prop extends StartAt tab b pc prog where
  place:At (endPc tab pc) (imageAll (endPc tab pc)) prog
  exit:Small b (sortedHere tab pc)
  resetHere:Lines b (sortedHere tab pc) (emit (relay reset) (sortedHere tab pc)) prog

theorem sortAll (site:SortAt tab b pc prog)
    (ready:ReadyClock sc u x)
    (initial:Origin σ D N (Agenda.shift D N) (grand u) tab x name)
    (len:(task x).xs.length≤6*grand u)
    (eq:Broadcast x H (aliasOf (Agenda.shift D N) name) dec m R w (grand u) K V M sc)
    (here:σ.pc.val=pc)
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+through x N R w (grand u))):
    ∃τ Y j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) j ∧ j≤through x N R w (grand u) ∧
      τ.pc.val=orderDone tab pc ∧ Stock σ τ D N (Agenda.shift D N) x name ∧
      Scratch.Washed H Y ∧ Arena.Low τ (n+j):=by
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
  exact ⟨τ,Y,_,run,by unfold through;omega,last,stock start lt v t handle r,
    clean,Arena.bound (s:=⟨σ,H⟩) lo lit run⟩

#print axioms sortAll
end WordAudit.Clock.Agenda.Send
