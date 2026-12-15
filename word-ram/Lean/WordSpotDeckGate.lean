import WordSpotPortal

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

def undoZero:List Route:=[(2,46)]

def persistent (D N i:Nat):Prop:=
  i<7 ∨ i=9 ∨ (49≤i ∧ i<D+42*N) ∨ (D+48*N≤i ∧ i<D+53*N) ∨
    (D+60*N≤i ∧ i<D+80*N) ∨ D+116*N≤i

structure Regained (σ τ:State b f) (D N:Nat):Prop where
  ix:∀i,Small b i→persistent D N i→index τ i=index σ i
  out:τ.out=σ.out
  data:τ.data=σ.data

theorem regain (low:49≤D) (sm:Small b (D+120*N)) (s:Saved σ γ) (e:Settled γ τ D N)
    (q:Copied τ β undoZero):Regained σ β D N:=by
  refine ⟨?_,q.out.trans (e.out.trans s.out),q.data.trans (e.data.trans s.data)⟩
  intro i si hi
  unfold persistent at hi
  by_cases h:i=2
  · subst i
    rw [q.words 2 si]
    change index τ 46=index σ 2
    exact (e.words _ (sm.down (by omega)) (by unfold reserved;omega)).trans s.saved
  rw [q.keep _ si (by simp [undoZero,h])]
  refine Eq.trans ?_ (s.kept i si (by unfold spareIx;omega))
  by_cases l:D+11*N≤i ∧ i<D+14*N
  · let a:=i-(D+11*N)
    have k:=e.headers (a/3) (by unfold a;omega) (a%3) (by omega)
    rwa [show address D N (a/3)+a%3=i by unfold address a;omega] at k
  exact e.words _ si (by unfold reserved;omega)

theorem Regained.shown (w:Regained σ τ D N) (space:D+120*N≤X.ix (header tab+1))
    (before:Arena.Shown C control tab N D X σ n)
    (now:Arena.Low τ m): Arena.Shown C control tab N D X τ m:=by
  refine ⟨?_,w.data.trans before.data,w.out.trans before.out,fun _ _=>now _⟩
  intro i si pin
  have lo:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  rw [w.ix i si (by unfold Arena.pinned at pin;unfold persistent;omega)]
  exact before.keep i si pin

theorem remember (w:BeforeProbe σ τ D N p x name t)
    (a:Shelf.Atlas σ D N g) (cap:Small b (D+120*N))
    (low:49≤D) (q:Copied τ β undoZero):Shelf.Atlas β D N g:=by
  apply a.keep
  intro i l u
  have small:=a.small
  have k:=Shelf.small _ a.okay
  unfold Shelf.links at u
  unfold Shelf.cells at l u
  have si:=cap.down (show i≤D+120*N by omega)
  rw [q.keep _ si (by simp [undoZero];omega),w.slots _ si (by omega)]
  exact w.streams.keep _ (by unfold safe;constructor;omega;constructor;intro j hj;omega;omega)

theorem keepCabinet (d:Cabinet (liftTape X τ) x b n D N p A) (q:Copied τ β undoZero):
    Cabinet (liftTape X β) x b n D N p A:=by
  apply d.move (Nat.le_refl _)
  intro i hi
  unfold high at hi
  by_cases si:Small b i
  · rw [tapeWord _ _ si,tapeWord _ _ si,q.keep _ si (by simp [undoZero];omega)]
  unfold Small at si
  simp [liftTape,si]

#print axioms regain
#print axioms remember
#print axioms keepCabinet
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

def gatePc (tab:TensorBlocks.Table) (pc:Nat):=preparedAt tab (loadedPc pc)+width (relay undoZero)
def gateFee (x:Sheet F P) (N R w g:Nat):=loadTotal N+setupFee x N R w g+2
structure GateAt (tab:TensorBlocks.Table) (b pc:Nat) (prog:List Code):Prop where
  beginAt:Lines b pc (emit entrance pc) prog
  load:Lines b (pc+width entrance) (Deck.code (pc+width entrance)) prog
  orderAt:SortAt tab b (loadedPc pc) prog
  write:WriteAt b (orderDone tab (loadedPc pc)) prog
  restore:Lines b (preparedAt tab (loadedPc pc)) (emit (relay undoZero) (preparedAt tab (loadedPc pc))) prog

theorem gate (site:GateAt tab b pc prog)
    (ready:ReadyClock sc u x)
    (initial:Admission σ H X D N (grand u) tab x A.name)
    (q:Quoted sc u x A H dec m R w K (shift D N) N V M L U)
    (prices:Panel H V M m R w K L U (rows (shift D N) N))
    (here:σ.pc.val=pc) (lo:Arena.Low σ n)
    (before:Arena.Shown C control tab N D X σ n)
    (start:Start prog u (pack control X (gatePc tab pc)) n)
    (buf:Buffer tab S N z D X) (space:D+120*N≤X.ix (header tab+1))
    (room:Small b (n+gateFee x N R w (grand u))):
    ∃τ J Y j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) j ∧ j≤gateFee x N R w (grand u) ∧
      τ.pc.val=gatePc tab pc ∧ Regained σ τ D N ∧ Deck.Still H J ∧ Scratch.Washed J Y ∧
      Panel Y V M m R w K L U (rows (shift D N) N) ∧ Shelf.Atlas τ D N (grand u) ∧
      let Z:=liftTape X τ
      lower b C (pack control Z (gatePc tab pc))=τ ∧
      Start prog u (pack control Z (gatePc tab pc)) (n+j) ∧ Buffer tab S N z D Z ∧
      D+120*N≤Z.ix (header tab+1) ∧ Cabinet Z x b (n+j) D N (shift D N) A:=by
  have cap:=initial.small
  have bound:D+120*N≤n:=Nat.le_trans space (start.moves.2 _)
  have len:=initial.len
  have sz:=initial.atlas.small
  unfold gateFee setupFee loadTotal at room
  obtain ⟨γ,δ,J,i,go₁,c₁,p₁,sv,base,old,st,entry⟩:=
    launch (C:=C) (I:=I) initial site.beginAt site.load here lo (room.down (by omega))
  have low:=entry.lowest
  have ps:=entry.pos
  obtain ⟨q',prices'⟩:=shiftTags q prices st
  unfold loadTotal at c₁
  obtain ⟨ρ,Y,j,r,le,p,stock,clear,a,at₀⟩:=
    ordered (C:=C) (I:=I) site.orderAt ready entry len (Spot.distribute q') p₁
      (Arena.bound (s:=⟨σ,H⟩) lo start.prog go₁) (Nat.le_trans start.prog (by omega)) (room.down (by omega))
  obtain ⟨υ,k,t,v,lim,last,done,clean,h⟩:=
    produce (C:=C) (I:=I) (H:=Y) site.write entry base old stock p a
      (Nat.le_trans start.prog (by omega)) (room.down (by omega))
  have ep:peak (relay undoZero)≤47:=by decide
  obtain ⟨τ,l,go₂,c₂,p₂,cp,now⟩:=relayRun (C:=C) (I:=I) (H:=Y) site.restore last
    (cap.down (by omega)) h (Nat.le_trans start.prog (by omega))
    (room.down (by change n+i+j+k+2≤_;omega))
  change l≤2 at c₂
  have lt:n≤n+(i+j+k+l):=Nat.le_add_right _ _
  have grown:Start prog u (pack control X (gatePc tab pc)) (n+(i+j+k+l)):=
    ⟨⟨start.moves.1.trans lt,fun i=>(start.moves.2 i).trans lt⟩,start.prog.trans lt,start.rows.trans lt,
      start.pairs.trans lt,start.columns.trans lt⟩
  rw [show n+i+j+k+l=n+(i+j+k+l) by omega] at now
  have back:=regain low cap sv clean cp
  obtain ⟨lowered,pre,field⟩:=Arena.unpack (back.shown space before now) p₂ grown buf
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have top:=entry.low
  have hp:Small b (header tab+1):=cap.down (by omega)
  have doneHeader:(liftTape X τ).ix (header tab+1)=X.ix (header tab+1):=
    (tapeWord _ _ hp).trans ((back.ix _ hp (by unfold persistent;omega)).trans
      (before.keep _ hp (by unfold Arena.pinned;omega)))
  exact ⟨τ,J,Y,_,((go₁.append r).append v).append go₂,by unfold gateFee setupFee loadTotal;omega,
    p₂,back,st,clear,⟨clear.stateOf prices'.tags (cap.down (by omega)),prices.max,prices.room⟩,
    remember done at₀ cap low cp,lowered,pre,field,by rw [doneHeader];exact space,
    keepCabinet (done.cabinet clean entry base old (by omega) (bound.trans lt) X) cp⟩

#print axioms gate
end WordAudit.Clock.Agenda.Send
