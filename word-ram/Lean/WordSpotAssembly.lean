import WordSpotRestore
import WordSpotTariff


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

theorem tapeWord (X:RollCode.Tape F) (s:State b f) {i} (si:Small b i):
    (liftTape X s).ix i=index s i:=ite_eq_left si

theorem Settled.shown (w:Settled γ τ D N)
    (space:D+120*N≤X.ix (header tab+1)) (before:Arena.Shown C control tab N D X γ n)
    (now:Arena.Low τ m): Arena.Shown C control tab N D X τ m:=by
  refine ⟨?_,w.data.trans before.data,w.out.trans before.out,fun _ _=>now _⟩
  intro i si pin
  have lo:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  rw [w.words i si (by unfold Arena.pinned at pin;unfold reserved;omega)]
  exact before.keep i si pin

theorem Settled.panel (w:Settled γ τ D N)
    (initial:Origin δ D N p g tab x A.name)
    (base:Deck.Given γ B D N x.line A.name)
    (old:Deck.Result γ δ D N p x.line A.name)
    (bound:D+120*N≤n) (X:RollCode.Tape F):
    Spot.PanelAt x b n D N A (liftTape X τ):=by
  have sm:=initial.small
  have lo:=initial.lowest
  have c:=initial.card
  refine ⟨c.inject,c.bound,by omega,?_,c.cap,?_⟩
  · intro i m
    have lt:=c.bound i m
    have rt:=base.ready i m
    have eq(z) (l:z≤2):(liftTape X τ).ix (address D N (A.name i)+z)=
        index γ (address D N (A.name i)+z):=
      (tapeWord _ _ (sm.down (by unfold address;omega))).trans (w.headers _ lt _ l)
    refine ⟨by unfold address;omega,by unfold address;omega,sm.down (by unfold address;omega),
      ?_,?_,(eq _ (by decide)).trans rt.2.2,by omega⟩
    · exact (eq 0 (by decide)).trans ((old.heads _ lt).symm.trans (c.slot i m).2.2.2.2)
    rw [eq _ (by decide)];exact rt.2.1
  intro i m
  have lt:=c.bound i m
  exact (tapeWord _ _ (sm.down (by unfold pointer;omega))).trans (w.pointers _ lt)

theorem BeforeProbe.receivers (w:BeforeProbe σ τ D N p x A.name t)
    (initial:Origin δ D N p g tab x A.name) (X:RollCode.Tape F) (lane:Bool):
    Receivers x (liftTape X τ) D N p (Spot.recBase D N lane) A (x.line.desk.domain (kind lane)):=by
  change Receivers x (liftTape X τ) D N p (Raw.line D N lane) A (Raw.targets x lane)
  have bound:(Raw.targets x lane).length≤N:=Nat.le_trans (List.length_filter_le _ _) initial.card.size
  have lim:Raw.line D N lane≤D+86*N:=by cases lane<;>simp [Raw.line];omega
  have sm:=initial.small
  constructor
  · intro j i mem
    have lt:j<(Raw.targets x lane).length:=(List.getElem?_eq_some_iff.mp mem).choose
    rw [tapeWord _ _ (sm.down (by omega)),tapeWord _ _ (sm.down (by omega)),
      tapeWord _ _ (sm.down (by omega))]
    exact w.hits.entry _ _ _ mem
  rw [tapeWord _ _ (sm.down (by omega))]
  exact w.hits.sentinel _

#print axioms Settled.panel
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

theorem BeforeProbe.values (w:BeforeProbe σ τ D N p x A.name t)
    (initial:Origin δ D N p g tab x A.name) (size:3*(task x).xs.length≤N)
    (X:RollCode.Tape F) (lane:Bool):
    Consult.Build.Values (liftTape X τ) (Spot.sendBase D N lane) (D+60*N)
      (Spot.senders x D N p A lane):=by
  intro j z cell
  rw [Spot.senders,List.getElem?_map] at cell
  obtain ⟨i,hit,rfl⟩:=Option.map_eq_some_iff.mp cell
  obtain ⟨len,_⟩:=List.getElem?_eq_some_iff.mp hit
  have hi:=(spreadMembers x).2
  have mi:i∈population x:=List.mem_of_getElem? hit
  have l:=initial.card.bound _ ((spreadMembers x).1 mi)
  have a:=initial.shift
  have s:=initial.small
  have ptr:pointer D N A.name i<D+60*N:=by unfold pointer;omega
  have eq (j) (lo:D+112*N≤j) (hi:j<D+116*N):(liftTape X τ).ix j=t j:=
    (tapeWord _ _ (s.down (by omega))).trans (w.slots _ (s.down (by omega)) (by omega))
  have lb:D+112*N≤Spot.sendBase D N lane ∧ Spot.sendBase D N lane≤D+114*N:=by
    cases lane<;>simp [Spot.sendBase]<;>omega
  rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
  cases lane
  · have c:=w.streams.full _ _ hit
    exact ⟨c.1,c.2,ptr,show p+N+A.name i<D+60*N by omega⟩
  have c:=w.streams.half _ _ hit
  exact ⟨c.1,c.2,ptr,show p+A.name i<D+60*N by omega⟩

theorem BeforeProbe.cabinet (w:BeforeProbe σ τ D N p x A.name t)
    (closed:Settled γ τ D N)
    (initial:Origin δ D N p g tab x A.name)
    (base:Deck.Given γ B D N x.line A.name)
    (old:Deck.Result γ δ D N p x.line A.name)
    (size:3*(task x).xs.length≤N) (bound:D+120*N≤n) (X:RollCode.Tape F):
    Cabinet (liftTape X τ) x b n D N p A:=by
  have sm:=initial.small
  have pos:=initial.pos
  have low:=initial.lowest
  have s:=w.streams.layout
  have eq(i) (l:37≤i) (h:i≤45):(liftTape X τ).ix i=t i:=
    (tapeWord _ _ (sm.down (by omega))).trans (w.slots _ (sm.down (by omega)) (by omega))
  refine ⟨by omega,size,bound,initial.shift,closed.panel initial base old bound X,
    (eq _ (by decide) (by decide)).trans s.tree,(eq _ (by decide) (by decide)).trans s.root,
    ?_,?_,?_,w.values initial size X,w.receivers initial X⟩
  · intro lane
    cases lane
    · exact (eq _ (by decide) (by decide)).trans s.full
    exact (eq _ (by decide) (by decide)).trans s.half
  · intro lane
    cases lane
    · exact (eq _ (by decide) (by decide)).trans s.fullEnd
    exact (eq _ (by decide) (by decide)).trans s.halfEnd
  intro lane
  cases lane
  · exact (eq _ (by decide) (by decide)).trans s.right
  exact (eq _ (by decide) (by decide)).trans s.left

#print axioms BeforeProbe.cabinet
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
  {stage w:Nat}

def preparedAt (tab:TensorBlocks.Table) (pc:Nat):=exitPc (orderDone tab pc)
def setupFee (x:Sheet F P) (N R w g:Nat):=through x N R w g+debit N

theorem billed (x:Sheet F P) (N R w g:Nat):setupFee x N R w g≤
    Spot.Tariff.overhead N+feeAll x R w (height g) N (population x).length:=by
  unfold setupFee through feeStart debit doubleFee Spot.Tariff.overhead;omega

theorem equipped (sort:SortAt tab b pc prog) (write:WriteAt b (orderDone tab pc) prog)
    (ready:ReadyClock sc u x)
    (initial:Origin σ D N (shift D N) (grand u) tab x A.name)
    (base:Deck.Given γ B D N x.line A.name)
    (old:Deck.Result γ σ D N (shift D N) x.line A.name)
    (len:(task x).xs.length≤6*grand u)
    (q:Quoted sc u x A H dec m R w K (shift D N) N V M L U)
    (prices:Panel H V M m R w K L U (rows (shift D N) N))
    (here:σ.pc.val=pc) (lo:Arena.Low σ n)
    (before:Arena.Shown C control tab N D X γ stage)
    (start:Start prog u (pack control X (preparedAt tab pc)) n)
    (buf:Buffer tab S N z D X) (space:D+120*N≤X.ix (header tab+1))
    (room:Small b (n+setupFee x N R w (grand u))):
    ∃τ Y j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) j ∧ j≤setupFee x N R w (grand u) ∧
      τ.pc.val=preparedAt tab pc ∧ Settled γ τ D N ∧ Scratch.Washed H Y ∧
      Panel Y V M m R w K L U (rows (shift D N) N) ∧
      let Z:=liftTape X τ
      lower b C (pack control Z (preparedAt tab pc))=τ ∧
      Start prog u (pack control Z (preparedAt tab pc)) (n+j) ∧ Buffer tab S N z D Z ∧
      D+120*N≤Z.ix (header tab+1) ∧ Cabinet Z x b (n+j) D N (shift D N) A:=by
  have low:=initial.lowest
  have cap:=initial.small
  have bound:D+120*N≤n:=Nat.le_trans space (start.moves.2 _)
  have sz:=initial.atlas.small
  unfold setupFee at room
  obtain ⟨δ,Y,j,r,le,p,stock,clear,a⟩:=
    sortAll (C:=C) (I:=I) sort ready initial len (Spot.distribute q) here lo start.prog (room.down (by omega))
  obtain ⟨τ,k,t,v,lim,last,done,clean,h⟩:=
    produce (C:=C) (I:=I) (H:=Y) write initial base old stock p a
      (Nat.le_trans start.prog (by omega)) (room.down (by omega))
  have lt:n≤n+(j+k):=Nat.le_add_right _ _
  have grown:Start prog u (pack control X (preparedAt tab pc)) (n+(j+k)):=
    ⟨⟨start.moves.1.trans lt,fun i=>(start.moves.2 i).trans lt⟩,start.prog.trans lt,start.rows.trans lt,
      start.pairs.trans lt,start.columns.trans lt⟩
  rw [Nat.add_assoc] at h
  obtain ⟨lowered,pre,field⟩:=Arena.unpack (clean.shown space before h) last grown buf
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have top:=initial.low
  have st:=initial.pos
  have hp:Small b (header tab+1):=cap.down (by omega)
  have doneHeader:(liftTape X τ).ix (header tab+1)=X.ix (header tab+1):=
    (tapeWord _ _ hp).trans ((clean.words _ hp (by unfold reserved;omega)).trans
      (before.keep _ hp (by unfold Arena.pinned;omega)))
  exact ⟨τ,Y,_,r.append v,by unfold setupFee;omega,last,clean,clear,
    ⟨clear.stateOf prices.tags (cap.down (by omega)),prices.max,prices.room⟩,lowered,pre,field,
    by rw [doneHeader];exact space,done.cabinet clean initial base old (by omega) (bound.trans lt) X⟩

#print axioms equipped
end WordAudit.Clock.Agenda.Send
