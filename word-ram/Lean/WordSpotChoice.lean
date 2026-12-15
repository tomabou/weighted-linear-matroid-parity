import WordSpotPortal
import WordGiftPosted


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

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

theorem posted (r:Posted tab u sc x name S X H n top Q V M D₀ m K L U A)
    (d:Consult.Display C control X σ n)
    (bf:Buffer tab S (physical u.n) z (directory tab u.n) X)
    (head:X.ix (header tab)=physical u.n)
    (start:Start prog u (pack control X pc) n)
    (hi:directory tab u.n+120*physical u.n≤X.ix (header tab+1)) (cap:Small b n)
    (atlas:Shelf.Atlas σ (directory tab u.n) (physical u.n) (grand u))
    (set₁:index σ 17=directory tab u.n+11*physical u.n) (set₂:index σ 19=physical u.n)
    (set₃:index σ 20=shift (directory tab u.n) (physical u.n)):
    let D:=directory tab u.n
    let N:=physical u.n
    Admission σ H X D N (grand u) tab x A.name ∧ Arena.Low σ n ∧ Arena.Shown C control tab N D X σ n ∧
    ReadyClock sc u x ∧ Panel H V M m (highRows u) (highWidth u) K L U (rows (shift D N) N):=by
  let D:=directory tab u.n
  let N:=physical u.n
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have low:header tab+5≤D:=by unfold D directory;omega
  have bound:3*N≤D:=by unfold D N directory physical;omega
  have sm:Small b (D+120*N):=cap.down (Nat.le_trans hi (start.moves.2 _))
  have ok:0<N:=by have:=atlas.okay;have:=atlas.small;unfold N;omega
  have fixed (i:Nat) (l:27≤i) (v:i≤D+120*N):index σ i=X.ix i:=
    d.fixed _ (sm.down v) (.inr (.inr l))
  have on:OnHeader σ X D N:=fun i l v=>fixed i (by omega) (by omega)
  have pre:=r.post
  have enabled:=pre.en
  obtain ⟨ready,_,_,_,_,act⟩:=enabled.reached.authorized
  have q:=r.quoted.equipped true true
  have a:Arena.Low σ n:=by
    intro i
    have e:index σ i.val=↑(σ.ix i):=by unfold Probe.index;rw [show idx b i.val=i from Fin.ext (idx_eq i.isLt)]
    rw [←e]
    by_cases h:i.val<27
    · exact d.low i.val h
    rw [d.fixed _ i.isLt (.inr (.inr (by omega)))]
    exact start.moves.2 _
  have rd:ReadyClock sc u x:=⟨ready,WordRelative.Signed.reached enabled.big enabled.even enabled.legal enabled.reached⟩
  refine ⟨?_,a,⟨?_,d.data,d.out,fun _ _=>a _⟩,rd,r.tags,q.size,q.room⟩
  · rw [r.names]
    have arch:=pre.archive
    have ev:=enabled.even
    have len: x.line.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded act).2
    refine ⟨sm,low,bound,?_,(fixed _ (by omega) (by omega)).trans head,
      (d.fixed _ (sm.down (by omega)) (.inl (by decide))).trans bf.live.factors.dim,
      ⟨u.g,u.m/2,(fixed _ (by omega) (by omega)).trans arch.1,
        (fixed _ (by omega) (by omega)).trans arch.2,by unfold grand ParityPriceDigits.count;omega⟩,
        atlas,⟨set₁,set₂,set₃⟩,⟨_,pre.dir⟩,on,?_,r.loaded.1,len⟩
    · rw [fixed _ (by omega) (by omega)];exact bf.ptr.symm
    have lim (i) (mi:i∈x.line.desk.shelf.axes):name i<N:=Nat.lt_of_lt_of_le (pre.model.lt _ mi) pre.small
    have p:=pre.dir
    refine ⟨Nat.le_trans (by decide) p.lo,sm.down (by omega),lim,?_,?_⟩
    · intro i mi
      have l:=lim i mi
      rw [on _ (by unfold Pane.address;omega) (by unfold Pane.address;omega),
        on _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
      obtain ⟨f,data,uses⟩:=r.flags.role
      have v:=data i ((WordOrbit.Packed.high enabled.legal enabled.reached).2 i mi)
      rw [uses i mi] at v
      exact ⟨⟨(r.decoded i mi).inv,v.1,v.2.2⟩,(p.hdr i mi).row,(p.hdr i mi).label⟩
    intro i m miss
    exact (on _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)).trans (p.absent _ m miss)
  intro i si pin
  exact d.fixed i si (by unfold Arena.pinned at pin;unfold StencilQuiet.Fixed;omega)

#print axioms posted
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

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

structure ProbeAt (recipe:Recipe .rect (2*k) (4*k+1)) (lane:Bool) (b pc ret out:Nat)
    (prog:List Code) (n:Nat):Prop where
  place:∃(front back:List Code) (gate start hit empty exit:Nat),
    front.length=pc ∧ exit+5=out ∧
    prog=FieldCPU.link front (Spot.loadCode lane) gate back ∧
    Consult.Track.Live.Sequence recipe b (gate+5) start hit empty ret exit prog ∧
    Lines b gate Consult.save prog ∧ Spot.Placed b start (empty+5) hit prog ∧
    Lines b exit Consult.restore prog ∧ hit+26≤n ∧ gate≤n ∧ ret+1≤n ∧ out≤n

def afterRole (v:Option (Nat×Nat)) (ret out:Nat):Nat:=if v.isSome then ret+1 else out

def allowance (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x:Sheet F P) (lane:Bool) (d:Nat):=
   18+Consult.Build.fee d (population x).length+(x.line.desk.domain (kind lane)).length*Consult.bump recipe u

theorem roundTrip (en:Enabled tab sc u x) (lane:Bool)
    (weights:Ix b→Word b)
    (loc:ProbeAt recipe lane b pc ret out prog n)
    (size:(population x).length<2^d)
    (model:WordField.Model x.line A.name top S) (fit:top≤physical u.n)
    (q:Quoted sc u x A stock dec m R w K p (physical u.n) V M L U)
    (bank:Panel H V M m R w K L U (rows p (physical u.n)))
    (cab:Cabinet X x b n D (physical u.n) p A)
    (pre:Start prog u (pack control X pc) n)
    (room:Small b (n+allowance recipe u x lane d))
    (buf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) D X)
    (head:header recipe.tab≤D)
    (space:D+120*physical u.n≤X.ix (header recipe.tab+1)):
    let N:=physical u.n
    let v:=x.line.desk.probe (kind lane)
    let t:=n+allowance recipe u x lane d
    let nextPc:=afterRole v ret out
    ∃J Z j,Run C (env C u weights) prog (FieldCPU.state C H (pack control X pc))
        (.step (FieldCPU.state C J (pack control Z nextPc))) j ∧ j≤Spot.fee recipe u x lane d R w + 5 ∧
      Panel J V M m R w K L U (rows p N) ∧ Buffer recipe.tab S N (FiveBound.width u.n) D Z ∧
      (∀i,high D N i→Z.ix i=X.ix i) ∧ D+120*N≤Z.ix (header recipe.tab+1) ∧
      Start prog u (pack control Z nextPc) t ∧ J.main .gram=H.main .gram ∧
      Roots J x A.name Z t v ∧ Cabinet Z x b t D N p A:=by
  obtain ⟨front,tail,gate,s,hit,empty,exit,eq,eff,code,seq,loop₀,site,restore,hg,gt,rt,tg⟩:=loc.place
  subst pc
  let N:=physical u.n
  let v:=x.line.desk.probe (kind lane)
  let t:=n+allowance recipe u x lane d
  let dest:=afterRole v ret out
  have lt:n≤t:=Nat.le_add_right _ _
  have h₀:49≤header recipe.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have lo:=cab.hi
  have sm:Small b 26:=room.down (by omega)
  obtain ⟨τ,J,Y,j,z,r,c,sz,panel,bf,keep,up,start,stop,gr,roots⟩:=
    Spot.online (C:=C) en lane weights code seq loop₀ site size model fit q bank cab pre hg gt
      (by unfold allowance at room;rw [←Nat.add_assoc] at room;exact room) buf head space
  have le:z≤t:=by unfold t allowance;omega
  have last:∃υ j', Run C (env C u weights) prog (FieldCPU.state C H (pack control X front.length))
     (.step ⟨υ,J⟩) j' ∧ j'≤Spot.fee recipe u x lane d R w + 5 ∧ υ.pc.val=dest ∧ Display C control Y υ z:=by
    change Stops C control Y v z ret exit τ at stop
    unfold dest afterRole
    cases e:v with
    | none=>
      rw [e] at stop
      obtain ⟨υ,a,b,d₀,_⟩:=Consult.back (I:=env C u weights) (H:=J) restore sm stop.2 stop.1
      exact ⟨υ,_,r.append a,by omega,by simpa [eff] using b,d₀⟩
    | some p=>
      rw [e] at stop
      exact ⟨τ,j,r,by omega,stop.1,stop.2⟩
  obtain ⟨υ,j',run,bill,pos,disp⟩:=last
  have destBound:dest≤t:=by unfold dest afterRole;split<;>omega
  have st:Start prog u (pack control Y dest) t:=
    ⟨⟨destBound,fun i=>(start.moves.2 i).trans le⟩,start.prog.trans le,start.rows.trans le,
      start.pairs.trans le,start.columns.trans le⟩
  have disp:Display C control Y υ t:=
    ⟨disp.fixed,disp.data,disp.out,fun i h=>(disp.low _ h).trans le⟩
  obtain ⟨e,post,fin,_⟩:=Consult.reloaded disp sm pos st bf
  let Z:=Consult.reload Y υ
  change lower b C (pack control Z dest)=υ at e
  have eq (i) (h:27≤i):Z.ix i=Y.ix i:=ite_eq_right (by omega)
  have keep' (i) (h:high D N i):Z.ix i=X.ix i:=(eq i (by unfold high at h;omega)).trans (keep i h)
  refine ⟨J,Z,_,?_,bill,panel,fin,keep',?_,post,gr,?_,cab.move lt keep'⟩
  · change Run _ _ _ _ (.step ⟨lower b C (pack control Z dest),J⟩) _
    rw [e];exact run
  · rw [eq _ (by omega)];exact up
  intro i j h
  obtain ⟨u,v,q,a,b⟩:=roots i j h
  exact ⟨u,v,q.grow le eq,a,b⟩

#print axioms roundTrip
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

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

theorem ProbeAt.grow (h:ProbeAt recipe lane b pc ret out prog n) (le:n≤stage):
    ProbeAt recipe lane b pc ret out prog stage:=by
  obtain ⟨a,c,o,k,y,q,g,t,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄⟩:=h.place
  exact ⟨a,c,o,k,y,q,g,t,h₁,h₂,h₃,h₄,h₅,h₆,t₁.trans le,t₂.trans le,t₃.trans le,t₄.trans le⟩

def selected (x:Sheet F P):=x.line.desk.meet.or x.line.desk.discover
def actionPc (x:Sheet F P) (meet rise quiet:Nat):=
  if x.line.desk.meet.isSome then meet+1 else afterRole x.line.desk.discover rise quiet
def slack (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x:Sheet F P) (d:Nat):=allowance recipe u x true d + allowance recipe u x false d
def playFee (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x:Sheet F P) (d R w:Nat):=Spot.fee recipe u x true d R w + Spot.fee recipe u x false d R w + 10

variable {meet rise quiet mid:Nat}

theorem priority (en:Enabled tab sc u x) (weights:Ix b→Word b)
    (plus:ProbeAt recipe true b pc meet mid prog n)
    (idle:ProbeAt recipe false b mid rise quiet prog n)
    (size:(population x).length<2^d)
    (model:WordField.Model x.line A.name top S) (fit:top≤physical u.n)
    (q:Quoted sc u x A stock dec m R w K p (physical u.n) V M L U)
    (bank:Panel H V M m R w K L U (rows p (physical u.n)))
    (cab:Cabinet X x b n D (physical u.n) p A)
    (pre:Start prog u (pack control X pc) n)
    (room:Small b (n+slack recipe u x d))
    (buf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) D X)
    (head:header recipe.tab≤D)
    (space:D+120*physical u.n≤X.ix (header recipe.tab+1)):
    let N:=physical u.n
    let t:=n+slack recipe u x d
    let dest:=actionPc x meet rise quiet
    ∃J Z j,Run C (env C u weights) prog (FieldCPU.state C H (pack control X pc))
        (.step (FieldCPU.state C J (pack control Z dest))) j ∧ j≤playFee recipe u x d R w ∧
      Panel J V M m R w K L U (rows p N) ∧ Buffer recipe.tab S N (FiveBound.width u.n) D Z ∧
      (∀i,high D N i→Z.ix i=X.ix i) ∧ D+120*N≤Z.ix (header recipe.tab+1) ∧
      Start prog u (pack control Z dest) t ∧ J.main .gram=H.main .gram ∧
      Roots J x A.name Z t (selected x):=by
  unfold slack at room
  rw [←Nat.add_assoc] at room
  obtain ⟨J,Y,c,r,c₁,p₁,b₁,k₁,u₁,s₁,g₁,h₁,st₁⟩:=
    roundTrip (C:=C) en true weights plus size model fit q bank cab pre
      (room.down (Nat.le_add_right _ _)) buf head space
  have e:x.line.desk.probe (kind true)=x.line.desk.meet:=rfl
  rw [e] at r s₁ h₁
  dsimp only [selected,actionPc,slack]
  rw [←Nat.add_assoc]
  cases h:x.line.desk.meet with
  | none=>
    rw [h] at r s₁
    obtain ⟨B,Z,t,r₂,c₂,p₂,b₂,k₂,u₂,s₂,g₂,h₂,_⟩:=
      roundTrip (C:=C) en false weights (idle.grow (Nat.le_add_right _ _)) size model fit
        q p₁ st₁ s₁ room b₁ head u₁
    exact ⟨B,Z,_,r.append r₂,by unfold playFee;omega,p₂,b₂,fun i h=>(k₂ i h).trans (k₁ _ h),
      u₂,s₂,g₂.trans g₁,h₂⟩
  | some pair=>
    rw [h] at r s₁ h₁
    refine ⟨J,Y,_,r,by unfold playFee;omega,p₁,b₁,k₁,u₁,?_,g₁,?_⟩
    · have le:=Nat.le_add_right (n+allowance recipe u x true d) (allowance recipe u x false d)
      exact ⟨⟨s₁.moves.1.trans le,fun i=>(s₁.moves.2 i).trans le⟩,s₁.prog.trans le,s₁.rows.trans le,
        s₁.pairs.trans le,s₁.columns.trans le⟩
    intro i j hit
    obtain ⟨a,b,g,l,m⟩:=h₁ i j hit
    exact ⟨a,b,g.grow (Nat.le_add_right _ _) (fun _ _=>rfl),l,m⟩

#print axioms priority
end WordAudit.Clock.Agenda.Send
