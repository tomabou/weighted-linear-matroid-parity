import WordSpotChoice
import WordSpotDeckGate
import WordSpotSource
import WordHighRooted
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
  {stage:Nat} {β:State b f}

open FieldCPU.Repair.Reseat (At placeLen)
open FieldCPU.Repair.Reseat
open WordAudit.Foreign.Weave (emit width span)
variable {extra:List Code}

def marshal (tab:TensorBlocks.Table) (pc:Nat):List Code:=
  let l:=loadedPc pc
  let s:=endPc tab l
  let a:=orderDone tab l
  emit entrance pc ++ (Deck.code (pc+width entrance) ++
  (emit (relay park) l ++ (emit (Raw.script (header tab)) (ask l) ++
  (emit (relay align) (prepare tab l) ++
  (emit (Primer.script (header tab)) (prime tab l) ++
  (imageAll s ++ (emit (relay reset) (sortedHere tab l) ++
  (emit bothCode a ++ (Deck.Back.code (backPc a) ++
  (emit (relay undo) (undoPc a) ++ emit (relay undoZero) (preparedAt tab l)))))))))))

theorem imageCount (pc:Nat):pc+(imageAll pc).length=settledPcAll pc:=by
  simp only [imageAll,List.length_append,sizeLaneAll,LabelMap.code,WordAudit.Foreign.Weave.span]
  rw [show (Strip.code (LabelMap.loadPc (tunedPcAll pc)) (LabelMap.finishPc (tunedPcAll pc))).length=25 by rfl]
  unfold settledPcAll LabelMap.nextPc LabelMap.finishPc LabelMap.loadPc tunedPcAll exitPcAll
    squeezePcAll controlPcAll agendaPcAll gatePcAll
  omega

theorem marshalCount (tab:TensorBlocks.Table) (pc:Nat):(pc+(marshal tab pc).length)=gatePc tab pc:=by
  simp only [marshal,List.length_append,WordAudit.Foreign.Weave.span]
  rw [show (Deck.code (pc+width entrance)).length=28 by rfl,
    show (Deck.Back.code (backPc (orderDone tab (loadedPc pc)))).length=12 by rfl]
  have h:=imageCount (endPc tab (loadedPc pc))
  unfold gatePc preparedAt exitPc undoPc backPc orderDone sortedHere
  unfold endPc prime prepare ask loadedPc at *
  omega

theorem firstOff {t tail:List Code} {m:Nat} (s:At pc (t++tail) prog)
    (sz:Small b (pc+(t++tail).length)) (l:t.length=m):
    Lines b pc t prog ∧ At (pc+m) tail prog ∧ Small b (pc+m+tail.length):=by
  rw [List.length_append,l,←Nat.add_assoc] at sz
  have f:=s.split l
  exact ⟨f.1.lines l (sz.down (Nat.le_add_right _ _)),f.2,sz⟩

theorem marshaled (site:At pc (marshal tab pc) prog) (size:Small b (gatePc tab pc)):
    GateAt tab b pc prog:=by
  rw [←marshalCount] at size
  dsimp only [marshal] at site size
  obtain ⟨a,sa,wa⟩:=firstOff site size (WordAudit.Foreign.Weave.span ..)
  obtain ⟨b',sb,wb⟩:=firstOff sa wa (m:=28) rfl
  obtain ⟨c,sc,wc⟩:=firstOff sb wb (WordAudit.Foreign.Weave.span ..)
  obtain ⟨d,sd,wd⟩:=firstOff sc wc (WordAudit.Foreign.Weave.span ..)
  obtain ⟨e,se,we⟩:=firstOff sd wd (WordAudit.Foreign.Weave.span ..)
  obtain ⟨f,sf,wf⟩:=firstOff se we (WordAudit.Foreign.Weave.span ..)
  obtain ⟨_,sg,wg⟩:=firstOff sf wf rfl
  obtain ⟨g,_⟩:=sf.split rfl
  rw [show pc+width entrance+28+width (relay park)+width (Raw.script (header tab))+width (relay align)+
      width (Primer.script (header tab))=endPc tab (loadedPc pc) by rfl,imageCount] at sg wg
  have cg:=wg.down (Nat.le_add_right _ _)
  obtain ⟨h,sh,wh⟩:=firstOff sg wg (WordAudit.Foreign.Weave.span ..)
  obtain ⟨i,si,wi⟩:=firstOff sh wh (WordAudit.Foreign.Weave.span ..)
  obtain ⟨j,sj,wj⟩:=firstOff si wi (m:=12) rfl
  have ck:=wj.down (Nat.le_add_right _ _)
  obtain ⟨k,sk,wk⟩:=firstOff sj wj (WordAudit.Foreign.Weave.span ..)
  exact ⟨a,b',⟨⟨c,d,e,f⟩,g,cg,h⟩,⟨i,j,k,ck⟩,sk.lines rfl wk⟩

#print axioms marshaled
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
  {stage:Nat} {β:State b f}

open FieldCPU.Repair.Reseat (At placeLen)
open WordAudit.Foreign.Weave (emit width span)
variable {extra:List Code}

open RollKernel (Recipe)
open Consult.Track (pins readNames)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {lane:Bool} {ret out dest:Nat}
def bootPc (lane:Bool) (pc:Nat):=pc+(StencilCode.size (Spot.loadCode lane)+1)
def returnPc (recipe:Recipe .rect (2*k) (4*k+1)) (lane:Bool) (pc:Nat):=
  bootPc lane pc+62+(StencilCode.size (StencilRawRead.cmd recipe.tab)+1)
def restPc (recipe:Recipe .rect (2*k) (4*k+1)) (lane:Bool) (pc:Nat):=returnPc recipe lane pc+7

def invoke (recipe:Recipe .rect (2*k) (4*k+1)) (lane:Bool) (pc dest:Nat):List Code:=
  let g:=bootPc lane pc
  let r:=returnPc recipe lane pc
  FieldCPU.place (Spot.loadCode lane) pc g ++
  Consult.save ++ Consult.lead (g+23) (r+2) ++ Consult.save ++ Consult.repeatAt (g+5) ++
  Spot.ins (g+23) (g+19) (g+36) ++ [Consult.Alias.readHeader] ++ Consult.gate (g+37) (g+19) ++
  pins ++ Consult.stepTo (g+44) ++ readNames ++ Consult.restore ++
  FieldCPU.place (StencilRawRead.cmd recipe.tab) (g+62) r ++
  [.ordinary (.iszero (.reg 1) (g+14))] ++ [.ordinary (.jump dest)] ++ Consult.restore

theorem invokeLen (recipe:Recipe .rect (2*k) (4*k+1)) (lane:Bool) (pc dest:Nat):
    pc+(invoke recipe lane pc dest).length=restPc recipe lane pc:=by
  simp only [invoke,List.length_append,placeLen]
  change pc+((StencilCode.size (Spot.loadCode lane)+1)+5+9+5+4+13+1+3+4+11+2+5+
    (StencilCode.size (StencilRawRead.cmd recipe.tab)+1)+1+1+5)=_
  unfold restPc returnPc bootPc
  omega

theorem wings (site:At pc (invoke recipe lane pc dest) prog) (cap:Small b (restPc recipe lane pc))
    (size:restPc recipe lane pc≤n):
    ProbeAt recipe lane b pc (returnPc recipe lane pc) (restPc recipe lane pc) prog n ∧
    Lines b (returnPc recipe lane pc+1) [.ordinary (.jump dest)] prog:=by
  let g:=bootPc lane pc
  let r:=returnPc recipe lane pc
  have ge:g+62≤r:=Nat.le_add_right _ _
  have low:Small b (g+62):=cap.down (ge.trans (Nat.le_add_right _ _))
  have w (j:Nat) (l:j≤62):Small b (g+j):=low.down (Nat.add_le_add_left l _)
  have e (j:Nat) (l:j≤7):Small b (r+j):=cap.down (Nat.add_le_add_left l _)
  simp only [invoke,List.append_assoc] at site
  have a:=site.split (placeLen ..)
  have b':=a.2.split (n:=5) rfl
  have c:=b'.2.split (n:=9) rfl
  have d:=c.2.split (n:=5) rfl
  have f:=d.2.split (n:=4) rfl
  have h:=f.2.split (n:=13) rfl
  have i:=h.2.split (n:=1) rfl
  have j:=i.2.split (n:=3) rfl
  have k:=j.2.split (n:=4) rfl
  have l:=k.2.split (n:=11) rfl
  have m:=l.2.split (n:=2) rfl
  have p:=m.2.split (n:=5) rfl
  have q:=p.2.split (placeLen ..)
  have s:=q.2.split (n:=1) rfl
  have t:=s.2.split (n:=1) rfl
  have search:=h.1.lines (n:=13) rfl (w 36 (by decide))
  have rest:r+7≤n:=size
  refine ⟨⟨?_⟩,t.1.lines (n:=1) rfl (e 2 (by decide))⟩
  obtain ⟨front,tail,hp,eq⟩:=a.1
  refine ⟨front,tail,g,g+23,g+36,g+14,r+2,hp.symm,rfl,?_,?_,
    b'.1.lines (n:=5) rfl (w 5 (by decide)),
    ⟨w 35 (by decide),w 19 (by decide),w 36 (by decide),search.line⟩,
    t.2.lines (n:=5) rfl (e 7 (by decide)),by omega,by omega,by omega,size⟩
  · unfold g;rw [eq,FieldCPU.link,List.append_assoc,hp]
  exact ⟨w 23 (by decide),⟨w 19 (by decide),i.1.lines (n:=1) rfl (w 37 (by decide)),
    j.1.lines (n:=3) rfl (w 40 (by decide)),k.1.lines (n:=4) rfl (w 44 (by decide)),
    l.1.lines (n:=11) rfl (w 55 (by decide)),m.1.lines (n:=2) rfl (w 57 (by decide)),
    p.1.lines (n:=5) rfl (w 62 (by decide)),q.1.site,s.1.lines (n:=1) rfl (e 1 (by decide)),
    low.down (by omega),w 14 (by decide)⟩,c.1.lines (n:=9) rfl (w 14 (by decide)),
    d.1.lines (n:=5) rfl (w 19 (by decide)),f.1.lines (n:=4) rfl (w 23 (by decide)),
    low.down (by omega),e 2 (by decide)⟩

#print axioms wings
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

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)
variable {dest:Nat}
open WordBootAuxCPU (atPC jumpAt)

def relayPc (recipe:Recipe .rect (2*k) (4*k+1)) (pc:Nat):=restPc recipe true (gatePc recipe.tab pc)
def closedPc (recipe:Recipe .rect (2*k) (4*k+1)) (pc:Nat):=restPc recipe false (relayPc recipe pc)
def hitPc (recipe:Recipe .rect (2*k) (4*k+1)) (pc:Nat):=returnPc recipe true (gatePc recipe.tab pc)
def risePc (recipe:Recipe .rect (2*k) (4*k+1)) (pc:Nat):=returnPc recipe false (relayPc recipe pc)

def driver (recipe:Recipe .rect (2*k) (4*k+1)) (pc meet rise:Nat):List Code:=
  marshal recipe.tab pc ++
    (invoke recipe true (gatePc recipe.tab pc) meet ++ invoke recipe false (relayPc recipe pc) rise)

theorem driverLen (recipe:Recipe .rect (2*k) (4*k+1)) (pc meet rise:Nat):
    pc+(driver recipe pc meet rise).length=closedPc recipe pc:=by
  rw [driver,List.length_append,List.length_append,←Nat.add_assoc,marshalCount,
    ←Nat.add_assoc,invokeLen]
  exact invokeLen recipe false (relayPc recipe pc) rise

theorem placedDriver (site:At pc (driver recipe pc meet rise) prog)
    (size:closedPc recipe pc≤n) (sm:Small b n):
    GateAt recipe.tab b pc prog ∧
    ProbeAt recipe true b (gatePc recipe.tab pc) (hitPc recipe pc) (relayPc recipe pc) prog n ∧
    ProbeAt recipe false b (relayPc recipe pc) (risePc recipe pc) (closedPc recipe pc) prog n ∧
    Lines b (hitPc recipe pc+1) [.ordinary (.jump meet)] prog ∧
    Lines b (risePc recipe pc+1) [.ordinary (.jump rise)] prog:=by
  have s:gatePc recipe.tab pc≤relayPc recipe pc:=by
    unfold relayPc;rw [←invokeLen _ _ _ meet];omega
  have t:relayPc recipe pc≤closedPc recipe pc:=by
    unfold closedPc;rw [←invokeLen _ _ _ rise];omega
  unfold driver at site
  have w:=site.split rfl
  rw [marshalCount] at w
  have v:=w.2.split rfl
  rw [invokeLen] at v
  obtain ⟨a,c⟩:=wings v.1 (sm.down (t.trans size)) (t.trans size)
  obtain ⟨d,e⟩:=wings v.2 (sm.down size) size
  exact ⟨marshaled w.1 (sm.down (s.trans (t.trans size))),a,d,c,e⟩

def readyPc (x:Sheet F P) (meet rise quiet:Nat):=
  if x.line.desk.meet.isSome then meet else if x.line.desk.discover.isSome then rise else quiet

theorem playJump (l:Lines b pc [.ordinary (.jump dest)] prog)
    (r:Run C I prog ⟨σ,H⟩ (.step (FieldCPU.state C J (pack control Z pc))) j):
    Run C I prog ⟨σ,H⟩ (.step (FieldCPU.state C J (pack control Z dest))) (j+1):=by
  have mov:=jumpAt (C:=C) (I:=I) (σ:=lower b C (pack control Z pc)) (H:=J) (dest:=dest)
    (l.cap.down (show pc≤pc+1 by omega)) (l.line 0 (by change 0<1;decide))
  exact r.append (.one mov)

theorem deliver (l:Lines b (i+1) [.ordinary (.jump meet)] prog)
    (p:Lines b (k+1) [.ordinary (.jump rise)] prog)
    (r:Run C I prog ⟨σ,H⟩ (.step (FieldCPU.state C J (pack control Z (actionPc x i k quiet)))) j):
    ∃c,Run C I prog ⟨σ,H⟩ (.step (FieldCPU.state C J (pack control Z (readyPc x meet rise quiet)))) c ∧
      c≤j+1:=by
  unfold actionPc afterRole at r
  unfold readyPc
  split
  next m=>rw [ite_eq_left m] at r;exact ⟨_,playJump l r,Nat.le_refl _⟩
  next m=>
    rw [ite_eq_right m] at r
    split
    next h=>rw [ite_eq_left h] at r;exact ⟨_,playJump p r,Nat.le_refl _⟩
    next h=>rw [ite_eq_right h] at r;exact ⟨_,r,Nat.le_add_right _ _⟩

#print axioms placedDriver
#print axioms deliver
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

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)

theorem drive (posted₀:Posted recipe.tab u sc x name S X H n top Q V M D₀ m K L U A)
    (root:Rooted recipe.tab sc u x V M m H) (weights:Ix b→Word b)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (start:Start prog u (pack control X pc) n)
    (hi:directory recipe.tab u.n+120*physical u.n≤X.ix (header recipe.tab+1))
    (atlas:Shelf.Atlas σ (directory recipe.tab u.n) (physical u.n) (grand u))
    (set₁:index σ 17=directory recipe.tab u.n+11*physical u.n) (set₂:index σ 19=physical u.n)
    (set₃:index σ 20=shift (directory recipe.tab u.n) (physical u.n))
    (pos:σ.pc.val=pc)
    (site:At pc (driver recipe pc meet rise) prog)
    (fit:closedPc recipe pc≤n) (yes:meet≤n) (no:rise≤n)
    (room:Small b (n+tripMax recipe u x)):
    let D:=directory recipe.tab u.n
    let N:=physical u.n
    let dest:=readyPc x meet rise (closedPc recipe pc)
    ∃J Z j z,Run C (env C u weights) prog ⟨σ,H⟩
        (.step (FieldCPU.state C J (pack control Z dest))) j ∧ j≤tripFee recipe u x+1 ∧
      n≤z ∧ z≤n+tripMax recipe u x ∧
      Buffer recipe.tab S N (FiveBound.width u.n) D Z ∧
      (∀i,surviving D N i→Z.ix i=X.ix i) ∧ D+120*N≤Z.ix (header recipe.tab+1) ∧
      Start prog u (pack control Z dest) z ∧ J.main .gram=H.main .gram ∧
      Roots J x name Z z (selected x) ∧
      Shelf.Atlas (lower b C (pack control Z dest)) D N (grand u) ∧
      Display C control Z (lower b C (pack control Z dest)) z ∧
      Remaining recipe.tab u sc x name S Z J z top Q V M D₀ m K L U:=by
  have sm:Small b n:=room.down (by omega)
  obtain ⟨site,plus,idle,l,v⟩:=placedDriver site fit sm
  have a:gatePc recipe.tab pc≤relayPc recipe pc:=by
    unfold relayPc;rw [←invokeLen _ _ _ meet];omega
  have t:relayPc recipe pc≤closedPc recipe pc:=by
    unfold closedPc;rw [←invokeLen _ _ _ rise];omega
  have pre:Start prog u (pack control X (gatePc recipe.tab pc)) n:=
    ⟨⟨a.trans (t.trans fit),start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  obtain ⟨B,Z,j,z,r,c,lo,sz,buf,keep,high,post,g,pins,at₁,fr⟩:=
    round posted₀ root weights d₀ bf pre hi atlas set₁ set₂ set₃ pos site plus idle room
  obtain ⟨k,ev,le⟩:=deliver l v r
  have last:readyPc x meet rise (closedPc recipe pc)≤z:=by
    unfold readyPc;split<;>try split
    all_goals omega
  have done:Start prog u (pack control Z (readyPc x meet rise (closedPc recipe pc))) z:=
    ⟨⟨last,post.moves.2⟩,post.prog,post.rows,post.pairs,post.columns⟩
  exact ⟨B,Z,k,z,ev,by omega,lo,sz,buf,keep,high,done,g,pins,
    at₁.keep (fun _ _ _=>rfl), Spot.lowered C done (room.down sz) _,fr⟩

#print axioms drive
end WordAudit.Clock.Agenda.Send
