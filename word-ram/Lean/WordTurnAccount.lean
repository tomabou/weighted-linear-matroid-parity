import WordTurnHigh
import WordTurnDirect
import WordGrowRoute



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


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

open Consult.Track.Flow (target Directed motionWeak cannotFuse PreparedWeak projectionWeak
  rankToMove resumeRankWeak turnPaid turnSmall turnBase turnAt turnLen turnToLoop Inside
  renew menu rotateFee)
open Portal.Track (fullProgram)
variable {newPc afterPc:Nat} {back:List Code}
set_option maxHeartbeats 2100000

structure Others (r:Recipe .rect (2*k) (4*k+1))
    (C:Codec F f) (weights:Ix b→Word b) (prog:List Code) (sc:Scalars P)
    (u:ParityCode.Input F P) (front:List Code) (ex:FieldCPU.Joined.Exits)
    (exit alt pc meet K:Nat) (extra:Invoice F P→Nat) (baseHi reserve service:Nat) (bank:Sheet F P→Nat) : Prop where
  quiet:∀{x y:Sheet F P} {ok:Ready sc u x} {D E:PortLedger.Record}
    {cost:Bill} {event:WordAudit.Tick F P} {pay:Slip} {price:ParityPrice.Lex P}
    {control:Ctrl F P} {X:RollCode.Tape F} {J:File b} {name:Nat→Nat} {S:FiveStore.Store F}
    {Q:Consult.Roster.Slots} {V:Store} {M:Nat→Int} {D₀ L U:Nat→Nat} {z top m:Nat},
    let inv:Invoice F P:=⟨pay,event,price⟩
    let budget:=netFee r u x y (extra inv)+(service+bank x-bank y)
    Tracked u x D → ok.step=some y → Debit ok D y E cost → Issued u x cost D E event →
    Actual sc u x y cost pay → reward D+2*pay.hide.length≤reward E → Flux x y cost price →
    Dock C prog r.tab u sc x control X (closedPc r (probePc r.tab pc)+3) J name S Q V M D₀ L U z top m K →
    baseHi≤X.ix (header r.tab+1) → WordOrbit.Address.Room u D top → m≤baseAt r.tab u.n → m+1+addRows x y≤hardMax u →
    Small b (z+budget+wordCap r u.n+reserve) →
    x.line.desk.meet=none → x.line.desk.discover=none →
    ∀{A G}, Quiet r.tab sc u x name J G A V M L U m K →
    FinishAt r C (env C u weights) prog sc u pc K y D E (FieldCPU.state C J (pack control X (closedPc r (probePc r.tab pc)+3))) z (FiveStore.width S) (m+1+addRows x y) budget baseHi reserve
  fuse:∀{x y:Sheet F P} {ok:Ready sc u x} {D E:PortLedger.Record}
    {cost:Bill} {event:WordAudit.Tick F P} {pay:Slip} {price:ParityPrice.Lex P}
    {control:Ctrl F P} {X:RollCode.Tape F} {J:File b} {name:Nat→Nat} {S:FiveStore.Store F}
    {Q:Consult.Roster.Slots} {V:Store} {M:Nat→Int} {D₀ L U:Nat→Nat} {z top m:Nat},
    let inv:Invoice F P:=⟨pay,event,price⟩
    let budget:=netFee r u x y (extra inv)
    let field:=lower b C (pack control X meet)
    Tracked u x D → ok.step=some y → Debit ok D y E cost → Issued u x cost D E event →
    Actual sc u x y cost pay → reward D+2*pay.hide.length≤reward E → Flux x y cost price →
    Dock C prog r.tab u sc x control X meet J name S Q V M D₀ L U z top m K →
    baseHi≤X.ix (header r.tab+1) → WordOrbit.Address.Room u D top → m≤baseAt r.tab u.n → m+1+addRows x y≤hardMax u →
    Small b (z+budget+wordCap r u.n+reserve) →
    ∀{i j}, x.line.desk.meet=some (i,j) → x.line.desk.ancestorAt i=x.line.desk.ancestorAt j →
    y=x.next (x.line.joining i j) → Names J x X name z i j → arc x.line i j=.fuse →
    FinishAt r C (env C u weights) prog sc u pc K y D E (atPC field J alt) z (FiveStore.width S) (m+1+addRows x y) budget baseHi reserve

theorem Others.further
    (o:Others recipe C weights prog sc u front ex exit alt pc meet K extra baseHi reserve service bank)
    (image:prog=fullProgram recipe front ex exit back)
    (ins:Inside recipe front ex exit prog.length)
    (reload:Lines b (ex.edit .rank) (renew (ex.edit .rank) afterPc) prog)
    (site:At afterPc (turnAt afterPc pc) prog)
    (dest:pc≤prog.length)
    (wt:WordSize.Axis.Integers sc u W) (allow:Allow b recipe.tab u W K)
    (sizes:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u)
      (Bias.Account.Rise.priceAt u))
    (supply:∀i,turnBase u.n≤extra i):
    Further recipe C weights prog sc u front ex exit alt pc meet K extra baseHi reserve service bank:=by
  refine ⟨o.quiet,o.fuse,?_⟩
  intro x y ok D E cost event pay price control X J name S Q V M D₀ L U z top m inv budget field
      tr step debit issue active hide flux dock high slots lo free room i j p met same eq names job
  subst y
  have inside:Inside recipe front ex exit z:=
    ⟨fun b=>(ins.mask b).trans dock.fits,fun b=>(ins.first b).trans dock.fits,
    ins.rank.trans dock.fits,ins.done.trans dock.fits⟩
  exact directLoop (weights:=weights) dock high tr step debit slots met same names job
    image inside reload site (dest.trans dock.fits) wt allow sizes free (supply inv) room

#print axioms Others.further
end High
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


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

theorem FinishAt.extraCost {h:Nat}
    (run:FinishAt recipe C I prog sc u pc K y D₁ D₂ s n v g cap baseHi reserve):
    FinishAt recipe C I prog sc u pc K y D₁ D₂ s n v g (cap+h) baseHi reserve:=by
  obtain ⟨out,c,l,z,w,p,r,le,a,b⟩:=run
  exact ⟨out,c,l,z,w,p,r,le,by omega,by omega⟩

structure Fitted (r:Recipe .rect (2*k) (4*k+1))
    (C:Codec F f) (weights:Ix b→Word b) (prog:List Code) (sc:Scalars P)
    (u:ParityCode.Input F P) (front:List Code) (ex:FieldCPU.Joined.Exits)
    (exit alt pc meet rise q W K:Nat) (extra:Invoice F P→Nat) (baseHi reserve service:Nat) (bank:Sheet F P→Nat) : Prop where
  plan:ProbePlan r prog pc meet rise q
  lanes:Lanes r b prog front ex exit alt q
  awake:At rise (wakeAt rise pc) prog
  allow:Allow b r.tab u W K
  input:WordSize.Axis.Integers sc u W
  size:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u)
    (Bias.Account.Rise.priceAt u)
  stable:∀ {x y:Sheet F P} {ok:Ready sc u x} {D E:PortLedger.Record} {bill:Bill},
    Debit ok D y E bill→Tracked u x D→bank y≤bank x+service
  next:Further r C weights prog sc u front ex exit alt pc meet K extra baseHi reserve service bank

variable {cost:Bill} {event:WordAudit.Tick F P} {pay:Slip} {price:ParityPrice.Lex P}

theorem Fitted.act
    (a:Fitted recipe C weights prog sc u front ex exit alt pc meet rise q W K extra baseHi reserve service bank)
    (tr:Tracked u x D₁) (step:ok.step=some y) (debit:Debit ok D₁ y D₂ cost)
    (issue:Issued u x cost D₁ D₂ event) (active:Actual sc u x y cost pay)
    (hide:reward D₁+2*pay.hide.length≤reward D₂) (flux:Flux x y cost price)
    (live:LiveAt C prog recipe.tab sc u pc K x D₁ s m n v baseHi)
    (lo:m≤baseAt recipe.tab u.n) (free:m+1+addRows x y≤hardMax u)
    (room:Small b (n+(visit recipe u x+netFee recipe u x y (extra ⟨pay,event,price⟩))+
      (service+bank x-bank y)+wordCap recipe u.n+reserve)):
    FinishAt recipe C (env C u weights) prog sc u pc K y D₁ D₂ s n v (m+1+addRows x y)
      (visit recipe u x+(netFee recipe u x y (extra ⟨pay,event,price⟩)+(service+bank x-bank y))) baseHi reserve:=by
  obtain ⟨control,H,X,name,S,Q,V,M,D₀,top,rfl,pkt,nums,slots,rfl,hi⟩:=live
  obtain ⟨t,j,z,L,U,Z,J,p,go,time,len,cap,dock,e,what⟩:=
    splitEdge (weights:=weights) a.plan a.lanes a.allow pkt nums step lo (room.down (by omega))
  apply FinishAt.append go time cap
  have sm:Small b (z+netFee recipe u x y (extra ⟨pay,event,price⟩)+wordCap recipe u.n+reserve):=
    room.down (by omega)
  have high:baseHi≤Z.ix (header recipe.tab+1):=e.symm ▸ hi
  rcases what with ⟨nom,nor,rfl,rfl,A,G,h⟩|⟨i,j,nom,hit,rfl,rfl,rfl,pin⟩|⟨i,j,m,same,rfl,rfl,names,endAt⟩
  · exact a.next.quiet tr step debit issue active hide flux dock high slots lo free (room.down (by omega)) nom nor h
  · apply FinishAt.extraCost
    have dest:pc≤z:=pkt.start.moves.1.trans len
    change m+1+addRows x (awakenAt x i j)≤hardMax u at free
    change FinishAt recipe C (env C u weights) prog sc u pc K (awakenAt x i j) D₁ D₂ _ _ _
      (m+1+addRows x (awakenAt x i j))
      (netFee recipe u x (awakenAt x i j) (extra ⟨pay,event,price⟩)) baseHi reserve
    obtain ⟨B,t,V',M',l,run,tar,_,sz,r,nums'⟩:=
      dock.discovered (I:=env C u weights) nom hit pin step tr a.input a.allow a.size
        (by omega) a.awake dest
    have keep:WordOrbit.Address.Room u D₂ top:=by
      unfold WordOrbit.Address.Room at slots ⊢
      omega
    have pricele:=Nat.mul_le_mul_right (guardPrice recipe u.n) (show reward D₁≤reward D₂ by omega)
    exact ⟨_,_,l,z,FiveStore.width S,run,
      ⟨control,B,_,name,S,_,V',M',_,top,rfl,r,nums',keep,rfl,by
        have ht:49≤header recipe.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
        simpa [setI,ParityMachine.put,show header recipe.tab+1≠19 by omega] using high⟩,by omega,by omega,
      by unfold netFee wakeTicket at *;omega⟩
  · apply FinishAt.extraCost
    rcases endAt with ⟨rfl,f⟩|⟨p',rfl,d⟩
    · exact a.next.fuse tr step debit issue active hide flux dock high slots lo free sm m same rfl names f
    · exact a.next.direct tr step debit issue active hide flux dock high slots lo free sm m same rfl names d

#print axioms Fitted.act
end High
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


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

theorem Fitted.execute
    (a:Fitted recipe C weights prog sc u front ex exit alt pc meet rise q W K extra baseHi reserve service bank)
    (chain:Chain ready D₁ last D₂ bs ts ls)
    (tr:Tracked u y D₁)
    (state:LiveAt C prog recipe.tab sc u pc K y D₁ s m n v baseHi)
    (mem:Allocated u last ls m)
    (room:Small b (n+ceiling recipe u last ls extra+ls.length*(reserve+service)+bank y)):
    ∃o j z,Run C (env C u weights) prog s o j ∧ Handover C prog recipe.tab sc u meet K last o z ∧
      j+reward D₁*guardPrice recipe u.n≤disburse recipe u last ls extra+
        v*flushUnit recipe u.n+reward D₂*guardPrice recipe u.n+ls.length*service+bank y ∧
      z≤n+ceiling recipe u last ls extra+ls.length*(reserve+service)+bank y ∧ reward D₂≤12*grand u:=by
  induction chain generalizing s m n v with
  | @stop x ok D off hit=>
    have now:=state.on
    have en:Enabled recipe.tab sc u x:=by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩:=now
      exact p.en.en
    have h:=billEnd recipe mem en.legal
    have l:=Nat.le_trans (Nat.le_add_right _ _) (mem.bound en.legal recipe.tab).2
    simp only [ceiling,disburse,List.length_nil,List.map_nil,List.sum_nil,Nat.zero_mul,
      Nat.add_zero] at room ⊢
    obtain ⟨o,j,z,run,d,i,f⟩:=contactStep (weights:=weights) a.plan a.allow a.input en hit now l
      mem.close (room.down (by omega))
    obtain ⟨_,active⟩:=tr
    exact ⟨o,j,z,run,d,by omega,by omega,active.rewardBound⟩
  | @cons x ok D y z E G cost bs event ts pay ls price step debit issue active fee flux rest ih=>
    let inv:Invoice F P:=⟨pay,event,price⟩
    let head:=visit recipe u x+netFee recipe u x y (extra inv)
    have amount:disburse recipe u z (inv::ls) extra=head+disburse recipe u z ls extra:=by
      unfold disburse head netFee
      have eq:inv.tick.base=x:=issue.whereAt
      rw [billStep rest eq,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
    have size:ceiling recipe u z (inv::ls) extra=head+wordCap recipe u.n+ceiling recipe u z ls extra:=by
      unfold ceiling
      rw [amount,List.length_cons,Nat.succ_mul]
      omega
    rw [size,List.length_cons,Nat.succ_mul ls.length (reserve+service)] at room
    rw [amount,size,List.length_cons,Nat.succ_mul ls.length service,Nat.succ_mul ls.length (reserve+service)]
    have stable:=a.stable debit tr
    have lim:=mem.advanceAcross rest issue.whereAt (Nat.le_refl _)
    have legal:u.Legal:=by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩:=state.on
      exact p.en.en.legal
    have l:=Nat.le_trans (Nat.le_add_right _ _) (mem.bound legal recipe.tab).2
    obtain ⟨t,j,k,n',w,run,st,le,cap,bound⟩:=
      a.act tr step debit issue active fee flux state l lim.2
        (room.down (show n+head+(service+bank x-bank y)+wordCap recipe u.n+reserve≤_ by omega))
    rw [←Nat.add_assoc (visit recipe u x)] at cap bound
    change n'≤n+(head+(service+bank x-bank y))+wordCap recipe u.n+reserve at cap
    change j+w*flushUnit recipe u.n+reward D*guardPrice recipe u.n≤
      (head+(service+bank x-bank y))+v*flushUnit recipe u.n+reward E*guardPrice recipe u.n at bound
    obtain ⟨o,i,e,ev,d,q',cap',high⟩:=ih debit.next st
      (mem.advanceAcross rest issue.whereAt le).1 (room.down (by omega))
    exact ⟨o,_,e,run.append ev,d,by omega,by omega,high⟩

#print axioms Fitted.execute
end High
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


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

/-- At initial entry (and after compaction), the number of real names is
bounded directly by the current axes count, independent of the debit witness. -/
def Arrival (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (sc:Scalars P) (u:ParityCode.Input F P) (pc K:Nat)
    (x:Sheet F P) (s:Machine b f) (m n baseHi:Nat):Prop:=
  ∃control H X name S Q V M D₀ top,
    s=FieldCPU.state C H (pack control X pc) ∧
    Packet C prog tab sc u pc K x control H X name S Q V M D₀ top m n ∧
    Numbers H.main x top ∧ top≤6*grand u ∧ baseHi≤X.ix (header tab+1)

theorem Fitted.phase
    (a:Fitted recipe C weights prog sc u front ex exit alt pc meet rise q W K extra baseHi reserve service bank)
    (ph:Phase c ls) (state:Arrival C prog recipe.tab sc u pc K c.x s m n baseHi)
    (mem:m≤46*grand u+2)
    (room:Small b (n+ceiling recipe u (contactAt c).x ls extra+ls.length*(reserve+service)+bank c.x)):
    ∃o j z,Run C (env C u weights) prog s o j ∧
      Handover C prog recipe.tab sc u meet K (contactAt c).x o z ∧
      j≤invoice recipe u (contactAt c).x ls extra+ls.length*service+bank c.x ∧
      z≤n+ceiling recipe u (contactAt c).x ls extra+ls.length*(reserve+service)+bank c.x:=by
  obtain ⟨D,E,bs,ts,tr,chain⟩:=ph.trace
  obtain ⟨ctrl,H,X,name,S,Q,V,M,D₀,top,rfl,pkt,nums,lo,hi⟩:=state
  have legal:=pkt.en.en.legal
  obtain ⟨o,j,z,run,d,le,addr,high⟩:=
    a.execute (m:=m) (v:=FiveStore.width S) chain tr
      ⟨ctrl,H,X,name,S,Q,V,M,D₀,top,rfl,pkt,nums,by unfold WordOrbit.Address.Room;omega,rfl,hi⟩
      (beginPhase ph legal mem) room
  refine ⟨o,j,z,run,d,?_,addr⟩
  have ⟨p,h,_⟩:=WordAudit.sizes legal
  unfold physical at h
  have hn:0<u.n:=by omega
  have sw:FiveStore.width S≤u.n:=by
    have q:=pkt.bf.small
    have hw:FiveBound.width u.n≤u.n:=FiveBound.width_iff.mpr (by
      rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ hn)
    omega
  obtain ⟨_,g,f⟩:=fees recipe hn
  have cad:=Nat.mul_le_mul sw f
  have price:=Nat.mul_le_mul (show reward E≤24*u.n by omega) g
  rw [Nat.mul_assoc 24] at price
  unfold invoice wordCap
  rw [Nat.mul_assoc 26]
  omega

#print axioms Fitted.phase
end High
end WordAudit.Clock.Agenda.Send
