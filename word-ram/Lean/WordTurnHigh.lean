import WordWakeJump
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
/-- Each intermediate tape owns its current buffered width and the actual
allocation counter associated with the current ledger. -/
def LiveAt (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (sc:Scalars P) (u:ParityCode.Input F P) (pc K:Nat)
    (x:Sheet F P) (D:PortLedger.Record) (s:Machine b f) (m n v baseHi:Nat):Prop:=
  ∃control H X name S Q V M D₀ top,
    s=FieldCPU.state C H (pack control X pc) ∧
    Packet C prog tab sc u pc K x control H X name S Q V M D₀ top m n ∧
    Numbers H.main x top ∧ WordOrbit.Address.Room u D top ∧ FiveStore.width S=v ∧ baseHi≤X.ix (header tab+1)

theorem LiveAt.on (a:LiveAt C prog tab sc u pc K x D₁ s m n v baseHi):
    PresentAt C prog tab sc u pc K x s m n:=by
  obtain ⟨c,H,X,name,S,Q,V,M,D₀,top,e,p,_⟩:=a
  exact ⟨c,H,X,name,S,Q,V,M,D₀,top,e,p⟩

/-- The actual instruction budget and the polynomial address ceiling differ.
Word capacity is never charged on each iteration as if consumed time. -/
def FinishAt (r:Recipe .rect (2*k) (4*k+1))
    (C:Codec F f) (I:InputROM b f) (prog:List Code) (sc:Scalars P) (u:ParityCode.Input F P)
    (pc K:Nat) (y:Sheet F P) (D E:PortLedger.Record)
    (s:Machine b f) (n v limit budget baseHi reserve:Nat):Prop:=
  ∃t j l z w,
    Run C I prog s (.step t) j ∧ LiveAt C prog r.tab sc u pc K y E t l z w baseHi ∧
    l≤limit ∧ z≤n+budget+wordCap r u.n+reserve ∧
    j+w*flushUnit r u.n+reward D*guardPrice r u.n≤
      budget+v*flushUnit r u.n+reward E*guardPrice r u.n

theorem FinishAt.append
    (prefixRun:Run C I prog s (.step t) j) (fee:j≤h) (monotone:z≤n+h)
    (next:FinishAt recipe C I prog sc u pc K y D₁ D₂ t z v g cap baseHi reserve):
    FinishAt recipe C I prog sc u pc K y D₁ D₂ s n v g (h+cap) baseHi reserve:=by
  obtain ⟨out,c,l,z,w,p,r,le,a,b⟩:=next
  exact ⟨out,_,l,z,w,prefixRun.append p,r,le,by omega,by omega⟩

/-- The three non-discovery continuations left to the calendar and field programs. -/
structure Further (r:Recipe .rect (2*k) (4*k+1))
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
  direct:∀{x y:Sheet F P} {ok:Ready sc u x} {D E:PortLedger.Record}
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
    ∀{i j p}, x.line.desk.meet=some (i,j) → x.line.desk.ancestorAt i=x.line.desk.ancestorAt j →
    y=x.next (x.line.joining i j) → Names J x X name z i j →
    Directed x i j name J r front ex exit p prog →
    FinishAt r C (env C u weights) prog sc u pc K y D E (atPC field J p) z (FiveStore.width S) (m+1+addRows x y) budget baseHi reserve

theorem seated
    (a:Dock C prog tab u sc x control X p H name S Q V M D₀ L U n top m K)
    (previous:baseHi≤X.ix (header tab+1))
    (high:X.ix (header tab+1)≤Z.ix (header tab+1))
    (keep:∀i,directory tab u.n+16*physical u.n≤i→i<X.ix (header tab+1)→ Z.ix i=X.ix i)
    (hot:Hot tab u sc y V' M' l K newTop d B)
    (start:Start prog u (pack control Z g) z)
    (fits:prog.length≤z) (dest:pc≤z)
    (data:Buffer tab buf (physical u.n) (FiveBound.width u.n) (directory tab u.n) Z)
    (model:WordField.Model y.line newName newTop buf)
    (dir:Pane.Directory b z (directory tab u.n) (physical u.n) Z y.line newName)
    (en:Enabled tab sc u y)
    (tr:Tracked u y D₂)
    (alloc:WordOrbit.Address.Room u D₂ newTop):
    LiveAt C prog tab sc u pc K y D₂ (FieldCPU.state C B (pack control Z pc))
      l z (FiveStore.width buf) baseHi:=by
  obtain ⟨space,archive,atlas⟩:=a.steady (pc:=pc) high keep
  have size:=WordOrbit.Address.Room.bound alloc tr
  have bounds:=WordAudit.sizes en.legal
  have h:Start prog u (pack control Z pc) z:=
    ⟨⟨dest,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  exact ⟨control,B,Z,newName,buf,donor B.main d,V',M',labelAtRow B.main 0,newTop,rfl,
    ⟨⟨en,dir,model,by omega,archive,a.res.post.narrow.trans high,hot.low,hot.flags.rows,hot.flags.active⟩,
      hot.ready,hot.flags,hot.marks,hot.live,hot.root,data,h,a.blank,fits,space,atlas,
      hot.hist,hot.routes⟩,hot.nums,alloc,rfl,previous.trans high⟩

theorem jumpPaid 
    (loc:prog.getD p (.ordinary .abort)=.ordinary (.jump pc)) (sm:Small b p)
    (run:Run C I prog s (.step (FieldCPU.state C B (pack control Z p))) j)
    (live:LiveAt C prog recipe.tab sc u pc K y D₂ (FieldCPU.state C B (pack control Z pc)) l z v₁ baseHi)
    (labels:l≤limit)
    (addr:z≤n+cap+wordCap recipe u.n+reserve)
    (fee:j+1+v₁*flushUnit recipe u.n+reward D₁*guardPrice recipe u.n≤
      cap+v*flushUnit recipe u.n+reward D₂*guardPrice recipe u.n):
    FinishAt recipe C I prog sc u pc K y D₁ D₂ s n v limit cap baseHi reserve:=by
  have tick:=jumpAt (C:=C) (I:=I) (σ:=lower b C (pack control Z p)) (H:=B) sm loc
  exact ⟨_,_,l,z,v₁,run.append (.one tick),live,labels,addr,fee⟩

#print axioms seated
#print axioms jumpPaid

end High
end WordAudit.Clock.Agenda.Send
