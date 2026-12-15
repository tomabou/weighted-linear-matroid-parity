import WordGrowQuietGate
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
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
namespace Grid
variable {a:Recipe .rect (2*k) (4*k+1)} {rate:Nat} {inv:Invoice F P}
open WordAudit.Sweep
open FieldCPU.Repair.Reseat (notClock returnPc)
open WordBootWiredImage (clockStart)
open Low32.Salary.Roster.Journal.Meter

variable {marked:Nat→Nat→List Code} {job:PortChart.Job F P}
variable {init:List Code} {before resume halt terminal done dest go:Nat}

theorem Marked.mounted
    (markedRun:Marked a C weights prog sc job.u pc K rate marked)
    (hdr:job.header=header a.tab)
    (firstPc:before=(clockStart a ex resume halt init).length)
    (prev:front=clockStart a ex resume halt (Seed.withSweep a ex resume halt init))
    (entry:go=Large.start a.tab front+33)
    (place:terminal=go+(Bind.mountedAt a.tab go).length)
    (dst:done=Repair.Reseat.returnPc a (terminal+9)+2)
    (spot:pc=done+16+35+551+(quietPost marked (done+16+35+551) pc).length)
    (program:prog=Send.assembledClock a d ex resume halt alt q dest rise before
      (Seed.withSweep a ex resume halt init) (Bind.mountedAt a.tab go)
      (Origin.upgrade++(Repair.Reseat.Campus.exit a done++quietPost marked (done+16+35+551) pc)) back)
    (input:WordSize.Axis.Integers sc job.u W)
    (main:WordSize.maxPrice job.u W≤K)
    (space:Linear.RoomFor b 4 1 K (highWidth job.u) 1 1):
    QuietOnly a C weights prog sc job.u pc K (premium a job.u.n rate)
      (directory a.tab job.u.n+physical job.u.n*physical job.u.n)
      (reserveAt a job.u) (serviceAt a job.u) (bankAt a job.u):=by
  constructor
  intro x y ok D E cost event pay price control X H name S Q V M D₀ L U z top m inv budget
      track advance paid issue actual hide flux dock high slots lo free sm neg nod A G quiet
  have legal:=job.legal
  have hi:WordRAM.FieldCPU.Trie.floorSpace job≤X.ix (header a.tab+1):=by
    unfold WordRAM.FieldCPU.Trie.floorSpace
    rw [hdr]
    exact high
  have limits:=qlevel a z ok track legal
  obtain ⟨cap,safe⟩:=qsmall (rate:=rate) (inv:=inv) (a:=a) (y:=y) ok track legal sm
  let p:=done+16+35+551
  let skip:=p+3+(marked (p+3) pc).length
  let n:=quietCeiling a job.u x z
  have fits:prog.length≤n:=dock.fits.trans limits.1
  have cs:Small b n:=safe.down (by unfold n;omega)
  obtain ⟨tick,buf,j₀,h,Z,V',M',σ,Y,YY,run,cost₀,wid,clock,held,act,site,bank⟩:=
    Bind.dockThin (J:=job) firstPc prev entry place dst spot program track advance paid issue
      dock hdr hi lo cap neg nod quiet input main space weights
  obtain ⟨forkSite,markedSite,pulseSite,endFit⟩:=quietPost_sites site
  have next:pc=skip+3:=by
    have e:(quietPost marked p pc).length=3+((marked (p+3) pc).length+3):=by
      unfold quietPost
      rw [List.length_append,List.length_append];rfl
    change pc=p+(quietPost marked p pc).length at spot
    unfold skip;omega
  have stop:skip+3≤n:=endFit.trans fits
  have pcFit:pc≤n:=next.le.trans stop
  have forkFit:p+3≤n:=by unfold skip at stop;omega
  have landing:skip≤n:=by omega
  have chosen:=clock.dispatchAt (I:=env C job.u weights) paid tick issue hdr forkSite forkFit landing cs
  let B:=Bind.noted σ Z
  obtain ⟨mainEq,_,tb,rdy,co,split⟩:=chosen
  have cfg:ReadyFile B (m+1):=⟨rdy.top,rdy.blk,rdy.dig,co⟩
  rw [←wid]
  rcases split with ⟨_,_,_,eq,forkRun,start,atlas⟩|⟨flag,rel,key,real,forkRun,primed,land⟩
  · refine paidPrefix (a:=a) (rate:=rate) (inv:=inv) (run.append forkRun) cost₀ bank
      (by decide) legal ?_
    have ext:directory a.tab job.u.n+physical job.u.n*physical job.u.n≤Y.ix (header a.tab+1):=by
      have e:=clock.hdr
      unfold WordRAM.FieldCPU.Trie.floorSpace at e
      rw [hdr] at e
      exact e
    have origin:get B.main .gram 13 0 1=m:=by rw [show B.main=Z.main from mainEq]; exact clock.source
    have alloc:WordOrbit.Address.Room job.u E top:=by
      unfold WordOrbit.Address.Room at slots ⊢;omega
    obtain ⟨last,body,live,jump⟩:=reheat (B:=B) (I:=env C job.u weights) dock advance paid tick eq
      held.gr act cfg tb clock.old origin clock.focus start atlas clock.cell clock.dir clock.field
      clock.vault ext (cs.down stop) pulseSite alloc (Nat.le_refl _) pcFit fits
    exact jumpPaid jump (cs.down (show skip+2≤n by omega)) body live (by omega)
      (limits.2.trans (Nat.add_le_add (by omega) (Nat.le_refl _)))
      (pulseCredit a rate inv y dock.res.post.en (by omega) _)
  · refine paidPrefix (a:=a) (rate:=rate) (inv:=inv) (run.append forkRun) cost₀ bank
      (by decide) legal ?_
    exact markedRun.complete rfl hdr track advance paid issue actual hide flux dock slots lo free
      neg nod quiet tick clock held act tb cfg flag rel key real primed land pcFit fits markedSite
      landing limits.2 safe

#print axioms Marked.mounted
end Grid
end High
end WordAudit.Clock.Agenda.Send
