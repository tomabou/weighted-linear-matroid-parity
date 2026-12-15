import WordGrowQuietFee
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

def quietPost (marked:Nat→Nat→List Code) (p pc:Nat) : List Code :=
  Bind.fork (p+3+(marked (p+3) pc).length) ++
    (marked (p+3) pc ++ pulseSuffix pc)

theorem quietPostLen (eq:∀p pc,(marked p pc).length=(marked p 0).length) (p pc:Nat):
    (quietPost marked p pc).length=(quietPost marked p 0).length:=by
  simp only [quietPost,Bind.fork,List.length_append,List.length_cons,List.length_nil,
    pulseSuffix,eq (p+3) pc]

theorem quietPost_sites {tail:List Code} (site:At p (quietPost marked p pc++tail) prog):
    let next:=p+3+(marked (p+3) pc).length
    At p (Bind.fork next) prog ∧ At (p+3) (marked (p+3) pc) prog ∧
    At next (pulseSuffix pc) prog ∧ next+3≤prog.length:=by
  intro next
  obtain ⟨front₀,back₀,q,e⟩:=site
  let ck:=Bind.fork next
  let body:=marked (p+3) pc
  have r:prog=front₀++(ck++(body++(pulseSuffix pc++(tail++back₀)))):=by
    rw [e];simp only [quietPost,List.append_assoc];rfl
  have l:(front₀++ck).length=p+3:=by rw [List.length_append,←q];rfl
  have u:((front₀++ck)++body).length=next:=by rw [List.length_append,l]
  refine ⟨⟨front₀,_,q,r⟩,⟨front₀++ck,pulseSuffix pc++(tail++back₀),l.symm,?_⟩,
    ⟨(front₀++ck)++body,tail++back₀,u.symm,?_⟩,?_⟩
  · rw [r,List.append_assoc]
  · rw [r,List.append_assoc,List.append_assoc]
  rw [←u,r]
  simp only [List.length_append,pulseSuffix,List.length_cons,List.length_nil]
  omega

/-- The release child starts just after a verified three-instruction fork, with the
selected real parent in register 14. Its fee omits both the sweep and the clock,
which are paid by the verified prefix, not by the caller. -/
structure Marked (a:Recipe .rect (2*k) (4*k+1))
    (C:Codec F f) (weights:Ix b→Word b) (prog:List Code) (sc:Scalars P)
    (u:ParityCode.Input F P) (pc K rate:Nat) (marked:Nat→Nat→List Code) : Prop where
  complete:∀{job:PortChart.Job F P} {x y:Sheet F P} {ok:Ready sc job.u x} {D E:PortLedger.Record}
    {cost:Bill} {event:WordAudit.Tick F P} {pay:Slip} {price:ParityPrice.Lex P}
    {control:Ctrl F P} {X:RollCode.Tape F} {H:File b} {name:Nat→Nat} {S:FiveStore.Store F}
    {Q:Consult.Roster.Slots} {V:Store} {M:Nat→Int} {D₀ L U:Nat→Nat} {z top m:Nat}
    {A:Virtual.Feed.Map} {G:File b} {Z:RollCode.Tape F} {buf:FiveStore.Store F} {V':Store} {M':Nat→Int}
    {σ:State b f} {Y:File b} {YY:Mem b} {p:Nat},
    let inv:Invoice F P:=⟨pay,event,price⟩
    let n:=quietCeiling a job.u x z
    let val:=WordClockMin.o x.pre+ -WordClockMin.o y
    let B:=Bind.noted σ Y
    let v:=Bind.carryKey σ (p+3)
    job.u=u → job.header=header a.tab →
    Tracked job.u x D → ok.step=some y → Debit ok D y E cost → Issued job.u x cost D E event →
    Actual sc job.u x y cost pay → reward D+2*pay.hide.length≤reward E → Flux x y cost price →
    Dock C prog a.tab job.u sc x control X (closedPc a (probePc a.tab pc)+3) H name S Q V M D₀ L U z top m K →
    WordOrbit.Address.Room job.u D top → m≤baseAt a.tab job.u.n → m+1+addRows x y≤hardMax job.u →
    x.line.desk.meet=none → x.line.desk.discover=none →
    Quiet a.tab sc job.u x name H G A V M L U m K →
    cost.ticks=1 →
    Bind.ClockedThin a C prog job sc x y control name (fetchTag H.main 1) (fetchTag H.main 0)
      top m K n p V V' M M' buf Z σ Y →
    Pocket.Protected H.main YY →
    (∀i j l,Small b i→Small b j→Small b l→notClock i j l→get Y.main .gram i j l=get YY .gram i j l) →
    TripleTable B V' M' (m+1) (highRows job.u) (highWidth job.u) K → ReadyFile B (m+1) →
    index σ 31=1 → cost.releases=1 → event.key=some (index σ 30,val) →
    Pairs.Realized sc job.u x (index σ 30) event →
    Bind.Primed C control a.tab (directory a.tab job.u.n) (physical job.u.n)
       job.u Z n (index σ 30) v → v.pc.val=p+3 →
    pc≤n → prog.length≤n → At (p+3) (marked (p+3) pc) prog →
    p+3+(marked (p+3) pc).length≤n → n≤z+reserveAt a job.u →
    Small b (n+quietFee a job.u x y rate inv+wordCap a job.u.n) →
    FinishAt a C (env C job.u weights) prog sc job.u pc K y D E ⟨v,B⟩ z
      (FiveStore.width buf) (m+1+addRows x y) (quietFee a job.u x y rate inv)
      (directory a.tab job.u.n+physical job.u.n*physical job.u.n) (reserveAt a job.u)

#print axioms quietPost_sites
end Grid
end High
end WordAudit.Clock.Agenda.Send
