import WordGrowGeometry
import WordTurnAccount
import WordGrowTogether
namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM WordRAM.Native WordRAM.FieldCPU
open Probe (Lines)
open Repair.Reseat (At)
open Consult.Track (unpack)
open Consult.Track.Flow (turnAt turnLen wakeAt wakeLen renew Inside)
open Consult.Track.Flow.Fuse
open Consult.Track.Flow.Fuse.Stage.Warm (afterAt finishAt afterLen programAt)
open Portal.Track (fullProgram)
open RollKernel (Recipe)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
variable {b k:Nat}

/-- Only compile-time relocations and caller code. No control label for
selector, fuse, renewal, or discovery is left to the caller. -/
structure Design where
  d:Nat
  ex:Joined.Exits
  resume:Nat
  halt:Nat
  alt:Nat
  dest:Nat
  seedPc:Nat
  init:List Code
  middle:List Code
  through:List Code
  e₀:Joined.Exits
  e:Joined.Exits
  exit₀:Nat
  out:Nat
  rest:List Code
  extra:List Code
  back:List Code

variable (a:Recipe .rect (2*k) (4*k+1)) (c:Design)

def loopHead:= (campusFront a c.ex c.resume c.halt c.alt c.init c.middle c.through).length

def prefixAt (q rise:Nat):=assembledClock a c.d c.ex c.resume c.halt c.alt q c.dest rise
  c.seedPc c.init c.middle c.through []

def risePC:=finishAt a (prefixAt a c 0 0).length+206
def turnPC:=risePC a c+204

def services:=wakeAt (risePC a c) (loopHead a c)++
  (turnAt (turnPC a c) (loopHead a c)++c.rest)
def suffixAt (n:Nat):=afterAt (finishAt a n) (loopHead a c)++services a c
def portal (f:List Code):=programAt a f (suffixAt a c f.length) [] c.e₀ c.exit₀
def routePC:=(portal a c (prefixAt a c 0 0)).length
def lead:=prefixAt a c (routePC a c) (risePC a c)
def branch:=(lead a c).length
def table:=Stage.Joint.exits a.tab (portal a c (lead a c)).length c.e
def libraryAt:=Stage.Joint.book a (portal a c (lead a c)) c.extra (table a c) c.out
  (branch a c) (turnPC a c)

def binary:=Stage.Warm.Joint.code a (lead a c) (suffixAt a c (branch a c))
  c.extra c.back c.e₀ c.e c.exit₀ c.out (turnPC a c)

theorem leadLen:(lead a c).length=(prefixAt a c 0 0).length:=clockLen ..

theorem awaken:finishAt a (lead a c).length+206=risePC a c:=
  congrArg (fun n=>finishAt a n+206) (leadLen a c)

theorem selected:(portal a c (lead a c)).length=routePC a c:=by
  exact warmLen a c.e₀ c.exit₀ (t₀:=suffixAt a c (lead a c).length)
    (t₁:=suffixAt a c (prefixAt a c 0 0).length) (leadLen a c)
    (congrArg (fun n=>(suffixAt a c n).length) (leadLen a c))

variable {a c} {prog:List Code} {f r t:List Code} {p q rise pc:Nat}

theorem onTail (h:prefixAt a c q rise <+: prog):
    ∃tail,prog=assembledClock a c.d c.ex c.resume c.halt c.alt q c.dest rise c.seedPc
      c.init c.middle c.through tail:=by
  obtain ⟨tail,h₀⟩:=h
  exact ⟨tail,h₀.symm.trans (clockAppend ..)⟩

theorem bodySites (s:Stage.Layout.Region prog p (afterAt p pc++
    (wakeAt rise pc++(turnAt (rise+204) pc++t)))) (eq:p+206=rise):
    At p (afterAt p pc) prog ∧ At rise (wakeAt rise pc) prog ∧
      At (rise+204) (turnAt (rise+204) pc) prog:=by
  obtain ⟨f,r,l,g⟩:=s
  have s:At p (afterAt p pc++(wakeAt rise pc++(turnAt (rise+204) pc++t))) prog:=
    ⟨f,r,g,l.trans (List.append_assoc ..)⟩
  obtain ⟨u,h⟩:=s.split (afterLen p pc)
  rw [eq] at h
  obtain ⟨w,d⟩:=h.split (wakeLen rise pc)
  exact ⟨u,w,(d.split (turnLen _ _)).1⟩

/-- The same complete image is the direct sender, the ordinary cross
selector and both native edit handlers. -/
structure Mounted (a:Recipe .rect (2*k) (4*k+1)) (c:Design) (b:Nat) (prog:List Code) : Prop where
  image:prog=binary a c
  clock:∃tail,prog=assembledClock a c.d c.ex c.resume c.halt c.alt (routePC a c) c.dest
    (risePC a c) c.seedPc c.init c.middle c.through tail
  plan:ProbePlan a prog (loopHead a c) (successAt a (loopHead a c)) (risePC a c) (routePC a c)
  lanes:Lanes a b prog (libraryAt a c) (table a c) c.out (branch a c) (routePC a c)
  reload:Lines b ((table a c).edit .rank) (renew ((table a c).edit .rank) (turnPC a c)) prog
  warm:At (finishAt a (branch a c)) (afterAt (finishAt a (branch a c)) (loopHead a c)) prog
  wake:At (risePC a c) (wakeAt (risePC a c) (loopHead a c)) prog
  turn:At (turnPC a c) (turnAt (turnPC a c) (loopHead a c)) prog
  direct:prog=fullProgram a (libraryAt a c) (table a c) c.out c.back
  inside:Inside a (libraryAt a c) (table a c) c.out prog.length
  pos:loopHead a c≤prog.length

private theorem low {t:List Code} (s:At pc t prog):pc≤prog.length:=
  (Nat.le_add_right _ _).trans (roomAt s)

private theorem planned (h:prefixAt a c q rise <+: prog) (bound:rise≤prog.length):
    ProbePlan a prog (loopHead a c) (successAt a (loopHead a c)) rise q:=by
  obtain ⟨tail,eq⟩:=onTail h
  exact Eq.mpr (congrArg (fun z:List Code=>rise≤z.length →
    ProbePlan a z (loopHead a c) (successAt a (loopHead a c)) rise q) eq)
    (probePlan a c.d c.ex c.resume c.halt c.alt q c.dest rise c.seedPc
    c.init c.middle c.through tail) bound

theorem mount (image:prog=binary a c) (sm:Small b prog.length):Mounted a c b prog:=by
  have z:Stage.Warm.Joint.Placed a b prog.length prog (lead a c) (suffixAt a c (branch a c))
      c.back c.e₀ c.exit₀ c.out (turnPC a c) (portal a c (lead a c)).length
      (libraryAt a c) (table a c):=by
    subst prog
    exact Stage.Warm.Joint.place a (lead a c) (suffixAt a c (branch a c)) c.extra c.back
      c.e₀ c.e c.exit₀ c.out (turnPC a c) sm (Nat.le_refl _)
  obtain ⟨warm,wake,turn⟩:=bodySites (p:=finishAt a (branch a c)) (rise:=risePC a c)
    (pc:=loopHead a c) (t:=c.rest) z.landing (awaken a c)
  have h:prefixAt a c (routePC a c) (risePC a c) <+: prog:=z.before
  have plan:=planned h (low wake)
  have lanes:Lanes a b prog (libraryAt a c) (table a c) c.out (branch a c)
      (portal a c (lead a c)).length:=⟨z.names,z.select⟩
  exact ⟨image,onTail h,plan,Eq.mp (congrArg (Lanes a b prog (libraryAt a c) (table a c) c.out (branch a c)) (selected a c)) lanes,z.afterRank,warm,wake,turn,
    z.direct,z.inside,low plan.site⟩

#print axioms mount
end WordAudit.Clock.Agenda.Send.High.Grid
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
namespace Grid
variable {cfg:Design}

/-- In particular neither the direct nor the same-root branch is a hypothesis
of the loop proof on this image. -/
theorem Mounted.fitted
    (s:Mounted recipe cfg b prog)
    (o:QuietOnly recipe C weights prog sc u (loopHead recipe cfg) K extra baseHi reserve service bank)
    (wt:WordSize.Axis.Integers sc u W) (allow:Allow b recipe.tab u W K)
    (sizes:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u)
      (Bias.Account.Rise.priceAt u))
    (supply:∀i,turnBase u.n≤extra i)
    (stable:∀{x y:Sheet F P} {ok:Ready sc u x} {D E:PortLedger.Record} {bill:Bill},
      Debit ok D y E bill→Tracked u x D→bank y≤bank x+service):
    Fitted recipe C weights prog sc u (libraryAt recipe cfg) (table recipe cfg)
      cfg.out (branch recipe cfg) (loopHead recipe cfg) (successAt recipe (loopHead recipe cfg))
      (risePC recipe cfg) (routePC recipe cfg) W K extra baseHi reserve service bank:=by
  have j:=o.others (front:=libraryAt recipe cfg) (ex:=table recipe cfg) (exit:=cfg.out)
    (meet:=successAt recipe (loopHead recipe cfg)) (f₀:=lead recipe cfg) (rest:=services recipe cfg)
    (extras:=cfg.extra) (back:=cfg.back) (e₀:=cfg.e₀) (e:=cfg.e) (exit₀:=cfg.exit₀)
    (out₀:=cfg.out) (afterPc:=turnPC recipe cfg) s.image s.pos wt allow sizes supply
  exact ⟨s.plan,s.lanes,s.wake,allow,wt,sizes,stable,
    j.further s.direct s.inside s.reload s.turn s.pos wt allow sizes supply⟩
#print axioms Mounted.fitted
end Grid
end High
end WordAudit.Clock.Agenda.Send
