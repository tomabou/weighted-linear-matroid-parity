import WordGrowLanding
import WordTurnAccount
import WordTurnHigh
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (Weak Light)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Stage

variable {R₀' L₀':Nat}


namespace Warm
open Bias.Pay.Cycle (addRows refreshFee)
open WordAudit.Clock.Agenda.Send (Dock netFee)
open WordAudit.Clock.Agenda.Send.High (FinishAt seated jumpPaid)
variable {W baseHi reserve budget dest tax:Nat} {rd:Ready sc inp s}
  {e:Exits} {out:Nat} {extra:List Code} {bill:Bill}

/-- A true same-root visit from the branch address to the shared loop head.
There is no program input for a witness or preinitialized new role. -/
theorem visit (C:Codec F f) (weights:Ix b→Word b)
    (image:prog=Joint.code a front (afterAt (finishAt a front.length) dest++rest)
      extra back ex e exit out resume)
    (input:WordSize.Axis.Integers sc inp W)
    (bound:3*WordSize.maxPrice inp W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth inp) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) (2000*grand inp+10)
      (Bias.Account.Rise.priceAt inp))
    (pos:dest≤prog.length)
    (left:Tracked inp s D₁)
    (debit:Debit rd D₁ (target s i j) E₅ bill)
    (dock:Dock C prog a.tab inp sc s x X p H name S Q V M D₀ L₀ R₀ n top m K)
    (hi:baseHi≤X.ix (header a.tab+1)) (allocated:WordOrbit.Address.Room inp D₁ top)
    (free:m+1+addRows s (target s i j)≤2000*grand inp+10)
    (cap:Small b (n+budget+wordCap a inp.n+reserve))
    (meet:s.line.desk.meet=some (i,j)) (same:s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (names:Names H s X name n i j) (arcF:arc s.line i j=.fuse)
    (pay:flatPrice a inp.n+extraFuse (physical inp.n)+refreshFee inp (s,target s i j)≤budget):
    FinishAt a C (env C inp weights) prog sc inp dest K (target s i j) D₁ E₅
      (atPC (lower b C (pack x X p)) H front.length) n (FiveStore.width S)
      (m+1+addRows s (target s i j)) budget baseHi reserve:=by
  have ec:=ofMeet meet debit.event
  subst bill
  let q:=finishAt a front.length
  have pn:=dock.res.post.dir.cap
  have ⟨loc,len⟩:=seat image pn dock.fits
  obtain ⟨r,E,Z,B,U,cost,lim,_,st,alloc,en',run,charge,stem,dim,proof,stable,
      start,buf,model,dir,high,keep⟩:=joint C weights dock.res names dock.counter dock.history dock.routes
        dock.start dock.buf dock.space dock.fits image (cap.down (by omega)) meet same arcF left allocated
  have eq:=rewardEq st debit meet
  have next:rd.step=some (target s i j):=(alarm meet same arcF debit stable.hist.focus).1
  have ix:Probe.index (lower b C (pack x Z q)) 19=physical inp.n:=
    ((clean C start dir.cap (names.const.space.down (by decide))).2 19
      (names.const.space.down (by decide))).trans dim
  obtain ⟨A,t,V',M',l,route,fee,_,max,hot,exitSite⟩:=landing C (env C inp weights)
    dock.res.post.en en' meet arcF stem next debit proof stable ix input bound pair room (by omega)
    loc (pn.down len)
  have newRoom:WordOrbit.Address.Room inp E₅ (top+2):=by
    unfold WordOrbit.Address.Room;rw [←eq];exact alloc
  have result:=seated (pc:=dest) dock hi high keep hot start
    (dock.fits.trans (Nat.le_add_right _ _)) (pos.trans (dock.fits.trans (Nat.le_add_right _ _)))
    buf model dir en' debit.next newRoom
  rw [eq] at charge
  unfold q at route
  generalize hq:finishAt a front.length=p₀ at len run route exitSite
  have endRun:Run C (env C inp weights) prog (atPC (lower b C (pack x X p)) H front.length)
      (.step (state C A (pack x Z (p₀+205)))) (cost+t):=run.append route
  refine jumpPaid (recipe:=a) (control:=x) (Z:=Z) (B:=A) (pc:=dest) (j:=cost+t)
    (p:=p₀+205) exitSite (pn.down ?_) endRun result ?_ ?_ ?_
  · exact Nat.le_trans (Nat.le_succ _) len
  · exact max.trans (Nat.add_le_add_right (Nat.le_succ _) _)
  · exact lim.trans ((Nat.add_le_add_right (Nat.le_add_right _ _) _).trans (Nat.le_add_right _ _))
  · clear * - fee charge pay
    omega
#print axioms visit
end Warm
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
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

structure QuietOnly (r:Recipe .rect (2*k) (4*k+1))
    (C:Codec F f) (weights:Ix b→Word b) (prog:List Code) (sc:Scalars P)
    (u:ParityCode.Input F P) (pc K:Nat) (extra:Invoice F P→Nat) (baseHi reserve service:Nat) (bank:Sheet F P→Nat) : Prop where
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

open Consult.Track.Flow.Fuse.Stage.Warm (afterAt finishAt)
variable {f₀ rest extras : List Code} {e₀ e : FieldCPU.Joined.Exits} {exit₀ out₀ : Nat}
local notation "WarmProg" => Consult.Track.Flow.Fuse.Stage.Warm.Joint.code recipe f₀
  (afterAt (finishAt recipe f₀.length) pc ++ rest) extras back e₀ e exit₀ out₀ afterPc

theorem QuietOnly.others
    (o:QuietOnly recipe C weights prog sc u pc K extra baseHi reserve service bank)
    (image:prog=WarmProg) (dest:pc≤prog.length)
    (wt:WordSize.Axis.Integers sc u W) (allow:Allow b recipe.tab u W K)
    (sizes:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u)
      (Bias.Account.Rise.priceAt u))
    (supply:∀i,turnBase u.n≤extra i):
    Others recipe C weights prog sc u front ex exit f₀.length pc meet K extra baseHi reserve service bank:=by
  refine ⟨o.quiet,?_⟩
  intro x y ok D E cost event pay price control X J name S Q V M D₀ L U z top m inv budget field
      tr _ debit _ _ _ _ dock high slots _ free room i j met same eq names job
  subst y
  have enough:=supply inv
  have norm:=Consult.Track.Flow.Fuse.Stage.Warm.capTurn (physical u.n)
  apply Consult.Track.Flow.Fuse.Stage.Warm.visit C weights image wt allow.primary allow.pair sizes
    dest tr debit dock high slots free room met same names job
  unfold budget netFee Consult.Track.Flow.target
  unfold turnBase at enough
  clear * - norm enough
  omega
#print axioms QuietOnly.others
end High
end WordAudit.Clock.Agenda.Send
