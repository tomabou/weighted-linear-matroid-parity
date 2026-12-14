import BoardChronicleAwakeBooked
import BoardChronicleSurge
import PortRouseNext
namespace PortRouse
open PortUnary PortUnary.Signed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}

open PortScanArena (Arena Protected)
open StencilPort (header)
open PortFreshBank (Space)
local notation "T₀" => PortScanArena.mark u.n R
local notation "N₀" => physical u.n
local notation "futureLine" => s.fuseAt i j a b

open PortOwnerView (AwakeView reshape)
variable {p₀:Desk F P} {ms:Nat→Option Nat}
local notation "image" => (Frontline.mk p₀ ms s.pool)
open PortRole (Words)
open PortSeat (Hooks handle depot)
open PortGauge.Trim.Yard (vault)
open PortRefresh (Plan)
open PortRoster (Roster)
open PortChart.Exit (Mirror Library)
open PortChart.Exit.Reopen (bud)
variable {routes:Nat→List Nat} {storage:Nat→Nat→List Nat} {rr:Roster}
local notation "hold" => (x.index (R+298*physical u.n)=vault u.n R)
open PortController (step join program)
open PortSplitPC (chunk)
variable {fuse res v:Nat} {full start:Program}
open PortChart.Exit.RoundState.Rotor (Sheet Debit Bill)
open PortChart.Exit.Chronicle (Tail cueTick)
open BoardCalendar (Sample Log)
open PortOuterDebit (put)
variable {l₀:Log F P} {clock:Sample F P} {D E:PortLedger.Record}
variable {g:Current t sc u V x}
open PortEpoch.Later (AwakeJournal)
open PortChart.Exit.Chronicle (singleCharge)

open PortPrefix (spent diff)
open PortBill (cost)
open PortResidual (tariff)
open RollKernel (Recipe)
open PortChart.Exit (graph)
open ParityDefect (defect)
variable {K lag margin budget deg:Nat} {recipe:Recipe .rect (2*K) (4*K+1)}

variable {mark₀:Nat→Nat}
open PortEpoch.Later (AwakeBooked)
open FiveStore (eval dense)
open StencilClipSpec (fresh)
open PortChart.Exit.Chronicle (Reserve)
open PortChart.Exit.Chronicle (Surge)
open PortRole (Duplex)

def withClock (g:Current t sc u V x) (clk : Sample F P) :
    Current t sc u (put V clk.shot) x := {g with prior:=g.prior}

theorem booked (g:Current t sc u V x) (hist:AwakeBooked g D label pts l₀)
    (no:g.X.line.desk.meet=none)
    (disc:g.X.line.desk.discover=some (i,j))
    (wide:128≤header t) (win:PortClockShift.pair x=(i,j)) (legal:u.Legal) :
    let clk:=instantaneous sc g l₀ hist.same
    let W:=put V clk.shot
    let log:=l₀.wake (g.X.line.pool j) i j
    ∃ y lbl, ∃ g':Current t sc u W y,
      Runs sc u (cmd t) x y (1334*physical u.n+246) ∧ Duplex u.n g.R x y ∧
      Account u.n W ∧ Extends V W ∧ size V<size W ∧ V.log.outer.length<W.log.outer.length ∧
      AwakeBooked g' D lbl (pts++[clk]) log ∧ g'.current.deficit=g.current.deficit ∧
      y.result=x.result ∧ (TailVacant g→TailVacant g') ∧
      g'.X=g.X.rise i j ∧ g'.s=g.s ∧ g'.R=g.R ∧ g'.r=g.r ∧
      g'.bid=g.bid ∧ g'.d=PortRouse.result g.X.line g.d i j ∧
      g'.ds=g.ds ∧ g'.num=g.num ∧ g'.past=g.past ∧
      Debit g.ready D (g.X.rise i j) D .edit := by
  let clk:=instantaneous sc g l₀ hist.same
  let log:=l₀.wake (g.X.line.pool j) i j
  have st:=g.ready.state.mounted.st
  have cap:clk.cap=some 0:=rfl
  have de:=g.ready.awake hist.active no disc
  obtain ⟨tag,postA⟩:=de.next
  have liveL:l₀.desk.LiveState sc:=by rw [hist.same];exact st.armed.ready.live
  have hitL:l₀.desk.Discovery i j:=by
    rw [hist.same]
    obtain ⟨_,pi,pj,tie,touch⟩:=st.armed.ready.live.discovered disc
    exact ⟨pi,pj,touch,tie⟩
  have sleepL:l₀.desk.Sleeping sc g.X.line.mark g.X.line.pool:=by rw [hist.same];exact st.armed.ready.rest
  have quietL:l₀.desk.Quiet g.X.line.pool:=by rw [hist.same];exact st.armed.quiet
  have path:BoardCalendar.Adjust sc (clk.s.tick 0) log:=by
    rw [tickZero]
    exact .edits (.wake _ liveL hitL)
  have area:∀r∈clk.s.desk.shelf.axes,r<physical u.n:=by
    change ∀r∈l₀.desk.shelf.axes,r<physical u.n
    rw [hist.same];exact fun _ m=>g.axes m
  have ne:∀r,clk.cap=some r→0≤r:=by
    rw [cap];intro r eq;rw [←Option.some.inj eq];exact Std.le_refl _
  have act:=((Action.plain V u.n D).tick rfl clk).1
  obtain ⟨sup,cash,jrn,tail,acct,ext,strict,_⟩:=hist.reserve.pulse (clock:=clk) hist.cash hist.jrn
    (Surge.simple (k:=0) act) rfl hist.tail area ne (zeroRead clk sc cap) path de.strict
    (Nat.le_refl _) postA legal ⟨g.s,g.prior⟩
  obtain ⟨y,run,m,h,link,store,scope,rr,bid,dd,ds,num,past⟩:=awakeRun g no disc wide win
  let g':=withClock h clk
  have same:g'.X=g.X.rise i j:=link
  have ss:g'.s=g.s:=store
  dsimp only
  refine ⟨y,tag,g',run,m,acct,ext,strict,?_,⟨⟨?_,?_,jrn,tail,?_,?_,Log.coveredWake hist.cov,
    hist.uniform.wake⟩,?_⟩,?_,m.res,?_,same,ss,scope,rr,bid,dd,ds,num,past,de⟩
  · change V.log.outer.length < (V.log.outer++[clk.shot.task]).length
    simp
  · rw [same];exact postA
  · rw [same];exact cash
  · rw [same]
    exact congrArg (fun d:Desk F P=>d.wake (g.X.line.pool j) i j) hist.same
  · rw [same]
    exact hist.re.awake hist.cov liveL sleepL quietL hitL
  · rw [same];exact sup
  · change defect g'.X.line.desk.shelf.B (graph u)=defect g.X.line.desk.shelf.B (graph u)
    rw [same,de.basis]
  · unfold TailVacant;rw [same,ss];exact fun h=>h
#print axioms booked
end PortRouse
