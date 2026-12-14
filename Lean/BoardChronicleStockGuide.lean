import BoardChronicleAwakeBooked
import BoardChronicleSoloBid
namespace PortUnary.Signed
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

theorem Swiveled.exactJournal
    (q:Swiveled t u g.R x y g.r g.X.line i j a b g.d g.ds g.s post)
    (hist:AwakeJournal g D label pts l₀)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (fr:g.X.line.desk.shelf.Fresh (g.X.line.desk.tag (g.X.line.desk.indexedFork i j) a b))
    (legal:u.Legal) :
    let clk:=instantaneous sc g l₀ hist.same
    let W:=receipt V g.X.line i j clk
    let nextLog:=record l₀ (command g.X.line i j)
    ∃ tag, ∃ g': Current t sc u W y,
      AwakeJournal g' D tag (pts++[clk]) nextLog ∧ Account u.n W ∧ Extends V W ∧ size V<size W ∧
      V.log.outer.length<W.log.outer.length ∧ g'.X=g.X.fuse i j a b ∧ g'.s=post ∧
      Debit g.ready D (g.X.fuse i j a b) D .edit ∧ g'.R=g.R ∧ g'.d=projected g.X.line g.d i j a b ∧
      g'.ds=g.ds ∧ g'.num=g.num ∧ g'.past=g.past ∧ g'.r=g.r ∧ g'.bid=g.bid := by
  let clk:=instantaneous sc g l₀ hist.same
  have st:=g.ready.state.mounted.st
  have cap:clk.cap=some 0:=rfl
  obtain ⟨price,de⟩:=g.ready.soloBid hist.active hit same fr q.unary
  obtain ⟨tag,postA⟩:=de.next
  obtain ⟨path,logs,rev⟩:=track (clock:=clk) st hit same hist.re hist.same q.unary a b
  have area:∀r∈clk.s.desk.shelf.axes,r<physical u.n:=by
    change ∀r∈l₀.desk.shelf.axes,r<physical u.n
    rw [hist.same];exact fun _ m=>g.axes m
  have ne:∀r,clk.cap=some r→0≤r:=by
    rw [cap];intro r eq;rw [←Option.some.inj eq];exact Std.le_refl _
  have held:=q.heldAfter g.prior g.file.live.small
  have act:=(singleCharge V legal price q.unary).1
  obtain ⟨cash,jrn,tail,acct,ext,strict,_⟩:=hist.cash.pulse (clock:=clk) hist.jrn act rfl
    hist.tail area ne (zeroRead clk sc cap) path de.strict postA legal ⟨post,held⟩
  obtain ⟨g',xEq,pEq,rest⟩:=q.nextLive hit de clk
  obtain ⟨cov,uni⟩:=control l₀ hist.cov hist.uniform (command g.X.line i j)
  dsimp only
  refine ⟨tag,g',⟨?_,?_,jrn,tail,?_,?_,cov,uni⟩,acct,ext,strict,?_,xEq,pEq,de,rest⟩
  · rw [xEq];exact postA
  · rw [xEq];exact cash
  · rw [xEq];exact logs
  · rw [xEq];exact rev
  · change V.log.outer.length < (V.log.outer++[clk.shot.task]).length
    simp


#print axioms Swiveled.exactJournal
end PortUnary.Signed

