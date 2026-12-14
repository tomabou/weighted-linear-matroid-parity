import BoardChronicleAwakeBooked
import BoardChronicleStockRise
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


open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortEpoch.Later (Resources)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

theorem Swiveled.cold (q:Swiveled t u R x y rr s i j a b p₀ ms old post)
    (h:Available t u R x w) (area:PortGauge.Reroll.control t u.n+17≤R) (hn:0<u.n) :
    Available t u R y w := by
  have f:=fence R hn
  have pos : 0<physical u.n:=Nat.mul_pos (by decide : 0<64) hn
  have big:=gap R hn
  have above:R+560*physical u.n≤vault u.n R:=by
    have :=(facts hn).1
    unfold vault;omega
  change R+560*physical u.n≤roof u.n R ∧ _ at f
  unfold endBox at f
  refine ⟨h.toDense.move ?_,?_⟩
  · intro i lo hi
    exact q.steady.same i (by unfold stripe at lo;omega) (by unfold stripe at hi;omega)
  apply Eq.trans _ h.pointer
  have bound:PortScanArena.key t u.n=header t+8+physical u.n*12:=PortGauge.Deck.span _ _
  have b:=controlEq t u.n
  exact q.keep _ (by omega) (by omega) (by omega) (by omega)

theorem Swiveled.queue (q:Swiveled t u R x y rr s i j a b p₀ ms old post)
    (p:Loaded t u D l₀ x xs) : Loaded t u D (record l₀ (command s i j)) y xs := by
  refine ⟨q.plan.space,q.saved p.stored,?_,p.stock.account⟩
  cases command s i j with
  | fuse => exact p.stock.toReady
  | swing z r => exact p.stock.toReady.swing z r
  | scrub z r => exact p.stock.toReady.scrub z r
#print axioms Swiveled.cold
#print axioms Swiveled.queue
end PortUnary.Signed

