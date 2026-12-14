import BoardChronicleAwakeBooked
import BoardChronicleStockCold
import BoardChronicleSingleMark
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


open PortEpoch.Later (Resources)
open PortChart.Exit.Chronicle (spotUnary)
variable {xs:List Nat}

theorem Swiveled.resources
    {h:Current t sc u (receipt V g.X.line i j clock) y}
    (q:Swiveled t u g.R x y g.r g.X.line i j a b g.d g.ds g.s h.s)
    (p:Resources g D label pts l₀ xs)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (booked:AwakeBooked h D mark₀ (pts++[clock]) (record l₀ (command g.X.line i j)))
    (eq:h.X=g.X.fuse i j a b) (ar:h.R=g.R) (num:h.num=g.num) :
    Resources h D mark₀ (pts++[clock]) (record l₀ (command g.X.line i j)) xs := by
  have st:=g.ready.state.mounted.st
  have v:=st.armed.ready
  have act:=v.live.routed v.active hit (v.live.forkRead hit same)
  have hl:=spotUnary st act rfl q.unary p.present q.step p.claims a b
  refine ⟨booked,q.queue p.stock,q.zero p.zero,?_,?_,?_,?_,q.result.trans p.empty,?_,?_⟩
  · rw [eq,num,Sheet.fuse]
    simp only [q.sameBook]
    exact p.slotted
  · rw [eq]
    exact hl.1
  · rw [eq]
    change PortCue.ActiveClaims _ _ ((V.log.edits++[(cue g.X.line.desk
      (command g.X.line i j)).code F]).foldl FiveStoreLayout.record FiveStoreLayout.empty)
    rw [List.foldl_append]
    exact hl.2
  · rw [ar];exact p.area
  · rw [ar,eq,Sheet.fuse]
    have c:=q.cold p.cold p.area g.strips.pos
    simp only [q.sameBook]
    exact c
  · rw [eq]
    apply p.limit.subset _ _ rfl
    · change (g.X.line.fuseAt i j a b).desk.shelf.axes ⊆ _
      exact fun _ m => q.sides ▸ m
    change (g.X.book.fuse g.X.line i j a b).cs ⊆ _
    exact fun _ m=>q.sameBook g.X.book ▸ m

#print axioms Swiveled.resources
end PortUnary.Signed

