import BoardChronicleAwakeBooked
import PortEpochSelectResume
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
open PortEpoch.Later.Selection (Frame resume)
variable {xs:List Nat}

theorem Decision.frame (v:Decision t u R x y s i j)
    (high:128≤header t) (arena:Arena t u R x) : Frame t u R x y := by
  have := PortRole.space arena high
  refine ⟨⟨fun _ low _ _=>v.quiet.same _ (by omega),
    fun _ _=>congrFun v.quiet.field _,fun _ _ _=>congrFun v.quiet.val _,v.quiet.res⟩,
    fun _ low _ _=>v.quiet.same _ (by omega),fun _ _ _=>congrFun v.quiet.val _⟩

theorem Site.ordinary (site:Site t full start fuse res)
    (g:Current t sc u V x) (p:Resources g D label pts l₀ xs)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (high:128≤header t) (entry:x.pc=addr (prefixAt t start res))
    (pair:(x.index 106,x.index 107)=(i,j))
    (act:command g.X.line i j=.fuse) (legal:u.Legal) :
    ∃y j₀,∃m:Frame t u g.R x y,Segment (PortController.step full sc u) x y j₀ ∧
      j₀≤449*physical u.n+109 ∧ y.pc=fuse ∧
      (y.index 106,y.index 107)=(i,j) ∧ Resources (resume g high m) D label pts l₀ xs ∧
      Decision t u g.R x y g.X.line i j := by
  obtain ⟨y,j₀,run,fee,q,pc,_⟩:=site.pick g.ready.state.mounted.st hit same g.view
    g.file.plan g.file.tags entry pair
  have m:=q.frame high g.file.plan.arena
  exact ⟨y,j₀,m,run,fee,pc act,by rw [q.quiet.same 106 (by decide),q.quiet.same 107 (by decide),pair],
    m.resources high legal p,q⟩

#print axioms Decision.frame
#print axioms Site.ordinary
end PortUnary.Signed

