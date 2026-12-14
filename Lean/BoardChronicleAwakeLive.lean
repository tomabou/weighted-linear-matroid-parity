import BoardChronicleAwakeStock
import BoardChronicleNow
import BoardChronicleBids
import BoardUniform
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
abbrev Current (t:Table) (sc:Scalars P) (u:Input F P) (V:PortPrefix.Book F P) (x:Ctrl F P) :=
  PortEpoch.Later.Awake t sc u V x
variable {g:Current t sc u V x}

def receipt (V:PortPrefix.Book F P) (s:Frontline F P) (i j:Nat) (clock:Sample F P) :=
  put (singleBook V s i j) clock.shot

theorem Swiveled.nextLive
    (q:Swiveled t u g.R x y g.r g.X.line i j a b g.d g.ds g.s post)
    (hit:g.X.line.desk.meet=some (i,j))
    (bill:Debit g.ready D (g.X.fuse i j a b) E .edit)
    (clock:Sample F P) :
    ∃g':Current t sc u (receipt V g.X.line i j clock) y,
       g'.X=g.X.fuse i j a b ∧ g'.s=post ∧ g'.R=g.R ∧ g'.d=projected g.X.line g.d i j a b ∧
       g'.ds=g.ds ∧ g'.num=g.num ∧ g'.past=g.past ∧ g'.r=g.r ∧ g'.bid=g.bid := by
  have pos:=g.file.plan.space.legal
  have room:2*0+1<physical u.n:=by unfold physical;omega
  let g':Current t sc u (receipt V g.X.line i j clock) y:=
    {R:=g.R,s:=post,r:=g.r,bid:=g.bid,X:=g.X.fuse i j a b,d:=projected g.X.line g.d i j a b,
     ds:=g.ds,num:=g.num,past:=g.past,ready:=bill.after,view:=q.view,file:=q.ready g.file,
     signed:=q.signedVia g.view g.signed,loc:=q.steady.locator room g.loc,
     locked:=q.locked g.ready.state.mounted.st hit g.locked,strips:=q.stripsVia g.view g.strips,
     flags:=q.flagsNow g.flags,old:=q.real,prior:=q.heldAfter g.prior g.file.live.small,
     mirror:=g.mirror.event bill.event}
  exact ⟨g',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Site.perform (site:Site t full start fuse res) (g:Current t sc u V x)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (high:128≤header t) (entry:x.pc=addr (prefixAt t start res))
    (pair:(x.index 106,x.index 107)=(i,j))
    (un:command g.X.line i j≠.fuse) (a b:Nat) :
    ∃ y post j₀, Segment (PortController.step full sc u) x y j₀ ∧ j₀≤fuel t u.n+4 ∧ y.pc=res ∧
      Swiveled t u g.R x y g.r g.X.line i j a b g.d g.ds g.s post := by
  have st:=g.ready.state.mounted.st
  exact site.unary st hit same g.view g.file.plan g.file.tags high g.locked.content
    g.file.reg.base g.mirror g.ready.state.prior.main entry pair un g.file.live g.old a b

def instantaneous (sc:Scalars P) (g:Current t sc u V x) (l:Log F P)
    (eq:l.desk=g.X.line.desk) : Sample F P :=
  ⟨l,some 0,l.desk.shelf.rows,l.desk.shelf.cols,List.Perm.refl _,List.Perm.refl _,
    by rw [eq];exact g.ready.state.mounted.st.armed.ready.live.sparse⟩

theorem control (r:Log F P) (mr:r.Covered) (unif:r.Uniform) (v:Response) :
    (record r v).Covered ∧ (record r v).Uniform := by
  cases v with
  | fuse=>exact ⟨mr,unif⟩
  | swing _ _=>exact ⟨Log.coveredSwing mr,unif.swing⟩
  | scrub _ _=>exact ⟨mr,unif.scrub⟩

#print axioms Swiveled.nextLive
#print axioms Site.perform
#print axioms control
end PortUnary.Signed
