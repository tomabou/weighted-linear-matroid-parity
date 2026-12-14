import BoardChronicleAwakeSpin
import PortChartSignedShear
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
open PortScrub (Written)
open PortChart.Exit.SignedSweep (space)
open PortChart.Exit.Chronicle (singleCharge)
def projected (s:Frontline F P) (p:Desk F P) (i j a b:Nat) :=
  reshape (s.fuseAt i j a b).desk ((command s i j).apply p (s.desk.indexedFork i j) a b)
local notation "imageOut" => projected s p₀ i j a b

theorem returnedPlan (f:Returned t u post x y)
    (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms) :
    Plan t u R y rr p₀ ∧ Tagged T₀ N₀ y ms := by
  have edit:Written t u x y post:=⟨f.buffer,f.frame,f.value,f.result⟩
  refine ⟨⟨edit.arena p.arena,space p.space edit,edit.buffer.live.factors.dim,
    p.dir.copy ?_,edit.data p.arena p.encoded,p.sides,p.clear,p.bound,
    p.words.copy (edit.same p.arena) p.bound,?_⟩,?_⟩
  · intro i m h
    unfold PortArm.limit at h
    unfold PortScanArena.mark at m h
    exact edit.region p.arena _ (by omega) (by omega)
  · intro i m
    unfold PortDeadlineMerge.key
    rw [edit.val]
    exact p.prices i m
  intro i m
  refine (edit.region p.arena _ ?_ ?_).trans (tags i m)
  all_goals unfold bank PortScanArena.mark;omega

theorem arrange (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (view:AwakeView s.desk p₀ s.mark ms) (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (high:128≤header t) (hooks:Hooks x u.n R w routes) (reg:hold)
    (old:Mirror s w routes) (lib:Library u s w routes storage)
    (pair:(x.index 106,x.index 107)=(i,j)) (un:command s i j≠.fuse)
    (legal:(op).Legal N₀) (a b:Nat) :
    ∃y,Runs sc u (panel t ;;ₚ swingOrScrub) x y (590*N₀+144) ∧
      Addressed t u R x y rr (s.fuseAt i j a b).desk (projected s p₀ i j a b) (s.fuseAt i j a b).mark ms (op) := by
  obtain ⟨v,first,quiet,base,branch,ok⟩:=panelAlias h hit same view p tags pair
  obtain ⟨plan,sign⟩:=afterPanel p tags high quiet
  have small:∀k∈w.cs,bud w k<N₀:=by
    intro k mk
    apply p.bound
    rw [view.shelf]
    exact (h.escrow.toNetwork.stalk mk).1
  obtain ⟨live,bank⟩:=panelHooks p high quiet hooks reg small
  have v₀:=h.armed.ready.live
  have routed:=v₀.routed h.armed.ready.active hit (v₀.forkRead hit same)
  obtain ⟨y,rest,f⟩:=spinNow h view plan sign high live bank old lib base branch routed rfl un
    (ok.2 un) legal a b
  exact ⟨_,(first.seq rest).mono (by omega),f.frame.tail quiet,f.view,f.plan,f.tags,f.code⟩

def swivel (t:Table) := (panel t ;;ₚ swingOrScrub) ;;ₚ code t
def fuel (t:Table) (n:Nat) := 590*physical n+144+fee t n

structure Swiveled (t:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P) (rr:Roster)
    (s:Frontline F P) (i j a b:Nat) (p:Desk F P) (ms:Nat→Option Nat)
    (old post:Store F) : Prop where
  layout:∃z,SpinFrame x z u.n R ∧ Arena t u R z ∧ Returned t u post z y
  plan:Plan t u R y rr (projected s p i j a b)
  tags:Tagged (PortScanArena.mark u.n R) (physical u.n) y ms
  view:AwakeView (s.fuseAt i j a b).desk (projected s p i j a b) (s.fuseAt i j a b).mark ms
  legal:(cue s.desk (command s i j)).Legal (physical u.n)
  unary:command s i j≠.fuse
  step:FiveStore.step old ((cue s.desk (command s i j)).code F)=some post
  width:FiveStore.width post=FiveStore.width old
  real:Realized (s.fuseAt i j a b) post

theorem swivelRun (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (view:AwakeView s.desk p₀ s.mark ms) (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (high:128≤header t) (hooks:Hooks x u.n R w routes) (reg:hold)
    (mr:Mirror s w routes) (lib:Library u s w routes storage)
    (pair:(x.index 106,x.index 107)=(i,j)) (un:command s i j≠.fuse)
    (buf:Live t u old x) (base:Realized s old) (a b:Nat) :
    ∃y post,Runs sc u (swivel t) x y (fuel t u.n) ∧
       Swiveled t u R x y rr s i j a b p₀ ms old post := by
  have inRange:Within N₀ s:=by
    intro i mi
    exact p.bound _ (by rw [view.shelf];exact mi)
  obtain ⟨legal,post,edit,len,real⟩:=thin h hit same un base inRange a b
  obtain ⟨o,started,f⟩:=arrange h hit same view p tags high hooks reg mr lib pair un legal a b
  have pr:=f.frame.safe high
  obtain ⟨y,done,back⟩:=execute sc (pr.buffer p.arena buf) f.code legal edit
  obtain ⟨plan,tag⟩:=returnedPlan back f.plan f.tags
  exact ⟨_,_,started.seq done,⟨_,f.frame,f.plan.arena,back⟩,plan,tag,f.view,legal,un,edit,len,real⟩

#print axioms returnedPlan
#print axioms arrange
#print axioms swivelRun
end PortUnary.Signed
