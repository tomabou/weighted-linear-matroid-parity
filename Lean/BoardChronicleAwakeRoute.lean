import BoardChronicleAwakeProbe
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

theorem armRun (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (view:AwakeView s.desk p₀ s.mark ms) (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (high:128≤header t) (hooks:Hooks x u.n R w routes) (reg:hold)
    (mr:Mirror s w routes) (lib:Library u s w routes storage)
    (arm:Decision t u R x z s i j) (un:command s i j≠.fuse)
    (buf:Live t u old x) (base:Realized s old) (a b:Nat) :
    ∃y post,Runs sc u (route t) z y (141*N₀+38+fee t u.n) ∧
       Swiveled t u R x y rr s i j a b p₀ ms old post := by
  have active:Within N₀ s:=by intro i m;exact p.bound _ (by rw [view.shelf];exact m)
  obtain ⟨legal,post,edit,len,real⟩:=thin h hit same un base active a b
  obtain ⟨plan,sign⟩:=afterPanel p tags high arm.quiet
  have small:∀k∈w.cs,bud w k<N₀:=fun _ mk=>active _ (h.escrow.toNetwork.stalk mk).1
  obtain ⟨live,bank⟩:=panelHooks p high arm.quiet hooks reg small
  have v₀:=h.armed.ready.live
  have routed:=v₀.routed h.armed.ready.active hit (v₀.forkRead hit same)
  obtain ⟨v,rest,f⟩:=spinNow h view plan sign high live bank mr lib arm.atBase arm.arm routed rfl un
    (arm.mode.2 un) legal a b
  have fr:=f.frame.tail arm.quiet
  obtain ⟨y,done,back⟩:=execute sc ((fr.safe high).buffer p.arena buf) f.code legal edit
  obtain ⟨plan',tag'⟩:=returnedPlan back f.plan f.tags
  exact ⟨_,_,rest.seq done,⟨_,fr,f.plan.arena,back⟩,plan',tag',f.view,legal,un,edit,len,real⟩

theorem Swiveled.jumpTo (q:Swiveled t u R x y rr s i j a b p₀ ms old post) (pc:Nat) :
    Swiveled t u R x (jump y pc) rr s i j a b p₀ ms old post := by
  obtain ⟨z,fr,ar,r⟩:=q.layout
  have r':Returned t u post z (jump y pc):=⟨r.buffer,r.frame,r.value,r.result⟩
  have p:=q.plan
  have step:Plan t u R (jump y pc) rr (projected s p₀ i j a b):=
    ⟨⟨p.arena.above,p.arena.safe,p.arena.first,p.arena.last⟩,
     ⟨⟨p.space.dim,p.space.pairs,p.space.small,p.space.room⟩,
       p.space.rank,p.space.high,p.space.even,p.space.legal⟩,p.size,p.dir.copy (fun _ _ _=>rfl),
       p.encoded,p.sides,p.clear,p.bound,p.words,p.prices⟩
  exact ⟨⟨_,fr,ar,r'⟩,step,q.tags,q.view,q.legal,q.unary,q.step,q.width,q.real⟩

theorem Site.pick (l:Site t full start fuse res)
    (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j) (view:AwakeView s.desk p₀ s.mark ms)
    (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (entry:x.pc=addr (prefixAt t start res)) (pair:(x.index 106,x.index 107)=(i,j)) :
    ∃ y j₀, Segment (PortController.step full sc u) x y j₀ ∧ j₀≤449*N₀+109 ∧
      Decision t u R x y s i j ∧
      (command s i j=.fuse→y.pc=fuse) ∧ (command s i j≠.fuse→y.pc=addr start) := by
  obtain ⟨y,run,q⟩:=probeRun h hit same view p tags pair
  by_cases yes:command s i j=.fuse
  · obtain ⟨k,g,m⟩:=l.check run entry fuse (fun _=>rfl) (fun no=>False.elim (no (q.testEq.mpr yes)))
    exact ⟨_,_,g,m,q.next _,fun _=>rfl,fun no=>False.elim (no yes)⟩
  obtain ⟨k,g,m⟩:=l.check run entry (addr start)
    (fun p=>False.elim (yes (q.testEq.mp p))) (fun _=>rfl)
  exact ⟨_,_,g,m,q.next _,fun no=>False.elim (yes no),fun _=>rfl⟩

theorem Site.unary (l:Site t full start fuse res)
    (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (view:AwakeView s.desk p₀ s.mark ms) (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (high:128≤header t) (hooks:Hooks x u.n R w routes) (reg:hold)
    (mr:Mirror s w routes) (lib:Library u s w routes storage)
    (entry:x.pc=addr (prefixAt t start res)) (pair:(x.index 106,x.index 107)=(i,j))
    (un:command s i j≠.fuse) (buf:Live t u old x) (base:Realized s old) (a b:Nat) :
    ∃y post j₀, Segment (PortController.step full sc u) x y j₀ ∧ j₀≤fuel t u.n+4 ∧ y.pc=res ∧
       Swiveled t u R x y rr s i j a b p₀ ms old post := by
  obtain ⟨z,k₀,read,fee₀,arm,_,pc⟩:=l.pick h hit same view p tags entry pair
  obtain ⟨y,post,r,g⟩:=armRun h hit same view p tags high hooks reg mr lib arm un buf base a b
  obtain ⟨k₁,body,fee₁⟩:=PortReplayAt.invoke l.graft (pc un) r
  exact ⟨_,_,_,PortController.join read body,by unfold fuel;omega,rfl,g.jumpTo _⟩

#print axioms Site.pick
#print axioms Site.unary
end PortUnary.Signed
