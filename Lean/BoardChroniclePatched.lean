import BoardChronicleSwitch
namespace PortUnary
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


def chooseArm := classify ;;ₚ switch

theorem switched (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (d:Directory T₀ N₀ x s.desk.s) (tags:Tagged T₀ N₀ x s.mark)
    (room:Space t u x) (arena:Arena t u R x)
    (dim:x.index 1=N₀) (pair:(x.index 106,x.index 107)=(i,j))
    (inRange:Within N₀ s) (un:command s i j≠.fuse) (valid:(op).Legal N₀) (a b:Nat) :
    ∃y,Runs sc u (panel t ;;ₚ switch) x y (476*N₀+124) ∧ Worn x y T₀ N₀ ∧
      Directory T₀ N₀ y (s.fuseAt i j a b).desk.s ∧ Tagged T₀ N₀ y (s.fuseAt i j a b).mark ∧
      Prepared y (op) := by
  obtain ⟨v,run,keep,key,branch,q⟩:=panelRun h hit same d tags room arena dim pair inRange
  have low:27<T₀:=by have := (PortArm.room arena).2.1;unfold PortScanArena.mark;omega
  have dd:Directory T₀ N₀ v s.desk.s:=d.copy fun _ l _=>keep.same _ (by omega)
  obtain ⟨y,e,c,di,mark⟩:=switching (s:=s) sc u (by omega) dd key
    ((keep.same 1 (by decide)).trans dim) branch un (q.2 un) valid (s.desk.indexedFork i j) a b
  have f:=Worn.paint keep c
  have sameMark:(s.fuseAt i j a b).mark=s.mark:=mark
  exact ⟨y,(run.seq e).mono (by omega),f,di,sameMark.symm ▸ f.tagged low tags,
    c.prepared (by omega) (q.2 un)⟩

def patch (t:Table) := (panel t ;;ₚ switch) ;;ₚ code t
def billed (t:Table) (n:Nat) := 476*physical n+124+fee t n

structure Patched (t:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P) (s:Frontline F P)
    (post:Store F) : Prop where
  live : Live t u post y
  arena : Arena t u R y
  directory : Directory (PortScanArena.mark u.n R) (physical u.n) y s.desk.s
  tagged : Tagged (PortScanArena.mark u.n R) (physical u.n) y s.mark
  value : y.value=x.value
  result : y.result=x.result
  keep : ∀l,PortFreshBank.top t u≤l→l<PortScanArena.limit u.n R→
    l<owner (PortScanArena.mark u.n R) (physical u.n) 0 ∨
    limit (PortScanArena.mark u.n R) (physical u.n)≤l → y.index l=x.index l
  field : ∀l,RollRoute.reserve t≤l→l<PortScanArena.limit u.n R→y.field l=x.field l

theorem Worn.done (f:Worn x y T₀ N₀) (aa:Arena t u R y) (high:128≤header t)
    (d:Directory T₀ N₀ y s.desk.s) (tag:Tagged T₀ N₀ y s.mark)
    (fin:Returned t u post y z) :
    Patched t u R x z s post := by
  have := PortScanArena.below t u
  have := PortFreshBank.before t u
  have := PortScanArena.band u.n R
  have := aa.above
  have := (PortArm.room aa).2.1
  obtain ⟨ar,idx,field⟩:=fin.arena aa
  refine ⟨fin.buffer,ar,d.copy ?_,?_,fin.value.trans f.val,fin.result.trans f.res,?_,?_⟩
  · intro i mi hi
    unfold limit at hi;unfold PortScanArena.mark at mi hi
    exact idx _ (by omega) (by omega)
  · intro i hi
    rw [idx _ (by unfold bank PortScanArena.mark;omega) (by unfold bank PortScanArena.mark;omega)]
    exact tag i hi
  · intro i mi hi safe
    exact (idx i mi hi).trans (f.keep _ (by omega) safe)
  exact fun i mi hi=>(field _ mi hi).trans (congrFun f.field i)

theorem patched (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (d:Directory T₀ N₀ x s.desk.s) (tags:Tagged T₀ N₀ x s.mark)
    (room:Space t u x) (arena:Arena t u R x) (high:128≤header t)
    (pair:(x.index 106,x.index 107)=(i,j))
    (inRange:Within N₀ s) (un:command s i j≠.fuse)
    (buf:Live t u old x) (base:Realized s old) (a b:Nat) :
    ∃y post,Runs sc u (patch t) x y (billed t u.n) ∧ Patched t u R x y (s.fuseAt i j a b) post ∧
      FiveStore.step old ((op).code F)=some post ∧ FiveStore.width post=FiveStore.width old ∧
      Realized (s.fuseAt i j a b) post := by
  obtain ⟨legal,post,edit,len,real⟩:=thin h hit same un base inRange a b
  obtain ⟨o,started,frame,dir,sign,prep⟩:=switched h hit same d tags room arena
    buf.live.factors.dim pair inRange un legal a b
  have p:=frame.safe high
  obtain ⟨y,done,back⟩:=execute sc (p.buffer arena buf) prep legal edit
  exact ⟨y,post,started.seq done,frame.done (p.arena arena) high dir sign back,edit,len,real⟩


#print axioms switched
#print axioms patched
end PortUnary
