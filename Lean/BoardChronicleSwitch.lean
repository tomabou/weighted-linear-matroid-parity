import BoardChronicleRedraw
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
def switch := equal 25 26 redraw (block [])
def panel (t:Table) := PortArm.address t ;;ₚ classify

structure Worn (x y:Ctrl F P) (T N:Nat) : Prop where
  keep:∀i,i<10 ∨ 27<i→i<owner T N 0 ∨ limit T N≤i→y.index i=x.index i
  field:y.field=x.field
  val:y.value=x.value
  res:y.result=x.result

theorem Worn.surface (a:PortArm.Quiet x y) (b:Quiet y z) : Untouched x z 10 27 :=
  ⟨fun _ h=>(b.same _ (by omega)).trans (a.keep _ (by omega)),
   b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem Worn.paint (a:Untouched x y 10 27) (b:Redrawn y z T N) : Worn x z T N :=
  ⟨fun i h m=>(b.keep _ (by omega) m).trans (a.same _ h),
   b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem Worn.safe (f:Worn x y T₀ N₀) (high:128≤header t) : Protected t u R x y := by
  have :=PortScanArena.band u.n R
  refine ⟨?_,fun i _=>congrFun f.field i,fun i _ _=>congrFun f.val i,f.res⟩
  intro i l _ e
  exact f.keep i (by omega) (by unfold owner limit PortScanArena.mark;omega)

theorem Worn.tagged (f:Worn x y T N) (low:27<T) (tag:Tagged T N x mark) :
    Tagged T N y mark := by
  intro i hi
  exact (f.keep _ (by unfold bank;omega) (.inr (by unfold limit bank;omega))).trans (tag _ hi)

theorem panelRun (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (d:Directory T₀ N₀ x s.desk.s) (tags:Tagged T₀ N₀ x s.mark)
    (room:Space t u x) (arena:Arena t u R x)
    (dim:x.index 1=N₀) (pair:(x.index 106,x.index 107)=(i,j))
    (inRange:Within N₀ s) :
    ∃y,Runs sc u (panel t) x y (449*N₀+106) ∧ Untouched x y 10 27 ∧
      y.index 12=T₀ ∧ Branch y (command s i j) ∧ Screen y s.desk (command s i j) := by
  have gt:27<T₀:=by have := (PortArm.room arena).2.1;unfold PortScanArena.mark;omega
  obtain ⟨v,run,pre,atV⟩:=PortArm.addressRun sc room arena dim
  have dir:Directory T₀ N₀ v s.desk.s:=d.copy fun _ l _=>pre.keep _ (by omega)
  have tag:Tagged T₀ N₀ v s.mark:=by
    intro i hi
    rw [pre.keep _ (by unfold bank;omega)]
    exact tags i hi
  have pts:(v.index 106,v.index 107)=(i,j):=by
    rw [pre.keep 106 (by decide),pre.keep 107 (by decide),pair]
  have live:=h.armed.ready.live
  obtain ⟨_,a,b⟩:=(live.found hit).1
  obtain ⟨y,q,fr,out⟩:=verified h hit same dir tag (by omega)
    (by simpa [slot] using atV.ptr) atV.dim pts (inRange _ (live.live a)) (inRange _ (live.live b))
  exact ⟨y,(run.seq q).mono (by omega),Worn.surface pre fr,out⟩

theorem switching (sc:Scalars P) (u:Input F P) (low:26<T)
    (d:Directory T N x s.desk.s) (base:x.index 12=T) (dim:x.index 1=N)
    (branch:Branch x o) (un:o≠.fuse) (prep:Prepared x (cue s.desk o))
    (legal:(cue s.desk o).Legal N) (c:Cutout) (a b:Nat) :
    ∃y,Runs sc u switch x y (27*N+18) ∧ Redrawn x y T N ∧
      Directory T N y (o.apply s.desk c a b).s ∧ o.next s.desk c b s.mark=s.mark := by
  cases o with
  | fuse=>exact False.elim (un rfl)
  | scrub i r=>
    have skip:Runs sc u (block []) x x 0:=straight sc u x []
    exact ⟨x,(Runs.ne branch skip _).mono (by omega),.refl _ _ _,d,rfl⟩
  | swing i r=>
    obtain ⟨y,p,q,di⟩:=redrawRun (i:=i) sc u low d base dim prep.labels.1 prep.labels.3 legal.1 legal.2.2
    exact ⟨_,(Runs.eq branch p _).mono (by omega),q,di,rfl⟩

#print axioms switching
#print axioms panelRun
end PortUnary

