import BoardChronicleByTable
import BoardChronicleAwakeReshape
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

theorem tabulated (view:AwakeView s.desk p₀ s.mark ms) (mi:i∈s.desk.shelf.axes) (mj:j∈s.desk.shelf.axes) (si:s.desk.s.g.role i=.plus) (sj:s.desk.s.g.role j=.plus) :
    table (image) i j=table s i j := by
  simp only [table,mode,view.prev i mi si,view.prev j mj sj,view.tags i mi,view.tags j mj]

theorem modeCue (view:AwakeView s.desk p₀ s.mark ms) (mi:i∈s.desk.shelf.axes) (si:s.desk.s.g.role i=.plus) (j:Nat) :
    cue p₀ (mode s i j)=cue s.desk (mode s i j) := by
  unfold mode
  split
  · rfl
  split <;> simp only [cue,send,view.entry mi si,view.side]

theorem shadowCue (view:AwakeView s.desk p₀ s.mark ms)
    (mi:i∈s.desk.shelf.axes) (mj:j∈s.desk.shelf.axes) (si:s.desk.s.g.role i=.plus) (sj:s.desk.s.g.role j=.plus) :
    cue p₀ (table s i j)=cue s.desk (table s i j) := by
  unfold table
  split
  · exact modeCue view mj sj _
  split
  · exact modeCue view mi si _
  rfl

theorem byView (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j) (view:AwakeView s.desk p₀ s.mark ms)
    (d:Directory T N x p₀.s) (t:Tagged T N x ms) (low:26<T)
    (base:x.index 12=T) (dim:x.index 1=N)
    (pair:(x.index 106,x.index 107)=(i,j)) (mi:i<N) (mj:j<N) :
    ∃y,Runs sc u classify x y (25*N+40) ∧ Quiet x y ∧ y.index 12=T ∧
      Branch y (command s i j) ∧ Screen y s.desk (command s i j) := by
  have v:=h.armed.ready.live
  obtain ⟨r,c⟩:=rowFirst v hit
  obtain ⟨⟨_,si,sj⟩,_,edge⟩:=v.found hit
  have li:=v.live si
  have lj:=v.live sj
  have eqJ:p₀.s.g.pos j=true:=by rw [view.side,h.armed.ready.side.1 _ r]
  have eqI:p₀.s.g.pos i=false:=by rw [view.side,h.armed.ready.side.2 _ c]
  have a:p₀.s.prev (p₀.s.g.block j)=some i→p₀.s.g.pos (p₀.s.entry j)=p₀.s.g.pos j:=by
    rw [view.prev j lj sj,view.side,view.entry lj sj]
    exact fun prev=>tagEq h sj prev edge
  have b:p₀.s.prev (p₀.s.g.block i)=some j→p₀.s.g.pos (p₀.s.entry i)=p₀.s.g.pos i:=by
    rw [view.prev i li si,view.side,view.entry li si]
    exact fun prev=>tagEq h si prev edge.symm
  obtain ⟨y,res,fr,ptr,choice,screen⟩:=byTable (s:=image) sc u eqJ eqI a b d t low base dim pair mi mj
  rw [tabulated view li lj si sj] at choice screen
  rw [commandEq v hit same]
  refine ⟨_,res,fr,ptr,choice,?_⟩
  change Screen y p₀ (table s i j) at screen
  unfold Screen at screen
  rw [shadowCue view li lj si sj] at screen
  exact screen

#print axioms byView
end PortUnary.Signed
