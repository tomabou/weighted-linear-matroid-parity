import BoardChronicleAwakeShadow
import BoardChronicleMirrorEvent
import PortSwingWords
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

theorem panelAlias (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j) (view:AwakeView s.desk p₀ s.mark ms)
    (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (pair:(x.index 106,x.index 107)=(i,j)) :
    ∃y,Runs sc u (panel t) x y (449*N₀+106) ∧ Untouched x y 10 27 ∧
      y.index 12=T₀ ∧ Branch y (command s i j) ∧ Screen y s.desk (command s i j) := by
  have gt:27<T₀:=by have := (PortArm.room p.arena).2.1;unfold PortScanArena.mark;omega
  obtain ⟨v,run,pre,atV⟩:=PortArm.addressRun sc p.space p.arena p.size
  have dir:Directory T₀ N₀ v p₀.s:=p.dir.copy fun _ l _=>pre.keep _ (by omega)
  have tag:Tagged T₀ N₀ v ms:=by
    intro i hi
    rw [pre.keep _ (by unfold bank;omega)]
    exact tags i hi
  have pts:(v.index 106,v.index 107)=(i,j):=by
    rw [pre.keep 106 (by decide),pre.keep 107 (by decide),pair]
  have live:=h.armed.ready.live
  obtain ⟨_,a,b⟩:=(live.found hit).1
  have inRange:Within N₀ s:=by
    intro i mi
    exact p.bound _ (by rw [view.shelf];exact mi)
  obtain ⟨y,q,fr,out⟩:=byView h hit same view dir tag (by omega)
    (by simpa [slot] using atV.ptr) atV.dim pts (inRange _ (live.live a)) (inRange _ (live.live b))
  exact ⟨y,(run.seq q).mono (by omega),Worn.surface pre fr,out⟩

theorem afterPanel (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (high:128≤header t) (f:Untouched x y 10 27) :
    Plan t u R y rr p₀ ∧ Tagged T₀ N₀ y ms := by
  have :=PortScanArena.below t u
  have :=p.arena.above
  have lo:128≤T₀:=by unfold PortScanArena.mark;omega
  have w:=Worn.paint f (Redrawn.refl _ T₀ N₀)
  have pr:=w.safe high
  have mask:=pr.mask p.arena
  refine ⟨⟨pr.arena p.arena,mask.space p.space ((pr.strong p.arena.above).2.1.trans p.space.dim),
    (f.same _ (by decide)).trans p.size,p.dir.copy (fun _ l _=>f.same _ (by omega)),
    mask.encoded p.encoded,p.sides,p.clear,p.bound,?_,?_⟩,w.tagged (by omega) tags⟩
  · intro i m
    exact (f.same _ (by unfold PortRole.bank;omega)).trans (p.words _ m)
  intro i m
  unfold PortDeadlineMerge.key
  rw [f.val]
  exact p.prices i m

theorem panelHooks (p:Plan t u R x rr p₀) (high:128≤header t)
    (f:Untouched x y 10 27) (hooks:Hooks x u.n R w routes)
    (reg:hold) (buds:∀k∈w.cs,bud w k<N₀) :
    Hooks y u.n R w routes ∧ y.index (R+298*physical u.n)=vault u.n R := by
  have :=PortScanArena.below t u
  have :=p.arena.above
  refine ⟨hooks.move buds ?_ ?_,(f.same _ (by omega)).trans reg⟩
  · intro i l _
    unfold handle vault at l
    exact f.same _ (by omega)
  intro i l _
  unfold depot vault at l
  exact f.same _ (by omega)

#print axioms panelAlias
#print axioms afterPanel
#print axioms panelHooks
end PortUnary.Signed
