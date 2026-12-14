import BoardChronicleAwakeSwivel
import PortGrowthFrame
import PortShadowClock
import PortStripsLayout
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
open PortGauge.Trim.Yard (roof fence endBox)
open PortGauge.Trim.Yard.Files (Home rootCell links mirror)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit.Reopen.Gauge.Stack (retained update)
open PortSeat (Locked)
variable {num past:Nat→Nat} {xs:List Nat}
local notation "imageOut" => projected s p₀ i j a b
local notation "purse" => w.fuse s i j a b
namespace Swiveled
variable (q:Swiveled t u R x y rr s i j a b p₀ ms old post)
include q

theorem live : Live t u post y := by obtain ⟨_,_,_,v⟩:=q.layout; exact v.buffer
theorem value : y.value=x.value := by
  obtain ⟨_,fr,_,v⟩:=q.layout
  exact v.value.trans fr.val
theorem result : y.result=x.result := by
  obtain ⟨_,fr,_,v⟩:=q.layout
  exact v.result.trans fr.res

theorem keep (l:Nat) (lo:PortScanArena.key t u.n≤l)
    (hi:l<PortScanArena.limit u.n R)
    (out:l<R+258*N₀ ∨ R+262*N₀≤l)
    (off:l<R+280*N₀ ∨ R+281*N₀≤l) : y.index l=x.index l := by
  obtain ⟨_,fr,ar,v⟩:=q.layout
  have edit:Written t u _ y post:=⟨v.buffer,v.frame,v.value,v.result⟩
  have :=PortScanArena.below t u
  have :=PortFreshBank.before t u
  exact (edit.free ar l lo hi).trans (fr.fixed _ (by omega)
    (by unfold owner limit PortScanArena.mark;omega) (by unfold PortRole.bank;omega))

theorem steady : PortGrowth.Steady x y u.n R := by
  have :=q.plan.arena.above
  have :=PortScanArena.below t u
  exact ⟨fun i lo hi=>q.keep i (by omega) hi (by omega) (by omega),
    fun i _=>congrFun q.value i⟩

theorem saved (prior:PortFreshBank.Stored t u x xs) : PortFreshBank.Stored t u y xs := by
  have := PortScanArena.below t u
  have := PortFreshBank.before t u
  have := q.plan.arena.above
  have := PortScanArena.band u.n R
  apply prior.keep
  intro l lo hi
  exact q.keep _ (by omega) (by omega) (by omega) (by omega)

theorem zero (prior:PortClipVacant.Zero (FiveStore.eval old) xs) :
    PortClipVacant.Zero (FiveStore.eval post) xs :=
  PortScrub.emptySlots prior (.fire q.legal q.step (.stop _))

theorem sameBook (w:Books P) : w.fuse s i j a b=w := by
  have ne:=q.unary
  change w.respond s.desk _ _ _ (command s i j)=w
  cases e:command s i j <;> first|rfl|exact False.elim (ne e)

theorem parts :
    (futureLine).desk.shelf.B=s.desk.shelf.B ∧ (futureLine).desk.shelf.D=s.desk.shelf.D ∧
    (futureLine).desk.shelf.N=s.desk.shelf.N ∧ (futureLine).desk.shelf.E=s.desk.shelf.E := by
  have ne:=q.unary
  let lhs:=(command s i j).apply s.desk (s.desk.indexedFork i j) a b
  change lhs.shelf.B=_ ∧ lhs.shelf.D=_ ∧ lhs.shelf.N=_ ∧ lhs.shelf.E=_
  unfold lhs
  cases e:command s i j <;> first|exact ⟨rfl,rfl,rfl,rfl⟩|exact False.elim (ne e)

theorem sides : (futureLine).desk.shelf.axes=s.desk.shelf.axes := by
  obtain ⟨r,u,c,v⟩:=q.parts
  open ForestLine.Executable in rw [Shelf.axes,Shelf.axes,Shelf.rows,Shelf.rows,Shelf.cols,Shelf.cols,r,u,c,v]

theorem signed (prior:PortShadow.Signed u.n R x s.desk w) :
    PortShadow.Signed u.n R y (futureLine).desk (purse) := by
  rw [q.sameBook]
  intro l m
  unfold PortDeadlineMerge.key
  rw [q.value]
  exact prior l (q.sides ▸ m)

theorem strips (prior:PortStrips.Board t u R s.desk x) :
    PortStrips.Board t u R (futureLine).desk y := by
  have hi:=PortScanArena.band u.n R
  have start:=q.plan.arena.above
  have :=PortScanArena.below t u
  have keep₀:PortStrips.Preserved u.n R x y:=by
    intro i lo last
    unfold PortStrips.base at lo
    unfold PortStrips.output at last
    exact q.keep i (by omega) (by omega) (by omega) (by omega)
  have n:=prior.copy keep₀
  obtain ⟨r,d,c,e⟩:=q.parts
  exact ⟨n.pos,by rw [r];exact n.B,by rw [d];exact n.D,by rw [c];exact n.N,
    by rw [e];exact n.E,n.rows,n.cols⟩

theorem locked (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (prior:Locked x u.n R w routes) : Locked y u.n R (purse) (update s w routes) := by
  rw [q.sameBook,update,hit]
  have small:∀k∈w.cs,bud w k<N₀:=by
    intro k mk
    apply q.plan.bound
    rw [q.view.shelf,q.sides]
    exact (h.escrow.toNetwork.stalk mk).1
  have p:=q.plan.space.legal
  have room:2*0+1<N₀:=by unfold physical;omega
  have moved:=q.steady.locked room prior small
  refine ⟨?_,moved.holds⟩
  intro k m
  dsimp only
  simp only [retained m]
  exact moved.content _ m

end Swiveled

#print axioms Swiveled.steady
#print axioms Swiveled.strips
#print axioms Swiveled.locked
#print axioms Swiveled.signed
end PortUnary.Signed
