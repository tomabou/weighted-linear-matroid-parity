import PortRouseRise
import PortRoleCircuit
import PortChartGaugeRisePark
namespace PortRouse
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit (Books Vault OpenPhase area)
open PortChart.Exit.Reopen (bud tip)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner Marked)
open PortSeat (Locator Locked Hooks Held Owns ownerIndex handle depot table freshMask freshStripe headMasks)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {c : Cutout} {w : Books P} {routes : Nat→List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {st : FiveStore.Store F} {b : Desk F P} {labels : Nat→Option Nat}
  {num past : Nat→Nat} {storage : Nat→Nat→List Nat}
open PortChart.Exit (Station Mirror Library)
open PortOwnerView (AwakeView reshape)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortScrub (atStep atRun)

open PortRole (Duplex)

theorem ambient (p : Plan t u R x rr b) (wide : 128≤header t) (f : PortRole.Safe u.n R x y) :
    Arena t u R y ∧ Space t u y := by
  have a:=PortFreshBank.before t u
  have l:=p.arena.above
  have o:=PortScanArena.order t u
  have w:=PortScanArena.below t u
  have h : y.index (header t+1)=x.index (header t+1):=f.keep _ (by omega) (by unfold bank;omega)
  have g (i) (lo : header t≤i) (hi : i<R) := f.keep i (by omega) (by unfold bank;omega)
  have s:=p.space
  exact ⟨(f.protect wide).arena p.arena,
    ⟨(g _ (by omega) (by omega)).trans s.dim,(g _ (by omega) (by omega)).trans s.pairs,
      s.small,by rw [h];exact s.room⟩,
    (g _ (by omega) (by omega)).trans s.rank,by rw [h];exact s.high,s.even,s.legal⟩

def stamp := block [.mov 30 106,.mov 31 107] ;;ₚ PortArm.Stack.wake
def cmd (t : Table) := (trigger t ;;ₚ PortArm.address t) ;;ₚ stamp

theorem patchRun (h : Station sc u f w) (p : Library u f w routes storage)
    (q : Mirror f w routes) (disc : f.desk.discover=some (i,j))
    (view : AwakeView f.desk b f.mark labels)
    (plan : Plan t u R x rr b) (wide : 128≤header t)
    (tag : Tagged (mark u.n R) (physical u.n) x labels)
    (hooks : Hooks x u.n R w routes) (reg : x.index (R+298*physical u.n)=vault u.n R)
    (win : PortClockShift.pair x=(i,j)) :
    ∃y,Runs sc u (cmd t) x y (1334*physical u.n+246) ∧
      Duplex u.n R x y ∧ Words u.n R y (f.rising i j).desk ∧
      Directory (mark u.n R) (physical u.n) y (result f b i j).s := by
  have old:=h.armed.ready.live
  have edge := (old.discovered disc).2.2.2.2
  obtain ⟨mi,mj⟩:=Shelf.places old.sparse edge
  have small : j<physical u.n:=plan.bound _ (by rwa [view.shelf])
  have left : i<physical u.n:=plan.bound _ (by rwa [view.shelf])
  have low:=(PortRole.space plan.arena wide).2.2
  have hit : x.index 106=i ∧ x.index 107=j:=Prod.mk.inj win
  obtain ⟨z,e,s,roles⟩:=triggerRun h p q disc view plan wide tag hooks reg hit.2
  obtain ⟨ar,sp⟩:=ambient plan wide s
  obtain ⟨v,g,touch,a⟩:=PortArm.addressRun sc sp ar
    ((s.keep 1 (by decide) (by unfold bank;omega)).trans plan.size)
  let d:=setI (setI v 30 (v.index 106)) 31 (v.index 107)
  have ch : Runs sc u (block [.mov 30 106,.mov 31 107]) v d 2 := straight sc u _ _
  have same (l) (m : l<10∨37<l) : d.index l=z.index l :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (touch.keep _ (by omega)))
  have fixed (l) (m : l<10∨37<l) (k : l<bank u.n R∨bank u.n R+physical u.n≤l) :=
    (same l m).trans (s.keep l m k)
  have root : d.index 12=mark u.n R:=a.ptr
  have addr : d.index 30=i :=
    (touch.keep _ (by decide)).trans ((s.keep _ (by decide) (by unfold bank;omega)).trans hit.1)
  have recv : d.index 31=j :=
    (touch.keep _ (by decide)).trans ((s.keep _ (by decide) (by unfold bank;omega)).trans hit.2)
  have dir:=plan.dir.copy (y:=d) (fun l a b=>fixed _ (by unfold mark at a;omega)
    (by unfold PortArm.limit mark at b;unfold bank;omega))
  obtain ⟨y,step,m,k⟩:=PortArm.Stack.wakeRun sc u (by unfold mark;omega) dir addr recv left small
    root (f.pool j)
  refine ⟨y,((e.seq g).seq (ch.seq step)).mono (by omega),
    ⟨fun l a b c=>(m.same l (by omega) (by unfold PortArm.limit;omega)).trans (fixed l a c),
      m.field.trans (touch.field.trans s.field),m.val.trans (touch.val.trans s.val),
      m.res.trans (touch.res.trans s.res)⟩,?_,?_⟩
  · intro l ml
    rw [m.same _ (by unfold bank;omega) (by unfold PortArm.limit mark bank;omega),
      same _ (by unfold bank;omega),roles _ ml]
  exact ⟨k.slots,k.links.prev,k.links.gate,k.links.name⟩

#print axioms ambient
#print axioms patchRun

end PortRouse
