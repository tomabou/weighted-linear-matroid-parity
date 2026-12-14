import PortRouseReady
import PortDeepAwakeToll
import BoardChronicleMirrorEvent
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

open PortEpoch.Later (Awake)
open PortChart.Exit.SignedSweep (Flags)
open PortRole (Duplex)
variable {W₀ : PortPrefix.Book F P} {g₀ : Awake t sc u W₀ x}

theorem flags (m : Duplex u.n g₀.R x y) :
    Flags t u g₀.bid g₀.X.line y := by
  have l:=StencilPivotWindow.ceiling t
  have g:=PortFreshBank.before t u
  have hi:=g₀.file.plan.arena.above
  have low:=PortScanArena.below t u
  have o:=PortScanArena.order t u
  have old:=g₀.flags
  have h (i : Nat) (a : header t≤i) (b : i<g₀.R) :=
    m.keep i (by omega) (by unfold mark;omega) (by unfold bank;omega)
  refine ⟨old.tracked.move ?_ ?_,old.manifest.move ?_,?_⟩
  · intro i hi
    exact h _ (by unfold PortChart.flags;omega) (by unfold PortChart.flags;omega)
  · intro i hi
    exact h _ (by unfold positions queueBase PortChart.flags;omega)
      (by have ee : physical u.n=64*u.n:=rfl; unfold positions queueBase PortChart.flags;omega)
  · intro i hi _
    exact h _ (by omega) (by omega)
  rw [h _ (by omega) (by omega)];exact old.room

def advanced (g : Awake t sc u W₀ x)
    (none : g.X.line.desk.meet=Option.none) (disc : g.X.line.desk.discover=some (i,j))
    (m : Duplex u.n g.R x y)
    (p : Ready t u g.R y g.s g.r g.X.book (result g.X.line g.d i j) g.ds g.num g.past)
    (view : AwakeView (g.X.line.rising i j).desk (result g.X.line g.d i j)
      (g.X.line.rising i j).mark g.ds) : Awake t sc u W₀ y where
  R := g.R
  s := g.s
  r := g.r
  bid := g.bid
  X := g.X.rise i j
  d := result g.X.line g.d i j
  ds := g.ds
  num := g.num
  past := g.past
  ready := ⟨(g.ready.state.rise none disc).1,g.ready.shield.awake g.ready.state.mounted.st disc⟩
  view := view
  file := p
  signed := by
    intro l ml
    have hi : l∈g.X.line.desk.shelf.axes:=ml
    rw [PortDeadlineMerge.key,m.val]
    exact g.signed _ (by rwa [g.view.shelf])
  loc := g.loc.transport (fun i lo _=>by
    have p:=g.file.bank.space.upper
    have q:=g.file.bank.space.nonzero
    unfold PortSeat.table at lo
    exact m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega))
  locked := g.locked.transfer g.stalkSmall
    (fun i lo _=>by
      have p:=g.file.bank.space.upper
      have q:=g.file.bank.space.nonzero
      unfold PortSeat.handle at lo
      exact m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega))
    (fun i lo _=>by
      have p:=g.file.bank.space.upper
      have q:=g.file.bank.space.nonzero
      unfold PortSeat.depot at lo
      exact m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega))
  strips := by
    have h:=g.strips.copy (y:=y) (fun i lo hi=>by
      have p:=g.file.bank.space.nonzero
      unfold PortStrips.base at lo
      unfold PortStrips.output at hi
      exact m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega))
    exact ⟨h.pos,g.view.shelf ▸ h.B,g.view.shelf ▸ h.D,g.view.shelf ▸ h.N,g.view.shelf ▸ h.E,
      h.rows,h.cols⟩
  flags := flags (g₀:=g) m
  old := g.old
  prior := g.prior
  mirror := g.mirror.risen g.ready.state.mounted.st disc

theorem awakeRun (g : Awake t sc u W₀ x)
    (none : g.X.line.desk.meet=Option.none) (disc : g.X.line.desk.discover=some (i,j))
    (wide : 128≤header t) (win : PortClockShift.pair x=(i,j)) :
    ∃y,Runs sc u (cmd t) x y (1334*physical u.n+246) ∧ Duplex u.n g.R x y ∧
      ∃z : Awake t sc u W₀ y,z.X=g.X.rise i j ∧ z.s=g.s ∧ z.R=g.R ∧ z.r=g.r ∧
        z.bid=g.bid ∧ z.d=result g.X.line g.d i j ∧ z.ds=g.ds ∧ z.num=g.num ∧ z.past=g.past := by
  obtain ⟨y,r,m,p,v⟩:=run g.ready.state.mounted.st g.ready.state.prior.main
    g.mirror disc g.view g.file wide g.locked.content win
  exact ⟨y,r,m,advanced g none disc m p v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms flags
#print axioms awakeRun

end PortRouse
