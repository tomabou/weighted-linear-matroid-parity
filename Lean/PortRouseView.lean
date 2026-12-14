import BoardChronicleMirror
import PortOwnerAwake
import BoardChronicleReshape
import PortSwingWords
import PortRoleLone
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

/-- New parent and gate are overwritten unconditionally, so no invariant is
needed on the unit just before it wakes. -/
def result (f : Frontline F P) (b : Desk F P) (i j : Nat) :=
  reshape (f.rising i j).desk (b.wake (f.pool j) i j)

theorem adapt (view : AwakeView f.desk b f.mark labels) (live : j∈f.desk.shelf.axes) :
    AwakeView (f.rising i j).desk (result f b i j) (f.rising i j).mark labels := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,view.active,view.owns,view.together,?_,?_,view.tags,view.anchors⟩
  · intro q m pos
    change (b.s.wake (f.pool j) i j).prev (b.s.g.block q)=(f.desk.s.wake (f.pool j) i j).prev
      (f.desk.s.g.block q)
    have mm : q∈f.desk.shelf.axes:=m
    by_cases e : f.desk.s.g.block q=f.desk.s.g.block j
    · simp only [Book.wake,(view.same mm live).mpr e,e,ite_true]
    have ne : b.s.g.block q≠b.s.g.block j:=fun h=>e ((view.same mm live).mp h)
    simp only [Book.wake,ite_eq_right e,ite_eq_right ne]
    exact view.prev q mm ((Desk.Discovery.off (x:=i) (p:=f.pool j) e).1.symm.trans pos)
  intro q m pos
  change (b.s.wake (f.pool j) i j).gate (b.s.g.block q)=(f.desk.s.wake (f.pool j) i j).gate
    (f.desk.s.g.block q)
  have mm : q∈f.desk.shelf.axes:=m
  by_cases e : f.desk.s.g.block q=f.desk.s.g.block j
  · simp only [Book.wake,(view.same mm live).mpr e,e,ite_true]
  have ne : b.s.g.block q≠b.s.g.block j:=fun h=>e ((view.same mm live).mp h)
  simp only [Book.wake,ite_eq_right e,ite_eq_right ne]
  exact view.gate q mm ((Desk.Discovery.off (x:=i) (p:=f.pool j) e).1.symm.trans pos)

theorem marked (h : Station sc u f w) (p : Library u f w routes storage)
    (q : Mirror f w routes)
    (live : j∈f.desk.shelf.axes) (idle : f.desk.s.g.role j=.idle)
    (key : f.mark (f.desk.s.g.block j)=some d) :
    d∈f.desk.shelf.axes ∧ f.desk.s.g.block d=f.desk.s.g.block j ∧ d=(f.pool j).stem ∧
    ∃ k∈w.cs,d=bud w k ∧ ∀i∈f.desk.shelf.axes,
      f.desk.s.g.block i=f.desk.s.g.block j→i≠d→
      w.sets k i=true ∧ (i∈(f.pool j).ports ↔ i∈routes k) := by
  obtain ⟨_,_,stem⟩:=h.armed.ready.rest _ live idle
  rw [key] at stem
  obtain ⟨mj,blk,bare⟩:=h.escrow.marks _ _ key
  obtain ⟨l,ml,e,area⟩:=h.ports.top _ _ key
  have off:=bare l ml
  have ne:=(h.escrow.own _ ml _ ml).mpr rfl
  have eq:d=w.stalk l:=by unfold Books.stalk;split <;> grind
  have ds : d=(f.pool j).stem:=stem.2
  refine ⟨mj,blk,ds,l,ml,eq,?_⟩
  intro i mi same diff
  have mark:f.mark (f.desk.s.g.block i)=some d:=same ▸ key
  refine ⟨(area _ mi).mpr ⟨same,diff⟩,?_,?_⟩
  · intro on
    exact p.member _ _ (.inr ⟨mi,h.armed.quiet _ live idle _ (.inr on)⟩) mark diff _ ml eq
  intro on
  rcases q i d mi mark diff l ml eq on with can | ⟨_,site⟩
  · obtain ⟨x,sx,pred⟩:=h.armed.ready.live.active _ can
    exact False.elim (h.armed.ready.live.idle _ live idle _ sx (pred.trans same))
  exact (site _ live idle same.symm).resolve_left (fun g=>diff (g.trans ds.symm))

#print axioms adapt
#print axioms marked

end PortRouse
