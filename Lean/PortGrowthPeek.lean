import PortSeatContinuity
import PortRoleOffer
import PortChartGaugeJoining
/-! A single route and footprint lookup. The unallocated coordinates use the roster, not default block identifiers. -/
namespace PortGrowth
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
def peek (x : Ctrl F P) (T U i m : Nat) :=
  if i=m then 1 else if x.index (U+i)=0 then 0 else x.index (x.index (slot T i))

structure Beam (x : Ctrl F P) (N T U B D S m i : Nat) : Prop where
  dim : x.index 1=N
  count : x.index 10=i
  zero : x.index 11=0
  roster : x.index 12=U+i
  label : x.index 13=slot T i
  price : x.index 14=B+i
  one : x.index 15=1
  slot : x.index 16=D+i
  mask : x.index 17=S+i
  tip : x.index 22=m

def readOps : List Atom := [.get 19 13, .get 19 19, .get 20 12, .get 21 14]
def chooseBit := equal 10 22 (PortRole.out 1)
    (equal 20 11 (PortRole.out 0) (block [.mov 18 19]))
def readBoth := block readOps ;;ₚ chooseBit

theorem Beam.copy (a : Beam x N T U B D S m i) (f : Untouched x y 18 21) :
    Beam y N T U B D S m i :=
  ⟨(f.same _ (by decide)).trans a.dim,(f.same _ (by decide)).trans a.count,
    (f.same _ (by decide)).trans a.zero,(f.same _ (by decide)).trans a.roster,
    (f.same _ (by decide)).trans a.label,(f.same _ (by decide)).trans a.price,
    (f.same _ (by decide)).trans a.one,(f.same _ (by decide)).trans a.slot,
    (f.same _ (by decide)).trans a.mask,(f.same _ (by decide)).trans a.tip⟩

theorem readBothRun (sc : Scalars P) (u : Input F P)
    (a : Beam x N T U B D S m i) (lo : 49≤U) (low : 49≤B) (addr : 49≤x.index (slot T i)) :
    ∃y,Runs sc u readBoth x y 11 ∧ Untouched x y 18 21 ∧
      y.index 18=peek x T U i m ∧ y.index 21=x.index (B+i) := by
  let v:=after sc x readOps
  have s : Runs sc u (block readOps) x v 4:=straight sc u x _
  have copy : ∀j,j≠19→j≠20→j≠21→v.index j=x.index j:=by
    intro j p q r;simp only [v,readOps,after,act];repeat rw [set_ne _ _ (by omega)]
  have b (k) : Runs sc u (PortRole.out k) v (setI v 18 k) 1:=straight sc u v _
  have w : Runs sc u (block [.mov 18 19]) v (setI v 18 (v.index 19)) 1:=straight sc u v _
  have j:=PortRole.branch18 10 22 (b 1) (PortRole.branch18 20 11 (b 0) w)
  have paint : v.index 19=x.index (x.index (slot T i)):=by
    change (setI x 19 (x.index (x.index 13))).index (x.index (x.index 13))=_
    rw [a.label,set_ne _ _ (by omega)]
  have roster : v.index 20=x.index (U+i):=by
    simp only [v,readOps,after,act,set_eq,set_ne _ _ (show 20≠21 by decide)]
    simp only [set_ne _ _ (show 12≠19 by decide)]
    rw [a.roster]
    repeat rw [set_ne _ _ (by omega)]
  have role : v.index 21=x.index (B+i):=by
    simp only [v,readOps,after,act,set_eq]
    simp only [set_ne _ _ (show 14≠20 by decide),set_ne _ _ (show 14≠19 by decide)]
    rw [a.price]
    repeat rw [set_ne _ _ (by omega)]
  rw [copy 10 (by decide) (by decide) (by decide),a.count,
    copy 22 (by decide) (by decide) (by decide),a.tip,roster,paint,
    copy 11 (by decide) (by decide) (by decide),a.zero] at j
  exact ⟨_,s.seq j,⟨fun i l=>(set_ne _ _ (by omega)).trans (copy _ (by omega) (by omega) (by omega)),
    rfl,rfl,rfl⟩,set_eq _ _ _,(set_ne _ _ (by decide)).trans role⟩
#print axioms Beam.copy
#print axioms readBothRun

end PortGrowth
