import PortGrowthSpace
/-! Complete birth command on the already-painted fork. Input roles are those
of the computed clip; all resident operands and old axes are still available. -/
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
open PortChart.Exit.Reopen.Gauge.Stack (birth extend retained)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortFreshBank (Stored)
open PortGauge.Trim.Yard.Files (rootCell)
open PortScanArena (limit Protected)
open PortGauge.Trim.Yard (roof gap fence endBox)

theorem Pushed.source (p : Pushed x y n R k) (pair : 2*k+1<physical n)
    (j) (l : 49≤j) (h : j<vault n R) : y.index j=x.index j := by
  have t:=(place R pair).table
  have b:=(place R pair).below
  exact p.same _ (by unfold fixed;omega) (by omega)

theorem Pushed.operands (h : Pushed x y u.n R k) (pair : 2*k+1<physical u.n)
    (ar : Arena t u R x) (wide : 128≤header t)
    (e : Encoded t u rr x) (m : Marked (mark u.n R) (physical u.n) x a.s c)
    (roles : Words u.n R x (a.clip c (2*k) (2*k+1)))
    (bound : ∀i∈a.shelf.axes,i<physical u.n) :
    Encoded t u rr y ∧ Marked (mark u.n R) (physical u.n) y a.s c ∧
    Words u.n R y (a.clip c (2*k) (2*k+1)) := by
  obtain ⟨lo,hi,high⟩:=PortRole.space ar wide
  have q:=(place R pair).lower
  have same (i) (l : 49≤i) (u' : i<R+312*physical u.n) := h.source pair i l (by omega)
  have hand (i) (l : 24≤i) (p : i≤29) : y.index i=x.index i:=
    h.same _ (by unfold fixed;omega) (by unfold handle;omega)
  refine ⟨?_,⟨m.directory.copy ?_,?_,m.root,(hand _ (by decide) (by decide)).trans m.leader,
      (hand _ (by decide) (by decide)).trans m.previous⟩,?_⟩
  · intro i l
    change i<physical u.n at l
    exact (same _ (by omega) (by omega)).trans (e _ l)
  · intro i l r
    exact same _ (by unfold mark at l;omega) (by unfold PortArm.limit mark at r;omega)
  · intro i l
    exact (same _ (by unfold owner mark;omega) (by unfold owner mark;omega)).trans (m.painted i l)
  intro i l
  have ran : i<physical u.n:=by
    rcases PortRole.entered l with e|e|o
    · omega
    · omega
    exact bound _ o
  exact (same _ (by unfold bank;omega) (by unfold bank;omega)).trans (roles i l)

theorem room (a : Arena t u R x) (wide : 128≤header t)
    (m : Marked (mark u.n R) (physical u.n) y f.desk.s c)
    (p : 2*k+1<physical u.n) :
    Room y (physical u.n) (mark u.n R) (extent t u) (bank u.n R) (freshStripe u.n R k)
      (freshMask u.n R k) := by
  obtain ⟨lo,hi,high⟩:=PortRole.space a wide
  obtain ⟨_,_,lower,_,_,_,left,right,middle,start,_⟩:=place R p
  have low : R+312*physical u.n≤freshMask u.n R k:=by unfold headMasks at left;omega
  refine ⟨by unfold mark;omega,by omega,by unfold bank;omega,by unfold mark;omega,by omega,
    by unfold bank;omega,by omega,?_⟩
  intro i l
  rw [m.directory.slots.addr _ l]
  have b:=m.directory.slots.bounded _ l
  unfold owner;omega

def record (t : Table) := prepare t ;;ₚ stripes
theorem recordRun (sc : Scalars P) (sp : Space t u x) (raw : Stored t u x (k::xs))
    (ar : Arena t u R x) (dim : x.index 1=physical u.n)
    (rg : Registry x (physical u.n) R (vault u.n R) d)
    (p : 2*k+1<physical u.n) (h : Locator x u.n R) (wide : 128≤header t)
    (e : Encoded t u rr x) (s : Shows (physical u.n) rr false f.desk.shelf.rows f.desk.shelf.cols)
    (m : Marked (mark u.n R) (physical u.n) x f.desk.s c)
    (roles : Words u.n R x (f.desk.clip c (2*k) (2*k+1)))
    (bound : ∀i∈f.desk.shelf.axes,i<physical u.n)
    (st : f.desk.s.before c=some r) (fresh : f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1))) :
    ∃y,Runs sc u (record t) x y (559*physical u.n+115) ∧ Trail x y u.n R k ∧
      Archive x y u.n R k f.desk c := by
  obtain ⟨v,f₁,g,b⟩:=prepareRun sc sp raw ar dim rg p h
  obtain ⟨a,j,l⟩:=g.operands p ar wide e m roles bound
  obtain ⟨y,f₂,z⟩:=stripesRun sc u b (room (f:=f) ar wide j p)
  obtain ⟨t',put⟩:=Trail.kept p g z
  obtain ⟨masks,data⟩:=labels z a s j l st fresh
  refine ⟨_,(f₁.seq f₂).mono (by omega),t',put,?_,?_,masks,data⟩
  · intro i hi ne
    obtain ⟨lo,_,_,_,_,endH,left,right,middle,start,_⟩:=place R p
    exact t'.same _ (by unfold fixed handle;omega) (by omega) (by omega) (by omega)
  intro i lo _ q
  obtain ⟨pos,_,_,_,_,endH,_,right,middle,_⟩:=place R p
  exact t'.same _ (by unfold fixed;omega) (by omega) (by omega) q
#print axioms Pushed.source
#print axioms Pushed.operands
#print axioms room
#print axioms recordRun

end PortGrowth
