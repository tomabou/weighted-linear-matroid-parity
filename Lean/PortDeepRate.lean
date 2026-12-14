import PortShadowTick
import PortChartGaugeClock
import PortChartGaugeFileRegisters
/-! Every axis, even inside a sequence of suppressed descendants, has
one physical height slope, selected only by the maximal marker. -/
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)

def slope (a : Desk F P) (tag : Nat→Option Nat) (i : Nat) : Role :=
  match tag (a.s.g.block i) with
  | none => a.s.g.role i
  | some d => if i=d then a.s.g.role i else reverseRole (a.s.g.role d)

theorem allHeights (net : Network u a tag w) (z : Ports a tag w)
    (axis : i∈a.shelf.axes) (δ : Lex P) :
    H (w.tick a tag δ) i = ParityGuard.move (slope a tag i) (H w i) δ := by
  by_cases hit : ∃k∈w.cs, w.sets k i=true
  · obtain ⟨k,mk,on⟩ := hit
    obtain ⟨d,e⟩ := z.cover k mk
    have h := (congrArg tag (net.atKey mk on).symm).trans e
    have ne : i≠d := fun eq=>Bool.false_ne_true (((net.marks _ _ h).2.2 _ mk).symm.trans (eq ▸ on))
    rw [PortChart.Exit.Reopen.Gauge.Stack.innerHeight z net mk e on δ,slope,h]
    simp only [ite_eq_right ne,PortChart.Exit.Pulse.reverse0]
  have eq : slope a tag i=a.s.g.role i ∧
      velocity a tag δ i=ParityGuard.move (a.s.g.role i) 0 δ := by
    unfold slope velocity
    cases h : tag (a.s.g.block i) with
    | none => exact ⟨rfl,rfl⟩
    | some d =>
      have yes : i=d := by
        apply Classical.byContradiction
        intro no
        obtain ⟨k,mk,_,mask⟩ := z.top _ _ h
        exact hit ⟨k,mk,(mask _ axis).mpr ⟨rfl,no⟩⟩
      subst d
      simp
  let out := w.tick a tag δ
  have flat : ∀r∈w.cs,w.sets r i=true→out.q r=w.q r :=
    fun r m on=>False.elim (hit ⟨r,m,on⟩)
  change w.p i+velocity a tag δ i-ParityShieldPort.depth w.sets out.q w.cs i =
    ParityGuard.move _ (w.p i-ParityShieldPort.depth w.sets w.q w.cs i) δ
  rw [PortChart.Exit.Pulse.amount_depth,PortChart.Exit.Pulse.amount_depth,
    PortChart.Exit.Pulse.amount_eq flat,eq.1,eq.2]
  conv => rhs;rw [PortChart.Exit.Pulse.shift0]
  grind

def base (V N : Nat) := V+8*N
def Accurate (x : Ctrl F P) (D : Nat) (a : Desk F P) (w : Books P) : Prop :=
  ∀i∈a.shelf.axes, key x (ptr D i)=H w i
abbrev Exact (n R : Nat) (x : Ctrl F P) (a : Desk F P) (w : Books P) :=
  Accurate x (base (vault n R) (physical n)) a w

#print axioms allHeights

end PortDeep
