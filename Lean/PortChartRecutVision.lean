import PortChartRecutRows
import PortChartRecutPalette
import PortChartRecutAlgebra
import PortRoleDecode

/-! A donor stripe is read once per consumed marked unit. Its signed port row
replaces the role word only until the ordinary recode pass. The loop never
reads a previous pointer at an idle block for the certification. -/
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}



open PortRole (visible changed computed recode zeroPointer entered)
open PortArm (pointer)
variable (o:Bundle a d ms ds b i j c)
include o

theorem Bundle.colored (v:Palette a ms c x n R) (bd:∀i∈a.shelf.axes,i<physical n)
    (l:Nat) : dyes a (observed d ds c (physical n)) l ↔
      a.s.activeKey c (a.s.g.block l) ∧ ms (a.s.g.block l)≠none := by
  constructor
  · intro h
    obtain ⟨p,m,eq⟩:=List.mem_map.mp h
    obtain ⟨D,active,tag⟩:=List.mem_filterMap.mp ((o.donorsEq bd p).mp m)
    have ep:=(v.rows _ active _ tag).2.1
    rw [←eq,ep,tag]
    exact ⟨active,by simp⟩
  rintro ⟨act,tag⟩
  cases e:ms (a.s.g.block l) with
  | none=>exact (tag e).elim
  | some p=>exact List.mem_map.mpr ⟨p,(o.donorsEq bd p).mpr
      (List.mem_filterMap.mpr ⟨_,act,e⟩),(v.rows _ act _ e).2.1⟩

theorem Bundle.signals (v:Palette a ms c x n R) (bd:∀i∈a.shelf.axes,i<physical n)
    (l:Nat) (m:l∈observed d ds c (physical n)) : l∈a.shelf.axes ∧ Signal a x n R l := by
  obtain ⟨D,active,tag⟩:=List.mem_filterMap.mp ((o.donorsEq bd l).mp m)
  have r:=v.rows _ active _ tag
  exact ⟨r.1,r.2.2⟩

theorem Bundle.visible (v:Palette a ms c x n R) (bd:∀i∈a.shelf.axes,i<physical n)
    (old:Words n R x a) (write:Painted a n R x y (observed d ds c (physical n)))
    (here:l∈a.shelf.axes) (active:a.s.activeKey c (a.s.g.block l)) (lo:0<T) :
    PortRole.visible (y.index (bank n R+l)) (pointer T (d.s.prev (d.s.g.block l)))
      (d.s.gate (d.s.g.block l)) l = if a.s.candidate l then 1 else 0 := by
  obtain ⟨m,plus,eq⟩:=o.tree.points active
  obtain ⟨prev,gate⟩:=o.view.awakeAt here (o.live plus) plus eq.symm
  have one:code (a.s.g.role l)=1 ↔ a.s.g.role l=.plus:=by
    cases a.s.g.role l <;> decide
  have yes:lifted a l=1 ↔ a.s.candidate l=true:=by
    unfold lifted;cases a.s.candidate l <;> decide
  have rel:=v.ports l here active
  have col:=o.colored v bd l
  simp only [PortRole.visible,write l here,old l here,prev,gate,zeroPointer lo]
  grind

theorem Bundle.changed (v:Palette a ms c x n R) (bd:∀i∈a.shelf.axes,i<physical n)
    (old:Words n R x a) (write:Painted a n R x y (observed d ds c (physical n)))
    (here:l∈a.shelf.axes) (lo:0<T) :
    PortRole.changed (y.index (bank n R+l))
      (decide (d.s.activeKey c (d.s.g.block l))).toNat
      (pointer T (d.s.prev (d.s.g.block l))) (d.s.gate (d.s.g.block l))
      (pointer T (d.s.before c)) (d.s.mouth c) l =
      if a.s.activeKey c (a.s.g.block l) then
        if a.s.keep c l then 1 else 0
      else code (a.s.g.role l) := by
  have ch:=o.chord here
  unfold Recut.chord at ch
  simp only [ch,o.before,o.mouth]
  by_cases ac:a.s.activeKey c (a.s.g.block l)
  · simp only [PortRole.changed,decide_eq_true ac,Bool.toNat_true,Nat.one_ne_zero,ite_false,
      zeroPointer lo,o.visible v bd old write here ac lo,ite_eq_left ac,Book.keep]
    grind
  have miss:¬dyes a (observed d ds c (physical n)) l:=fun h=>ac ((o.colored v bd l).mp h).1
  simp [PortRole.changed,ac,write l here,miss,old l here]

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Bundle.computed (v:Palette a ms c x n R) (bd:∀i∈a.shelf.axes,i<physical n)
    (old:Words n R x a) (write:Painted a n R x y (observed d ds c (physical n)))
    (arm:Marked T (physical n) y d.s c) (lo:0<T) (mouth:y.index 25=d.s.mouth c)
    (tip:y.index 22=t₀) (bud:y.index 23=b₀)
    (hi:l∈(a.clip c t₀ b₀).shelf.axes) (small:l<physical n) :
    PortRole.computed y T (bank n R) l=code ((a.clip c t₀ b₀).s.g.role l) := by
  have low:=arm.directory.slots.bounded l small
  simp only [PortRole.computed,recode,tip,bud,Desk.clip,Book.fold]
  by_cases eq:l=t₀ ∨ l=b₀
  · rcases eq with e|e <;> simp [e,PortClockShift.code]
  obtain ⟨tm,bm⟩:=not_or.mp eq
  have here:=(entered hi).resolve_left tm |>.resolve_left bm
  rw [ite_eq_right tm,ite_eq_right bm,ite_eq_right eq,arm.directory.slots.addr l small,
    arm.painted _ low,arm.directory.links.prev _ low,arm.directory.links.gate _ low,
    arm.previous,mouth]
  refine (o.changed v bd old write here lo).trans ?_
  split <;> first | rfl | split <;> rfl

#print axioms Bundle.colored
#print axioms Bundle.signals
#print axioms Bundle.visible
#print axioms Bundle.changed
#print axioms Bundle.computed
end PortEpoch.Physical.Recut
