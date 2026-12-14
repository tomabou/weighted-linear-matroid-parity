import PortChartRecutRated
import PortChartRecutRecolor
import PortChartRecutIssued

/-! Split at the archive hook: owner bits remain painted on the old
addresses, roles already show the resulting logical candidates. -/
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



variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRole (CutSafe recut locateBothRun SetUp sweepRun clippedBound)
open PortArm (address addressRun room)

structure Primed (t:Table) (u:Input F P) (R:Nat) (x:Ctrl F P) (s:Store F)
    (rr:Roster) (a d:Desk F P) (ds:Nat→Option Nat) (c:Cutout) (k:Nat) (xs:List Nat) : Prop where
  base:Base t u R x s rr (k::xs)
  arm:Marked (mark u.n R) (physical u.n) x d.s c
  parent:x.index 24=PortRoster.Stem.encode (d.s.before c)
  gate:x.index 25=d.s.mouth c
  tags:Tagged (mark u.n R) (physical u.n) x (Response.fuse.next d c (2*k+1) ds)
  cargo:Parcel (mark u.n R) (physical u.n) (observed d ds c (physical u.n)) x
  words:Words u.n R x (a.clip c (2*k) (2*k+1))

variable (o:Bundle a d ms ds b i j c)
include o

theorem Bundle.dFresh (fr:a.shelf.Fresh (a.tag c t₀ b₀)) :
    d.shelf.Fresh (d.tag c t₀ b₀) := by
  rw [o.view.shelf]
  exact fr

theorem Bundle.postShelf (ps:a.shelf.Sparse) :
    (d.clip c t₀ b₀).shelf=(a.clip c t₀ b₀).shelf := by
  change d.shelf.applyClip _=_
  rw [o.view.shelf]
  exact o.shelf ps

theorem Bundle.dWords (ps:a.shelf.Sparse) (roles:Words n R x (a.clip c t₀ b₀)) :
    Words n R x (d.clip c t₀ b₀) := by
  intro l ml
  rw [o.postShelf ps] at ml
  rw [roles _ ml]
  by_cases eq:l=t₀ ∨ l=b₀
  · simp only [Desk.clip,Book.fold,ite_eq_left eq]
  have here:=(PortRole.entered ml).resolve_left (not_or.mp eq).1 |>.resolve_left (not_or.mp eq).2
  have same:=o.chord here
  unfold Recut.chord at same
  simp only [Desk.clip,Book.fold,ite_eq_right eq,Book.keep,o.before,o.mouth,
    o.view.candidate,o.view.roles,same]

theorem Bundle.dMask (bd:∀i∈a.shelf.axes,i<physical n)
    (kh:t₀<physical n) (kb:b₀<physical n)
    (l:Nat) (ml:l∈(a.clip c t₀ b₀).shelf.axes) :
    (d.tag c t₀ b₀).inside l=(a.tag c t₀ b₀).inside l ∧ l<physical n := by
  rcases PortRole.entered ml with e|e|old
  · subst l;exact ⟨by simp [Desk.tag,Cutout.clip],kh⟩
  · subst l;exact ⟨by simp [Desk.tag,Cutout.clip],kb⟩
  exact ⟨o.shadow old,bd _ old⟩

#print axioms Bundle.dFresh
#print axioms Bundle.postShelf
#print axioms Bundle.dWords
#print axioms Bundle.dMask
end PortEpoch.Physical.Recut
