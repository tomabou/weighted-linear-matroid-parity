import PortChartRecutSupply
import PortDeepBirth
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

open PortDeep (Sprouted sprout sproutRun)
open PortShadow (Signed)
open PortRefresh (Prices)
open PortLaunch.Records (ptr)
open PortGauge.Trim.Yard (vault)
variable {w : PortChart.Exit.Books P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem sproutGiven (sc:Scalars P) (v:Base t u R x s rr (k::xs))
    (gate:x.index 25=d.s.mouth c)
    (mask:PortClip.mask t u (d.tag c (2*k) (2*k+1)).inside x)
    (dir:Directory (mark u.n R) (physical u.n) x (d.s.fold c (2*k) (2*k+1)))
    (tags:Tagged (mark u.n R) (physical u.n) x (Response.fuse.next d c (2*k+1) ds))
    (parcel:Parcel (mark u.n R) (physical u.n) (observed d ds c (physical u.n)) x)
    (small:d.s.mouth c<physical u.n) (fresh:2*k+1<physical u.n) (wide:128≤header t)
    (reg:x.index (R+298*physical u.n)=vault u.n R) :
    ∃y,Runs sc u (sprout t) x y (1034*physical u.n+239) ∧
    Sprouted x y (ptr (queueBase t u) (d.s.mouth c)) u.n R k ∧
    Base t u R y s rr (k::xs) ∧ y.index 24=x.index 24 ∧ y.index 25=d.s.mouth c ∧
    PortClip.mask t u (d.tag c (2*k) (2*k+1)).inside y ∧
    Directory (mark u.n R) (physical u.n) y (d.s.fold c (2*k) (2*k+1)) ∧
    Tagged (mark u.n R) (physical u.n) y (Response.fuse.next d c (2*k+1) ds) ∧
    Parcel (mark u.n R) (physical u.n) (observed d ds c (physical u.n)) y := by
  obtain ⟨y,f,h⟩:=sproutRun sc v.space v.arena v.stored v.buffer.live.factors.dim
    gate small fresh wide reg
  have low:=(PortRole.space v.arena wide).2.2
  have order:=PortScanArena.order t u
  have qbase:=PortFreshBank.before t u
  have high:=PortDeep.over (n:=u.n) (by have:=v.space.legal;omega) R
  have p : Protected t u R x y :=
    ⟨fun _ e _ _=>h.keep _ (by omega),fun i _=>congrFun h.field _,
      fun i _ bd=>h.val _ (by unfold ptr PortShadow.base;omega)
        (by unfold ptr PortDeep.base;omega),h.res⟩
  refine ⟨y,f,h,v.move p,h.keep 24 (by decide),(h.keep 25 (by decide)).trans gate,
    fun i m=>(h.keep _ (by omega)).trans (mask i m),
    dir.copy (fun _ bd _=>h.keep _ (by unfold mark at bd;omega)),
    fun j m=>(h.keep _ (by unfold PortArm.Donor.bank mark;omega)).trans (tags j m),
    parcel.copy (fun _ bd _=>h.keep _ (by unfold PortArm.Donor.head mark at bd;omega))⟩

theorem Bundle.postSprout (o:Bundle a d ms ds b i j c)
    (h : Sprouted x y (ptr (queueBase t u) (d.s.mouth c)) u.n R k)
    (old : PortDeep.Exact u.n R x a w) (sign : Signed u.n R x a w)
    (scope : ∀l∈w.cs,∀i,w.sets l i=true→i∈a.shelf.axes)
    (price : Prices t u x a) (gate : a.s.mouth c∈a.shelf.axes)
    (fresh : a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (bound : ∀i∈a.shelf.axes,i<physical u.n) (small : 2*k+1<physical u.n)
    (room : extent t u+physical u.n≤R) :
    Signed u.n R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) ∧
    PortDeep.Exact u.n R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) := by
  rw [o.mouth] at h
  exact h.post old sign scope price gate fresh bound small room

#print axioms sproutGiven
#print axioms Bundle.postSprout
end PortEpoch.Physical.Recut
