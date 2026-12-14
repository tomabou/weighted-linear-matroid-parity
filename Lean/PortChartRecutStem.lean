import PortChartRecutSpace
import PortChartRecutAlgebra
import PortClipStep
/-! Exact FIFO pop and roster change, including the zero-parent source
case. No fallback to a numerically computed vacant pair. -/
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

open PortChart.Replay (Untouched)
open PortRoster.Stem (encode)
open PortClip (Leg)

def placed (rr:Roster) (a d:Desk F P) (c:Cutout) (k:Nat) :=
  PortRoster.Stem.mark rr a.shelf (d.tag c (2*k) (2*k+1))

theorem Bundle.take (o:Bundle a d ms ds b i j c) (sc:Scalars P)
    (v:Base t u R x s rr (k::xs))
    (all:Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (ps:a.shelf.Sparse) (fit:∀i∈a.shelf.axes,i<physical u.n)
    (fresh:a.shelf.Fresh (a.tag c (2*k) (2*k+1))) (small:2*k+1<physical u.n)
    (arg:x.index 24=encode (d.s.before c)) :
    let f:=a.clip c (2*k) (2*k+1)
    ∃y,Runs sc u (PortClip.leg t) x y (PortRosterFuse.fee (physical u.n)+1) ∧
      Leg t u x y k ∧ Prefix t u x y ∧ Base t u R y s (placed rr a d c k) xs ∧
      Shows (physical u.n) (placed rr a d c k) false f.shelf.rows f.shelf.cols := by
  intro f
  obtain ⟨w,e,g,raw,l,r⟩:=PortFreshBank.popRun sc v.space v.stored
  have vw:=v.popped g raw
  have low:=PortFreshBank.before t u
  have keep:w.index 24=x.index 24:=g.low _ (by decide) (by omega)
  have ptr:w.index 24=encode (d.tag c (2*k) (2*k+1)).stem:=keep.trans arg
  have hi:∀i∈a.shelf.rows,i<64*u.n:=fun _ m=>fit _ (List.mem_append.mpr (.inl m))
  obtain ⟨z,h,p,enc,shows⟩:=PortRoster.Stem.run sc vw.space.toLayout vw.encoded
    all hi ptr l r (Nat.lt_trans (Nat.lt_succ_self _) small) small fresh
  have vz:=vw.roster p.frame enc
  let y:=setI z 11 0
  have mov:Runs sc u (block [.lit 11 0]) z y 1:=straight sc u z _
  have stay:Untouched z y 10 21:=⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have last:=PortRoster.Frame.scratch stay t u
  have L:=PortRoster.bounds t u
  have first:=Guard.fresh g
  have second:=Guard.roster p.frame
  have third:=Guard.roster last
  rw [o.shelf ps] at shows
  refine ⟨y,(e.seq h).seq mov,⟨rfl,
    (stay.same _ (by decide)).trans ((p.frame.arg (by decide) (by decide)).trans l),
    (stay.same _ (by decide)).trans ((p.frame.arg (by decide) (by decide)).trans r),
    (stay.same _ (by decide)).trans ((p.frame.arg (by decide) (by decide)).trans keep),
    (stay.same _ (by decide)).trans ((p.frame.arg (by decide) (by decide)).trans
      (g.low _ (by decide) (by omega))),?_,small,(first.trans second).trans third,
    p.val.trans g.val,p.field.trans g.field,p.res.trans g.res⟩,
    ((Prefix.pop g).trans (Prefix.change p.frame)).trans (Prefix.change last),
    vz.roster last (enc.scratch stay),shows⟩
  intro v hv
  have high:queueBase t u+v<positions t u:=by unfold positions physical at *;omega
  exact (stay.same _ (by omega)).trans ((p.bank _ (by omega) high).trans
    (g.low _ (by omega) (by omega)))

#print axioms Bundle.take
end PortEpoch.Physical.Recut
