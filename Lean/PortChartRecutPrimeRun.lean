import PortChartRecutPrimed

/-! The four low argument words and donor addresses are consumed before
opening slots are reassigned. No station assumptions remain here. -/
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


def prime (t:Table) (hot:Bool) :=
  (opening t hot ;;ₚ PortArm.Donor.stage t) ;;ₚ recolor t
def primeFee (n m:Nat) := PortClip.openFee n+PortArm.Donor.allowance (physical n)+recolorFee n m

theorem Bundle.primeRun (o:Bundle a d ms ds b i j c) (sc:Scalars P)
    (hot:Bool) (v:Base t u R x s rr (k::xs)) (wide:128≤header t)
    (win:(x.index (fromReg hot),x.index (toReg hot))=(i,j))
    (dir:Directory (mark u.n R) (physical u.n) x d.s)
    (tags:Tagged (mark u.n R) (physical u.n) x ds)
    (bd:∀i∈a.shelf.axes,i<physical u.n) (kh:2*k+1<physical u.n)
    (colors:Palette a ms c x u.n R) (old:Words u.n R x a)
    (reg:x.index (R+298*physical u.n)=vault u.n R)
    (high:R+312*physical u.n≤vault u.n R) :
    ∃z,Runs sc u (prime t hot) x z (primeFee u.n (observed d ds c (physical u.n)).length) ∧
      Rated t u R x z ∧ Primed t u R z s rr a d ds c k xs := by
  obtain ⟨x₀,start,p,arms,v₀⟩:=o.openRun sc hot v dir bd win
  have hn:=Nat.lt_of_lt_of_le v.buffer.live.positive v.buffer.live.narrow
  obtain ⟨y,e,m,tag,bundle⟩:=PortArm.Donor.stageRun sc v₀.space v₀.stored v₀.arena
    v₀.buffer.live.factors.dim arms.arms (preserveTags p v.arena tags) arms.parent
  have first:=(Rated.opened t p).trans (Rated.stage m hn)
  have vy:=v.move first.protected₀
  have lo:=(PortArm.room v.arena).2.1
  have base:=v.arena.above
  have colorsY:=first.colors v.arena high colors
  have wordsY:Words u.n R y a:=by
    intro l ml
    have ge:mark u.n R+12*physical u.n≤bank u.n R+l:=by unfold mark bank;omega
    have q0:=p.same (bank u.n R+l) (by unfold bank;omega) (by omega)
    have q1:=m.keep (bank u.n R+l) (by unfold bank;omega) (by unfold PortArm.Donor.last;omega)
    exact q1.trans (q0.trans (old _ ml))
  have regY:=(first.high v.arena (R+298*physical u.n) (by unfold bank;omega)).trans reg
  have arm:=m.marked v₀.arena arms.arms
  have mouth:=(m.arg v₀.arena (i:=25) (by decide) (by decide) (by decide)).trans arms.gate
  obtain ⟨z,applyC,r,roles⟩:=o.recolorRun sc vy wide arm mouth bd kh colorsY wordsY regY high bundle
  have clean:=(first.trans (Rated.roles r wide))
  refine ⟨z,(start.seq e).seq applyC,clean, v.move clean.protected₀,r.marked (by omega) arm,
    (r.arg _ (by decide) (by decide) (by decide)).trans
      ((m.arg v₀.arena (by decide) (by decide) (by decide)).trans arms.parent),
    (r.arg _ (by decide) (by decide) (by decide)).trans mouth,?_,bundle.copy ?_,roles⟩
  · intro l lm
    exact (r.keep _ (by unfold PortArm.Donor.bank mark;omega)
      (by unfold PortArm.Donor.bank mark bank;omega)).trans (tag l lm)
  intro l le lt
  unfold PortArm.Donor.head mark at le
  unfold PortArm.Donor.last mark at lt
  exact r.keep _ (by omega) (by unfold bank;omega)

#print axioms Bundle.primeRun
end PortEpoch.Physical.Recut
