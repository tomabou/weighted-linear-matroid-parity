import PortChartRecutChrome
import BoardChronicleRecutStamp

/-! The shared ordinary/hot commit. The old logical desk can be unsealed;
neither the root detector nor the cashier may rerun during this primitive.
Its input is the chosen fork and actual prepainted archive state. -/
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

open PortDeep (Sprouted sprout)
open PortShadow (Signed)
open PortRefresh (Prices Freshened installPrices Plan)
open PortLaunch.Records (ptr)
open PortOwnerView (reshape)
open PortScanArena (location)

open PortChart.Exit.Sweeper (Match)
open PortChart.Exit.Sweeper.Evict (Stable Trace paired)
open PortClipVacant (Zero)
open PortOwnership (Owned)
open PortEpoch.Physical.Door (Stamp)
open PortChart.Exit (latch Turnstile)
variable {f:Frontline F P} {U:Units f.desk.s.g Nat} {V:PortPrefix.Book F P}


abbrev aliasAfter (a d:Desk F P) (c:Cutout) (k:Nat) :=
  reshape (a.clip c (2*k) (2*k+1)) (d.clip c (2*k) (2*k+1))

structure Covered (t:Table) (u:Input F P) (R:Nat) (f:Frontline F P) (d:Desk F P)
    (ds:Nat→Option Nat) (w:Books P) (c:Cutout) (k:Nat) (x y:Ctrl F P) (s s₁ s₂:Store F)
    (rr:Roster) (xs:List Nat) (r q:Nat) (V:PortPrefix.Book F P) : Prop where
  frame:Carved t u R x y k
  issued:∃z,Issued t u R f.desk d f.mark ds c k z y s s₁ s₂ rr xs r q
  mask:PortClip.mask t u (d.tag c (2*k) (2*k+1)).inside y
  plan:Plan t u R y (placed rr f.desk d c k) (aliasAfter f.desk d c k)
  mirrors:Mirrors t u R y (f.desk.clip c (2*k) (2*k+1)) (w.folder f.desk c (2*k) (2*k+1))
  stamp:Stamp u (latch f c (2*k) (2*k+1)) (note V u.n s f.desk d ds c k r q) s₂ xs

def press (A:Recipe .rect (2*K) (4*K+1)) := pigment A.tab ;;ₚ install A
def pressFee (A:Recipe .rect (2*K) (4*K+1)) (n m r q:Nat) := pigmentFee n+budget A n m r q

theorem Issued.plan (iss:Issued t u R a d ms ds c k x y s s₁ s₂ rr xs r q)
    (ps:a.shelf.Sparse) (fresh:a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (bd:∀i∈a.shelf.axes,i<physical u.n) (small:2*k+1<physical u.n)
    (colors:Words u.n R x (a.clip c (2*k) (2*k+1)))
    (price:Prices t u x (a.clip c (2*k) (2*k+1))) (ar:Arena t u R x) :
    Plan t u R y (placed rr a d c k) (aliasAfter a d c k) := by
  have post:=(Shelf.sparse ps fresh).1
  have bounds:=clippedBound (c:=c) bd small
  have fix:=iss.guard.stays ar
  have keep:Same u.n R x y:=by
    intro i l h
    have := location u.n R
    unfold bank at l h
    exact fix _ (by unfold mark;omega) (by unfold mark at *;omega)
  exact ⟨iss.base.arena,iss.base.space,iss.base.buffer.live.factors.dim,
    reshape.directory (d:=d.clip c (2*k) (2*k+1)) iss.shipment.dir _,
    iss.base.encoded,iss.shows,post,bounds,colors.copy keep bounds,price.read iss.pre.val⟩

theorem Bundle.cover (o:Bundle f.desk d f.mark ds U i j c)
    (A:Recipe .rect (2*K) (4*K+1)) (sc:Scalars P)
    (p:Primed A.tab u R x s rr f.desk d ds c k xs)
    (old:Mirrors A.tab u R x f.desk w)
    (shown:Shows (physical u.n) rr false f.desk.shelf.rows f.desk.shelf.cols)
    (ps:f.desk.shelf.Sparse) (links:f.desk.s.Links f.desk.shelf.M)
    (bound:∀i∈f.desk.shelf.axes,i<physical u.n) (small:2*k+1<physical u.n)
    (gate:f.desk.s.mouth c∈f.desk.shelf.axes)
    (fresh:f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1)))
    (scope:∀l∈w.cs,∀i,w.sets l i=true→i∈f.desk.shelf.axes)
    (wide:128≤header A.tab) (reg:x.index (R+298*physical u.n)=vault u.n R)
    (before:Stamp u f V s (k::xs)) (nd:(k::xs).Nodup) (pol:f.desk.s.Plan c (2*k) (2*k+1)) :
    ∃y s₁ s₂ r q,Runs sc u (press A) x y
      (pressFee A u.n (observed d ds c (physical u.n)).length r q) ∧
      Covered A.tab u R f d ds w c k x y s s₁ s₂ rr xs r q V := by
  obtain ⟨z,e,frame,h,m⟩:=o.chrome sc p old bound small gate fresh scope wide reg
  obtain ⟨y,s₁,s₂,r,q,step,iss⟩:=o.installRun A sc h.base shown ps links bound fresh small
    h.parent h.gate h.mask before.real.1 before.zero nd pol (paired before.present before.real.2) h.shipment
  exact ⟨y,s₁,s₂,r,q,e.seq step,frame.close iss.guard iss.pre.val iss.pre.res,⟨z,iss⟩,
    fun i b=>(iss.bits i b).trans (h.mask i b),
    iss.plan ps fresh bound small h.words m.prices h.base.arena,m.read iss.pre.val,
    iss.stamp o bound fresh pol before⟩

#print axioms Issued.plan
#print axioms Bundle.cover
end PortEpoch.Physical.Recut
