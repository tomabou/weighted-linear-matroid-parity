import PortChartRecutRoutine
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

open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard.Files (rootCell)
open PortSeat (Locator table)
open PortGrowth (Trail fixed place)
variable {cur:Nat}
open PortChart.Exit (Mirror Library)
variable {storage:Nat→Nat→List Nat}
theorem Bundle.inputs (o:Bundle f.desk d f.mark ds U i j c)
    (app:Turnstile sc u f w) (depth:U.depth=f.desk.s.depth)
    (mir:Mirror f w routes) (lib:Library u f w routes storage)
    (h:Plan t u R x rr d) (live:Live t u s x) (stored:Stored t u x (k::xs))
    (tags:Tagged (mark u.n R) (physical u.n) x ds)
    (reg:Registry x (physical u.n) R (vault u.n R) cur)
    (loc:Locator x u.n R) (hooks:Hooks x u.n R w routes)
    (signed:Signed u.n R x f.desk w) (deep:PortDeep.Exact u.n R x f.desk w)
    (before:Stamp u f V s (k::xs)) (small:2*k+1<physical u.n) (nd:(k::xs).Nodup)
    (st:f.desk.s.before c=some r) (fresh:f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1))) :
    Inputs t u R f d ds w c k x s rr xs cur V := by
  have bound:∀i∈f.desk.shelf.axes,i<physical u.n:=by rw [←o.view.shelf];exact h.bound
  have shown:Shows (physical u.n) rr false f.desk.shelf.rows f.desk.shelf.cols:=
    by rw [←o.view.shelf];exact h.sides
  have colors:=palette app o.tree mir lib bound hooks (place R small).lower
  have words:Words u.n R x f.desk:=by
    unfold Words
    rw [←o.view.shelf,←o.view.roles];exact h.words
  have price:Prices t u x f.desk:=by
    unfold Prices
    rw [←o.view.shelf,←o.view.height];exact h.prices
  have gate:=(app.corner.receives o.tree.root.1 (app.corner.oldStem o.prev o.tree st).1).1.1
  have pol:=app.corner.book.plan o.prev depth o.tree (app.corner.free fresh)
  exact ⟨⟨live,h.arena,h.space,h.encoded,stored⟩,h.dir,tags,bound,small,colors,words,reg,loc,shown,
     fresh,app.corner.sparse,app.corner.links,⟨r,st⟩,gate,app.escrow.loc.scope,⟨price,signed,deep⟩,
     before,nd,pol⟩

#print axioms Bundle.inputs
end PortEpoch.Physical.Recut
