import PortChartRecutPrimeRun
import PortChartRecutCover
import PortDoorSprig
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

structure Inputs (t:Table) (u:Input F P) (R:Nat) (f:Frontline F P) (d:Desk F P)
    (ds:Nat→Option Nat) (w:Books P) (c:Cutout) (k:Nat) (x:Ctrl F P) (s:Store F)
    (rr:Roster) (xs:List Nat) (cur:Nat) (V:PortPrefix.Book F P) : Prop where
  base:Base t u R x s rr (k::xs)
  dir:Directory (mark u.n R) (physical u.n) x d.s
  tags:Tagged (mark u.n R) (physical u.n) x ds
  bound:∀i∈f.desk.shelf.axes,i<physical u.n
  small:2*k+1<physical u.n
  colors:Palette f.desk f.mark c x u.n R
  words:Words u.n R x f.desk
  reg:Registry x (physical u.n) R (vault u.n R) cur
  loc:Locator x u.n R
  shown:Shows (physical u.n) rr false f.desk.shelf.rows f.desk.shelf.cols
  fresh:f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1))
  ps:f.desk.shelf.Sparse
  links:f.desk.s.Links f.desk.shelf.M
  stem:∃r,f.desk.s.before c=some r
  gate:f.desk.s.mouth c∈f.desk.shelf.axes
  scope:∀l∈w.cs,∀i,w.sets l i=true→i∈f.desk.shelf.axes
  mirrors:Mirrors t u R x f.desk w
  before:Stamp u f V s (k::xs)
  nd:(k::xs).Nodup
  pol:f.desk.s.Plan c (2*k) (2*k+1)

structure Printed (t:Table) (u:Input F P) (R:Nat) (f:Frontline F P) (d:Desk F P)
    (ds:Nat→Option Nat) (w:Books P) (c:Cutout) (k:Nat) (x y:Ctrl F P) (s s₁ s₂:Store F)
    (rr:Roster) (xs:List Nat) (r q:Nat) (V:PortPrefix.Book F P) : Prop where
  history:∃x₁ x₂, Rated t u R x x₁ ∧ Trail x₁ x₂ u.n R k ∧
    PortGrowth.Archive x₁ x₂ u.n R k d c ∧
    Covered t u R f d ds w c k x₂ y s s₁ s₂ rr xs r q V

def routine (A:Recipe .rect (2*K) (4*K+1)) (hot:Bool) :=
  (prime A.tab hot ;;ₚ PortGrowth.record A.tab) ;;ₚ press A

def routineFee (A:Recipe .rect (2*K) (4*K+1)) (n m r q:Nat) :=
  primeFee n m+(559*physical n+115)+pressFee A n m r q

theorem Rated.reg (p:Rated t u R x y) (ar:Arena t u R x)
    (g:Registry x (physical u.n) R (vault u.n R) cur) :
    Registry y (physical u.n) R (vault u.n R) cur :=
  ⟨(p.high ar _ (by unfold rootCell bank;omega)).trans g.base,
   (p.high ar _ (by unfold rootCell bank;omega)).trans g.endAt⟩

theorem Rated.loc (p:Rated t u R x y) (ar:Arena t u R x)
    (high:R+312*physical u.n≤vault u.n R) (g:Locator x u.n R) :
    Locator y u.n R :=
  g.transport fun _ le _=>p.high ar _ (by unfold bank;unfold table at le;omega)

/-- The same PC executes a paid ordinary join (ix106/107), or a forced hot recut
    after a zero-cap discharge (ix32/35). No nonnegative orientation is assumed. -/
theorem Bundle.routineRun (o:Bundle f.desk d f.mark ds U i j c)
    (A:Recipe .rect (2*K) (4*K+1)) (sc:Scalars P) (hot:Bool)
    (h:Inputs A.tab u R f d ds w c k x s rr xs cur V)
    (wide:128≤header A.tab) (win:(x.index (fromReg hot),x.index (toReg hot))=(i,j)) :
    ∃y s₁ s₂ r q,Runs sc u (routine A hot) x y
      (routineFee A u.n (observed d ds c (physical u.n)).length r q) ∧
      Printed A.tab u R f d ds w c k x y s s₁ s₂ rr xs r q V := by
  have high:=(place R h.small).lower
  obtain ⟨x₁,r₁,q₁,m₁⟩:=o.primeRun sc hot h.base wide win h.dir h.tags h.bound
      h.small h.colors h.words h.reg.base high
  have reg:=q₁.reg h.base.arena h.reg
  have loc:=q₁.loc h.base.arena high h.loc
  obtain ⟨r,st⟩:=h.stem
  obtain ⟨x₂,r₂,m₂,t₂,ar⟩:=o.sprig sc m₁ reg loc wide h.ps h.small h.shown
    h.bound (o.before.trans st) h.fresh
  have lo:=(PortRole.space h.base.arena wide).1
  have root:x₂.index (R+298*physical u.n)=vault u.n R:=
    (t₂.bank h.small _ (by have:=h.small;unfold fixed;omega) (by have:=h.small;omega)).trans reg.base
  have old:Mirrors A.tab u R x₂ f.desk w:=h.mirrors.read (t₂.val.trans q₁.val)
  obtain ⟨y,s₁,s₂,j,q,r₃,b⟩:=o.cover A sc m₂ old h.shown h.ps h.links h.bound
      h.small h.gate h.fresh h.scope wide root h.before h.nd h.pol
  exact ⟨y,s₁,s₂,j,q,(r₁.seq r₂).seq r₃,⟨x₁,x₂,q₁,t₂,ar,b⟩⟩

#print axioms Rated.reg
#print axioms Rated.loc
#print axioms Bundle.routineRun
end PortEpoch.Physical.Recut
