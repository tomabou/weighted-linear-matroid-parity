import PortChartRecutCarved

/-! The three mirrors are written by disjoint literal commands. In particular
the charger does not confuse the signed copy with the queue height. -/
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


structure Mirrors (t:Table) (u:Input F P) (R:Nat) (x:Ctrl F P) (a:Desk F P) (w:Books P) : Prop where
  prices:Prices t u x a
  signed:Signed u.n R x a w
  deep:PortDeep.Exact u.n R x a w

theorem Mirrors.read (m:Mirrors t u R x a w) (h:y.value=x.value) :
    Mirrors t u R y a w := by
  refine ⟨m.prices.read h,?_,?_⟩
  · intro i hi;rw [←m.signed i hi];unfold PortDeadlineMerge.key;rw [h]
  intro i hi;rw [←m.deep i hi];unfold PortDeadlineMerge.key;rw [h]

theorem Mirrors.sprouted (m:Mirrors t u R x a w)
    (step:Sprouted x y e u.n R k)
    (room:extent t u+physical u.n≤R) (high:R+312*physical u.n≤vault u.n R)
    (bound:∀i∈a.shelf.axes,i<physical u.n) :
    Prices t u y a := by
  have :=PortScanArena.order t u
  have eq:positions t u=queueBase t u+2*physical u.n:=rfl
  intro i mi
  have h:=bound _ mi
  rw [←m.prices _ mi]
  unfold PortDeadlineMerge.key
  rw [step.val _ (by unfold ptr PortShadow.base;omega) (by unfold ptr PortDeep.base;omega),
      step.val _ (by unfold ptr PortShadow.base;omega) (by unfold ptr PortDeep.base;omega)]

theorem chromed (s₀:Signed u.n R x (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)))
    (deep:PortDeep.Exact u.n R x (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)))
    (price:Prices t u x a)
    (step:Freshened x y (ptr (queueBase t u) (a.s.mouth c)) (ptr (queueBase t u) (2*k)))
    (room:extent t u+physical u.n≤R) (high:R+312*physical u.n≤vault u.n R)
    (small:2*k+1<physical u.n) (gate:a.s.mouth c∈a.shelf.axes)
    (fresh:a.shelf.Fresh (a.tag c (2*k) (2*k+1))) :
    Mirrors t u R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) := by
  have :=PortScanArena.order t u
  have eq:positions t u=queueBase t u+2*physical u.n:=rfl
  refine ⟨price.clip fresh gate step,?_,?_⟩
  · intro i mi
    rw [←s₀ _ mi]
    unfold PortDeadlineMerge.key
    rw [step.vals _ (by unfold ptr PortShadow.base;omega),step.vals _ (by unfold ptr PortShadow.base;omega)]
  intro i mi
  rw [←deep _ mi]
  unfold PortDeadlineMerge.key
  rw [step.vals _ (by unfold ptr PortDeep.base;omega),step.vals _ (by unfold ptr PortDeep.base;omega)]

def pigment (t:Table) := (PortArm.apply t ;;ₚ sprout t) ;;ₚ installPrices t

def pigmentFee (n:Nat) := PortArm.cost (physical n)+(1034*physical n+239)+(97*physical n+78)

theorem Bundle.chrome (o:Bundle a d ms ds b i j c) (sc:Scalars P)
    (p:Primed t u R x s rr a d ds c k xs) (old:Mirrors t u R x a w)
    (bound:∀i∈a.shelf.axes,i<physical u.n) (small:2*k+1<physical u.n)
    (gate:a.s.mouth c∈a.shelf.axes)
    (fresh:a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (scope:∀l∈w.cs,∀i,w.sets l i=true→i∈a.shelf.axes)
    (wide:128≤header t) (reg:x.index (R+298*physical u.n)=vault u.n R) :
    ∃y,Runs sc u (pigment t) x y (pigmentFee u.n) ∧ Carved t u R x y k ∧
      Fitted t u R y s rr a d ds c k xs ∧
      Mirrors t u R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) := by
  obtain ⟨z,e,h,v⟩:=p.matrixRun sc
  have hold:=old.read h.val
  have loc:=(PortArm.room p.base.arena).2.2.1
  have endQ:positions t u=queueBase t u+2*physical u.n:=rfl
  have lo:=(PortArm.room p.base.arena).2.1
  have high:=PortDeep.over (n:=u.n) (by have:=p.base.space.legal;omega) R
  have room:=(PortRole.space p.base.arena wide).2.1
  have regZ:=(h.keep (R+298*physical u.n) (by omega) (by omega)
    (by unfold PortArm.limit mark;omega)).trans reg
  have f:=v.gate.trans o.mouth
  have smallM:d.s.mouth c<physical u.n:=by rw [o.mouth];exact bound _ gate
  obtain ⟨g,run,step,_⟩:=sproutGiven sc v.base v.gate v.mask v.shipment.dir
    v.shipment.tags v.shipment.cargo smallM small wide regZ
  have vg:=v.low step.keep step.field step.res
  have pay:=hold.sprouted step room high bound
  obtain ⟨sg,dg⟩:=o.postSprout step hold.deep hold.signed scope hold.prices gate fresh bound small room
  have ne:=Shelf.freed fresh gate
  obtain ⟨y,run₂,step₂⟩:=PortRefresh.installRun sc vg.base.space vg.base.stored
    ((step.keep _ (by decide)).trans f) (bound _ gate) small ne.1 ne.2
  have frame:=(Carved.window h p.base.arena small).next step.keep
    (fun i clear=>step.val i clear.2.1 clear.2.2) step.res
  exact ⟨y,(e.seq run).seq run₂,frame.next step₂.keep (fun i clear=>step₂.vals i clear.1) step₂.res,
    vg.low step₂.keep step₂.field step₂.res,chromed sg dg pay step₂ room high small gate fresh⟩

#print axioms Mirrors.read
#print axioms Mirrors.sprouted
#print axioms chromed
#print axioms Bundle.chrome
end PortEpoch.Physical.Recut
