import PortChartRecutSides
import PortChartRecutPrice
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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

open PortRoster (Layout Slot)
open PortChart.Replay (Untouched)
open PortEpoch.Physical.Schur (inspect inspectRun inspectFee target Readback)
open PortChart.Exit.Sweeper (Realized)
open BoardCalendar (Log conduit)
open BoardWalk (Legs)

open PortEpoch.Physical.Schur (left right)
open PortDeadlineMerge (key)

def heat (t:Table) := ((block [.mov 33 35] ;;ₚ Schur.inspect t) ;;ₚ compareSides t) ;;ₚ compareHeights t
def heatFee (t:Table) (n:Nat) := inspectFee t n+200*physical n+240

structure Thermal (x y:Ctrl F P) : Prop where
  keep:∀i,i<7 ∨ i=9 ∨ (24≤i ∧ i≠33 ∧ i≠36) → y.index i=x.index i
  mem:∀i,3≤i→i<x.index 2→y.field i=x.field i
  val:∀i,i<12 ∨ 13<i→y.value i=x.value i
  res:y.result=x.result

theorem Thermal.unchanged (f:Thermal x y) (i:Nat) (high:49≤i) : y.index i=x.index i :=
  f.keep i (by omega)

theorem Thermal.live (f:Thermal x y) (h:Live t u s x) : Live t u s y := by
  let m:RollCode.Tape F:={(tape x) with mem:=y.field}
  have e:StencilShearScalar.Preserve (tape x) m:=⟨fun _ _=>rfl,f.mem⟩
  have hi:=StencilPivotWindow.ceiling t
  have reg:=StencilPivotWindow.bounds h
  change header t+8≤directory t u.n+physical u.n*9 ∧
    directory t u.n+physical u.n*9≤x.index (header t+1) at reg
  refine StencilPivotWindow.keep (e.live h) ?_ (fun _ _=>rfl)
  intro i g
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<directory t u.n+physical u.n*9 ∨ x.index (header t+1)≤i at g
  exact f.keep _ (by omega)

theorem Thermal.layout (f:Thermal x y) (lay:PortRoster.Layout t u x) :
    PortRoster.Layout t u y := by
  have := PortFreshBank.before t u
  exact ⟨(f.unchanged _ (by omega)).trans lay.dim,(f.unchanged _ (by omega)).trans lay.pairs,
    lay.small,by rw [f.unchanged _ (by omega)];exact lay.room⟩

theorem Thermal.encoded (f:Thermal x y) (v:PortRoster.Encoded t u rr x) :
    PortRoster.Encoded t u rr y := by
  have := PortRoster.bounds t u
  exact fun i hi=>(f.unchanged _ (by omega)).trans (v i hi)

theorem checkSides (ps:a.shelf.Sparse)
    (shown:Shows N rr false a.shelf.rows a.shelf.cols)
    (old:Match a s) (lr:r<N) (lp:p<N) (mr:r∈a.shelf.axes) (mp:p∈a.shelf.axes) :
    ((Slot.rows false (rr r)≠Slot.rows false (rr p)) ∧
      eval s (Schur.target rr r p).1 (Schur.target rr r p).2≠0) ↔
      a.shelf.M r p≠0 ∨ a.shelf.M p r≠0 := by
  have rowR:=shown.rows r lr
  have rowP:=shown.rows p lp
  have colR:Slot.rows false (rr r)=false ↔ r∈a.shelf.cols := by
    have a₀:=List.mem_append.mp mr
    constructor
    · exact fun e=>a₀.resolve_left (fun z=>Bool.false_ne_true (e.symm.trans (rowR.mpr z)))
    intro l
    exact Bool.eq_false_iff.mpr (fun z=>Shelf.noCross ps (rowR.mp z) l)
  have colP:Slot.rows false (rr p)=false ↔ p∈a.shelf.cols := by
    have a₀:=List.mem_append.mp mp
    constructor
    · exact fun e=>a₀.resolve_left (fun z=>Bool.false_ne_true (e.symm.trans (rowP.mpr z)))
    intro l
    exact Bool.eq_false_iff.mpr (fun z=>Shelf.noCross ps (rowP.mp z) l)
  constructor
  · rintro ⟨neq,hit⟩
    cases e:Slot.rows false (rr r)
    · have b:Slot.rows false (rr p)=true:=by grind only
      right;rw [old p (rowP.mp b) r (colR.mp e)]
      simpa [Schur.target,Schur.left,Schur.right,e] using hit
    have b:Slot.rows false (rr p)=false:=by grind only
    left;rw [old r (rowR.mp e) p (colP.mp b)]
    simpa [Schur.target,Schur.left,Schur.right,e] using hit
  rintro (hit|hit)
  · obtain ⟨m,n⟩:=ps.2 _ _ hit
    rw [old _ m _ n] at hit
    simp [Schur.target,Schur.left,Schur.right,rowR.mpr m,colP.mpr n,hit]
  obtain ⟨m,n⟩:=ps.2 _ _ hit
  rw [old _ m _ n] at hit
  simp [Schur.target,Schur.left,Schur.right,rowP.mpr m,colR.mpr n,hit]

theorem heatRun (sc:Scalars P) (live:Live t u s x)
    (lay:PortRoster.Layout t u x) (en:PortRoster.Encoded t u rr x)
    (shown:Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (pr:Prices t u x a) (ps:a.shelf.Sparse) (mat:Match a s)
    (mr:r∈a.shelf.axes) (mp:p∈a.shelf.axes) (lr:r<physical u.n) (lp:p<physical u.n)
    (stem:x.index 32=r) (last:x.index 35=p) :
    ∃y,Runs sc u (heat t) x y (heatFee t u.n) ∧ Thermal x y ∧
      (y.index 36≠0 ↔ Log.mustFold a p r=true) := by
  let z:=setI x 33 (x.index 35)
  have mov:Runs sc u (block [.mov 33 35]) x z 1:=straight sc u x _
  have hold:Thermal x z:=⟨fun i h=>set_ne _ _ (by omega),fun _ _ _=>rfl,
    fun _ _=>rfl,rfl⟩
  obtain ⟨u₁,start,w,bit⟩:=inspectRun sc (hold.live live) (hold.layout lay) (hold.encoded en)
    (show z.index 32=r from stem) (show z.index 33=p from last) lr lp
  have g:Thermal x u₁:=⟨fun i h=>(w.keep _ (by omega)).trans (hold.keep i h),
    w.mem,fun _ _=>congrFun w.value _,w.result⟩
  obtain ⟨u₂,sides,h,order⟩:=compareSidesRun sc (g.layout lay) (g.encoded en)
    ((g.keep 32 (by decide)).trans stem) ((g.keep 35 (by decide)).trans last) lr lp
  have g':Thermal x u₂:=⟨fun i z=>(h.same _ (by omega) (by omega)).trans (g.keep i z),
    fun i q e=>(congrFun h.mem _).trans (g.mem i q e),fun _ _=>congrFun (h.val.trans w.value) _,
    h.res.trans w.result⟩
  obtain ⟨y,prices,h',bit₁⟩:=compareHeightsRun sc (g'.layout lay)
    ((g'.keep 32 (by decide)).trans stem) ((g'.keep 35 (by decide)).trans last) lr lp
  refine ⟨y,(((mov.seq start).seq sides).seq prices).mono (by unfold heatFee;omega),
    ⟨fun i z=>(h'.same _ (by omega) (by omega)).trans (g'.keep i z),
      fun i q e=>(congrFun h'.mem _).trans (g'.mem i q e),fun i z=>(h'.val i z).trans (g'.val i z),
      h'.res.trans g'.res⟩,?_⟩
  have vals:u₂.value=x.value:=h.val.trans w.value
  have priceEq:∀i,key u₂ i=key x i:=by intro i;rw [key,key,vals]
  rw [bit₁,order,bit,priceEq,priceEq,pr _ mr,pr _ mp,Log.mustFold,decide_eq_true_eq,
    ←checkSides ps shown mat lr lp mr mp]
  grind only

#print axioms Thermal.unchanged
#print axioms Thermal.live
#print axioms Thermal.layout
#print axioms Thermal.encoded
#print axioms checkSides
#print axioms heatRun
end PortEpoch.Physical.Recut
