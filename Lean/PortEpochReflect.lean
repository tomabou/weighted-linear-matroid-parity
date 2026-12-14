import PortEpochRearm
import PortEpochMaterial
import PortShadowCash
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The signed price bank must be reflected before ambient insertion.
It is disjoint from both the explicit scan prices and all saved dual
prices of live cuts. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (mirror)
variable {ms : Nat→Option Nat}

open PortShadow (Only base)
open PortChart.Exit.Reopen (bud)
open PortGauge.Trim.Yard.Files.Repair (Ready)

theorem reflectBank (e : Only x y (base u.n R) (physical u.n))
    (v : Valid t u R x s rr w a ms f past) : Valid t u R y s rr w a ms f past := by
  have d:=zone v.plan
  have p:=d.floor
  have l:=d.large
  have h:=d.roster
  have gap:=d.pool
  have lead:=d.start
  have hi:=d.root
  have b:=v.bank
  have top:=b.space.upper
  have read (j : Nat) (low : vault u.n R≤j) : y.index j=x.index j := e.ix _ (by omega)
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_⟩
  · apply v.plan.relocated
    · intro i ok;exact e.ix _ (by omega)
    intro i m
    have small:=v.plan.bound i m
    have price:=v.plan.prices i m
    unfold PortDeadlineMerge.key PortLaunch.Records.ptr at price ⊢
    rw [e.val _ (by unfold base;omega),e.val _ (by unfold base;omega),price]
  · apply StencilPivotWindow.keep v.live
    · intro i q
      change i<7 ∨ i=9 ∨ (header t≤i ∧
        i<StencilPivotCursor.key (StencilStartup.directory t u.n) (64*u.n)) ∨
        x.index (header t+1)≤i at q
      exact e.ix _ (by omega)
    intro i _;exact congrFun e.field i
  · intro i m
    exact (e.ix _ (by unfold PortArm.Donor.bank mark;omega)).trans (v.tags _ m)
  · exact (e.ix _ (by unfold rootCell;omega)).trans v.reg.base
  · exact (e.ix _ (by unfold rootCell;omega)).trans v.reg.endAt
  refine ⟨⟨b.distinct,b.short,b.inside,b.unique,?_,?_⟩,b.space,b.dir.copy ?_,b.link,b.keys.move ?_⟩
  · intro k m
    obtain ⟨lo,_,g,_⟩:=b.interval m
    refine (b.data k m).move (fun i h _=>read i (by omega)) (fun i h _=>read i (by omega)) ?_
    unfold PortGauge.Deck.value
    rw [e.val _ (by unfold base;omega),e.val _ (by unfold base;omega)]
  · intro k m
    have q:=b.address k m
    exact ⟨(read _ (by unfold links;omega)).trans q.price,(read _ (by unfold links;omega)).trans q.left,
      (read _ (by unfold links;omega)).trans q.right⟩
  · intro i q _
    exact e.ix _ (by unfold mark at q;omega)
  · intro i q _
    exact read _ (by unfold mirror at q;omega)

theorem Accept.reflect (p : Accept t sc u R x h s rr routes f past)
    (e : Only x y (base u.n R) (physical u.n)) :
    Accept t sc u R y h s rr routes f past := by
  have top:=p.ready.bank.space.upper
  have lo:=p.ready.bank.space.nonzero
  have bound : ∀k∈h.ledger.cs,bud h.ledger k<physical u.n :=
    fun k m=>p.ready.plan.bound _ (PortGrowth.donor p.contact.phase.base.escrow.layout (i:=k) m)
  refine ⟨p.contact,p.busy,p.archive,reflectBank e p.ready,?_,?_,?_⟩
  · apply p.hooks.move bound
    · intro i a _;exact e.ix _ (by unfold PortSeat.handle at a;omega)
    intro i a _;exact e.ix _ (by unfold PortSeat.depot at a;omega)
  · exact p.loc.transport (fun i a _=>e.ix _ (by unfold PortSeat.table at a;omega))
  rw [e.ix _ (by decide),e.ix _ (by decide),p.win]

#print axioms Accept.reflect
end PortEpoch.Physical.Reader

