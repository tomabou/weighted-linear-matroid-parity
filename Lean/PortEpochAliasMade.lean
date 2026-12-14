import PortEpochAliasAccept
import PortEpochAliasDossier
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Transport through the shadow-cash, cap and support-reading passes. -/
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


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

theorem MadeX.upper (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t) :
    128≤R ∧ control t u.n+17≤PortStrips.base u.n R := by
  have low:=(p.ready.plan.geo wide).2.2.2
  have a:=PortScanArena.order t u
  have b:=p.ready.plan.arena.above
  have c:=p.ready.bank.space.nonzero
  have d : archive t u.n=header t+8+12*physical u.n+2 := rfl
  unfold PortStrips.base
  rw [controlEq]
  omega

theorem MadeX.band (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t)
    (i : Nat) (hi : PortStrips.base u.n R≤i) : y.index i=x.index i := by
  obtain ⟨low,above⟩:=p.upper wide
  have b := p.ready.plan.geo wide
  unfold PortStrips.base at hi above
  exact p.frame.same _ (by omega) (by omega) (by omega) (by omega)

theorem MadeX.board (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t)
    (old : Board t u R h.front.desk x) : Board t u R h.front.desk y :=
  old.copy (fun _ l _=>p.band wide _ l)

theorem MadeX.staged (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t)
    (d : Stage x u.n R (vault u.n R) h.ledger d₀ ds f past) :
    Stage y u.n R (vault u.n R) h.ledger d₀ ds f past := by
  have upper := d.space.upper
  have lo := d.space.nonzero
  have bounded := PortRoster.bounds t u
  have hi : 128≤control t u.n := by rw [controlEq];omega
  have low (i) (l : 83≤i) (e : i≤90) : y.index i=x.index i :=
    p.frame.same _ (by omega) (by omega) (by omega) (by omega)
  have high (i) (l : vault u.n R≤i) : y.index i=x.index i :=
    p.band wide _ (by unfold PortStrips.base;omega)
  refine ⟨p.ready.bank.toHome,d.space,p.ready.plan.words,p.ready.plan.bound,?_,?_⟩
  · have b:=d.control
    exact ⟨(low _ (by decide) (by decide)).trans b.dst,(low _ (by decide) (by decide)).trans b.last,
      (low _ (by decide) (by decide)).trans b.null,(low _ (by decide) (by decide)).trans b.read,
      (low _ (by decide) (by decide)).trans b.write,(low _ (by decide) (by decide)).trans b.stop,
      (low _ (by decide) (by decide)).trans b.rst,(low _ (by decide) (by decide)).trans b.endAt,
      (p.band wide _ (by unfold PortStrips.base zeroCell;omega)).trans b.clear⟩
  constructor
  · intro i e
    rw [high _ (by unfold links;omega)]
    exact d.pointer.low i e
  intro i e
  rw [high (_+1) (by unfold links;omega),high _ (d.pointer.low i e)]
  exact d.pointer.flagged i e


theorem AcceptX.reflect (p : AcceptX t sc u R x h s rr routes f past d₀ ds)
    (e : Only x y (base u.n R) (physical u.n)) :
    AcceptX t sc u R y h s rr routes f past d₀ ds := by
  have top:=p.ready.bank.space.upper
  have lo:=p.ready.bank.space.nonzero
  have bound : ∀k∈h.ledger.cs,bud h.ledger k<physical u.n :=
    fun k m=>p.ready.plan.bound _ (by rw [p.view.shelf]; exact PortGrowth.donor p.contact.phase.base.escrow.layout (i:=k) m)
  refine ⟨p.contact,p.busy,p.archive,p.view,reflectBank e p.ready,?_,?_,?_⟩
  · apply p.hooks.move bound
    · intro i a _;exact e.ix _ (by unfold PortSeat.handle at a;omega)
    intro i a _;exact e.ix _ (by unfold PortSeat.depot at a;omega)
  · exact p.loc.transport (fun i a _=>e.ix _ (by unfold PortSeat.table at a;omega))
  rw [e.ix _ (by decide),e.ix _ (by decide),p.win]

theorem AcceptX.rearm (a : AcceptX t sc u R x h s rr routes f past d₀ ds)
    (q : Preserved x y R (vault u.n R) (physical u.n) h.ledger.cs.length)
    (ready : Valid t u R y s rr h.ledger d₀ ds f past) :
    AcceptX t sc u R y h s rr routes f past d₀ ds := by
  have sp := a.ready.bank.space
  have bound : ∀k∈h.ledger.cs,bud h.ledger k<physical u.n :=
    fun k m=>a.ready.plan.bound _ (by rw [a.view.shelf]; exact PortGrowth.donor a.contact.phase.base.escrow.layout (i:=k) m)
  have keep:=q.before sp.upper sp.nonzero
  refine ⟨a.contact,a.busy,a.archive,a.view,ready,q.hooks sp a.hooks bound,q.locator sp a.loc,?_⟩
  have := sp.nonzero
  rw [keep 106 (by decide) (by omega),keep 107 (by decide) (by omega),a.win]



#print axioms MadeX.staged
#print axioms AcceptX.reflect
#print axioms AcceptX.rearm
end PortEpoch.Physical.Reader
