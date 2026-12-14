import PortEpochSettled
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Two routes into the same narrow hand-off. Adapter consumes any state
actually reached at the first encounter of the currently checked fixed
prefix and chooses a single matching receipt. Driver also admits a
new, instrumented fixed prefix retaining more cells. In that variant
the measured prefix has to be supplied again. Neither route allows
input-dependent instruction streams or arbitrary ghost alternatives.
-/
namespace PortEpoch.Physical.Fixed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}

def Delivery (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret cross : Nat) (middle gap tail : Program)
    (fuel deg extra : Nat) (copy : Bool) (pre₀ : Program) (no : Nat)
    (D : Job F P) (x : Ctrl F P) (elapsed : Nat) :=
  ∃ (receipt : Receipt a price D cross fuel deg x elapsed) (y : Ctrl F P) (i : Nat),
    PortChart.Exit.Chronicle.carried D.u receipt.cycle.purse ∧
    Segment (step (body a price reject ret middle gap tail) D.sc D.u) x y i ∧
    i+331*mass D.u.n≤extra*mass D.u.n ∧
    Staged a.tab D.u receipt.event receipt.store receipt.base copy
      (Later.transaction a price reject ret middle gap pre₀ no) x y ∧
    PortSeat.Hooks y D.u.n receipt.base receipt.cycle.purse receipt.routes ∧
    PortSeat.Locator y D.u.n receipt.base ∧
    ∃ running : Later.Active a.tab D.sc D.u,
      Later.Local a price reject ret middle gap tail copy pre₀ no fuel deg extra running

def Driver (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret cross : Nat) (middle gap tail : Program)
    (fuel deg extra : Nat) (copy : Bool) (pre₀ : Program) (no : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (x : Ctrl F P), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → PortTracked.Start a.tab price D x →
    Reached (body a price reject ret middle gap tail) D.sc D.u x →
    ∃ y j, Encounter a price D (body a price reject ret middle gap tail)
      cross fuel deg x y j ∧
      Delivery a price reject ret cross middle gap tail fuel deg extra copy pre₀ no D y j

def Adapter (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret cross : Nat) (right gap tail : Program)
    (fuel deg extra : Nat) (copy : Bool) (pre₀ : Program) (no : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (x y : Ctrl F P) (j : Nat),
    D.reserve=RollRoute.reserve a.tab → D.header=header a.tab →
    Encounter a price D (body a price reject ret (linked a price cross right) gap tail)
      cross fuel deg x y j →
    Delivery a price reject ret cross (linked a price cross right) gap tail
      fuel deg extra copy pre₀ no D y j

theorem Adapter.link (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (adapt : Adapter a price reject ret cross right gap tail fuel deg extra copy pre₀ no) :
    Driver a price reject ret cross (linked a price cross right)
      gap tail fuel deg extra copy pre₀ no := by
  intro F P _ _ _ _ _ _ _ _ _ _ D x rs ht st path
  have checks : PortStrips.threshold a≤fuel :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hc)
  obtain ⟨y,j,past⟩ := arrive a reject ret cross right gap tail ht wide checks deg st path
  exact ⟨y,j,past,adapt F P D x y j rs ht past⟩

theorem solve (wide : 128≤header a.tab) (pass : UniformPrice price C) (hc : threshold a extra≤fuel)
    (site : Census.Together a price reject ret middle gap tail copy pre₀ more no)
    (impl : Driver a price reject ret cross middle gap tail fuel deg extra copy pre₀ no)
    (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ i j o, ParitySquare.Walk (step (body a price reject ret middle gap tail)
      sc u) u.start (j+i) o ∧ u.right o ∧
      i ≤ (C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      j ≤ u.m*period a fuel deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret middle gap tail
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := fullTracked a.tab price C suffix sc legal even big pass
  unfold PortTracked.debit at eq
  rw [←eq] at p
  let D := fromResume a.tab h legal even
  have st : PortTracked.Start a.tab price D y := PortTracked.start rfl pc b
  obtain ⟨z,j,past,receipt,q,_,live,path,fee,coded,hooks,loc,running,later⟩ :=
     impl F P D y rfl rfl st ⟨i,p⟩
  obtain ⟨inside,go⟩ := settle wide hc site receipt live path fee coded hooks loc later
  have ok := Account.ofCertified legal.1 legal.2.1 receipt.seen.toNode.valid
  obtain ⟨k,o,w,correct,money⟩ := Engine.finish legal even big hc inside ok past.trace receipt.paid go
  exact ⟨i,k,o,chain p w,correct,lim,money⟩

#print axioms Adapter.link
#print axioms solve
end PortEpoch.Physical.Fixed

