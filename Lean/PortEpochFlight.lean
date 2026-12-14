import PortEpochPublish

/-!
Concrete first hand-off: relate the actual states before publication,
before the installed rank check and after it. No continuation is
required for an arbitrary isolated Dual or for a rank-four input.
-/
namespace PortEpoch.Physical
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

variable {r₀ : Receipt a price D cross fuel deg x elapsed}

structure Flight (r₀ : Receipt a price D cross fuel deg x elapsed)
    (code pre₀ : Program) (no : Nat) (start z : Ctrl F P) : Prop where
  large : 4<D.u.m
  initial : Reached code D.sc D.u start
  path : ∃ w y i j, Account D.u.n w ∧ Extends r₀.cycle.ledger w ∧
    size r₀.cycle.ledger<size w ∧
    Segment (step code D.sc D.u) start y i ∧
    i≤PortGauge.Trim.Yard.Ink.supplement a D.u.n fuel deg +
      cost (diff (spent D.u.n w) (spent D.u.n r₀.cycle.ledger)) (tariff a fuel deg D.u.n) ∧
    Returned a.tab D.sc D.u r₀.event D.d r₀.routes r₀.base (addr pre₀) y ∧
    Segment (step code D.sc D.u) y z j ∧ j≤testFee D.u.n
  current : Returned a.tab D.sc D.u r₀.event D.d r₀.routes r₀.base no z

theorem Flight.reached (h : Flight r₀ full pre₀ no y z) :
    Reached full D.sc D.u z := by
  obtain ⟨_,_,_,_,_,_,_,m,_,_,n,_⟩:=h.path
  exact h.initial.move (join m n)

/-- Facts about inherited cells must be *proved* for the actual
measured exchange, not presumed by knowing the PC. The implementation
chooses one valid physical re-entry invariant on the marked tape. -/
structure Bind (r₀ : Receipt a price D cross fuel deg x elapsed) (reject ret : Nat)
    (middle gap tail : Program) (extra : Nat) (pre₀ : Program) (no : Nat)
    (y : Ctrl F P) : Prop where
  keep : ∀ z, Flight r₀ (body a price reject ret middle gap tail) pre₀ no y z →
      Retained a.tab D.u r₀.base y z
  rebind : ∀ z, Flight r₀ (body a price reject ret middle gap tail) pre₀ no y z →
      Retained a.tab D.u r₀.base y z →
      ∃ (s : Store F) (dual : PortShadow.Dual a.tab D.u D.d r₀.event
          (allocate a.tab D.u r₀.base r₀.event.board) r₀.routes z s)
        (p : Policy a price reject ret middle gap tail D.sc D.u fuel deg extra),
        p.allow (x:=z) ⟨r₀.event,D.d,r₀.routes,r₀.base,s,r₀.reload.restart,dual⟩

theorem Bind.boundary (h : Bind r₀ reject ret middle gap tail extra pre₀ no y)
    (run : Flight r₀ (body a price reject ret middle gap tail) pre₀ no y z) :
    ∃ e : Engine a price reject ret middle gap tail D.sc D.u fuel deg extra,
      e.boundary (D.u.m-4) z := by
  obtain ⟨s,g,p,good⟩ := h.rebind z run (h.keep z run)
  have eq : left r₀.event D.u r₀.routes+4=D.u.m := r₀.history.remainder r₀.seen
  have big := run.large
  refine ⟨p.engine D.legal,
    ⟨r₀.event,D.d,r₀.routes,r₀.base,s,r₀.reload.restart,g⟩,good,
    ⟨r₀.storage,r₀.reload⟩,?_,fun k=>by omega⟩
  change left r₀.event D.u r₀.routes=D.u.m-4
  omega

theorem settle (hc : threshold a extra≤fuel)
    (site : Site2 a price reject ret middle gap tail copy pre₀ more no)
    (r₀ : Receipt a price D cross fuel deg x elapsed)
    (reach : Reached (body a price reject ret middle gap tail) D.sc D.u x)
    (sel : Segment (step (body a price reject ret middle gap tail) D.sc D.u) x y i)
    (paid : i+1+testFee D.u.n≤extra*mass D.u.n)
    (input : Marked a.tab D.u r₀.event r₀.store r₀.base copy
      (branch a.tab pre₀ (endPC a price reject ret middle gap) no) x y)
    (moreWork : Bind r₀ reject ret middle gap tail extra pre₀ no y) :
    ∃ e : Engine a price reject ret middle gap tail D.sc D.u fuel deg extra,
      e.inside (D.u.m-4) r₀.cycle.ledger x := by
  have age : left r₀.event D.u r₀.routes+4=D.u.m := r₀.history.remainder r₀.seen
  have seen := r₀.history.unused r₀.seen
  obtain ⟨after,z,j,actual,ext,strict,last,pay,real⟩ :=
    execute D.legal hc deg site r₀.reload.restart (input.staged.ready seen)
  obtain ⟨z₀,l,go,b,edge⟩ := transfer D.legal site real age
  have lead := clipped D.u.n fuel deg extra r₀.cycle.ledger after paid b pay
  have run := join (join sel last) go
  rcases edge with ⟨small,finish⟩ | ⟨big,returned⟩
  · let exit₀ := done a price reject ret middle gap tail D.sc D.u fuel deg extra
    have stop : exit₀.boundary (D.u.m-4) z₀ := ⟨by omega,finish⟩
    exact ⟨exit₀.extend actual ext run lead stop,.inr ⟨rfl,rfl,rfl⟩⟩
  have h : Flight r₀ (body a price reject ret middle gap tail) pre₀ no y z₀ :=
    ⟨big,reach.move sel,⟨after,z,j,l,actual,ext,strict,last,pay,real,go,b⟩,returned⟩
  obtain ⟨e,restart⟩ := moreWork.boundary h
  exact ⟨e.extend actual ext run lead restart,.inr ⟨rfl,rfl,rfl⟩⟩

#print axioms Flight.reached
#print axioms Bind.boundary
#print axioms settle
end PortEpoch.Physical
