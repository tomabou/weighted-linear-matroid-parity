import PortEpochSwitch

/-! The first exchange after startup is special: actual defect after it
is m−4. This test is not used at later contacts. There the general
Returned.ready applies with their own current zero-defect proof. -/
namespace PortEpoch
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

variable {p : Program} {no : Nat}

/-- Physical rank route. An equality m=4 follows, not just m≤4. -/
theorem transfer (legal : u.Legal)
    (site : Site2 a price reject ret middle gap tail copy p more no)
    (m : Returned a.tab sc u h d routes R (addr p) x)
    (age : left h u routes+4=u.m) :
    ∃ z j, Segment (step (body a price reject ret middle gap tail) sc u) x z j ∧
      j≤testFee u.n ∧
      ((u.m=4 ∧ PortTrueExit.Ready a ret (front a price reject middle) gap sc u z) ∨
       (4<u.m ∧ Returned a.tab sc u h d routes R no z)) := by
  obtain ⟨s,g⟩ := m.physical
  obtain ⟨y,r,k,e⟩ := inspect x sc u g.closed.scene.live.live.dim g.closed.banks.manifest.rank
  have link := switchPlaced site
  by_cases zero : u.m≤4
  · let dest := endPC a price reject ret middle gap
    obtain ⟨j,walk,c⟩ := link.run r m.pc dest (fun _=>rfl) (fun q=>False.elim (q (e.mpr zero)))
    have out := m.after legal k.low k.field k.val k.res dest
    refine ⟨_,j,walk,?_,.inl ⟨by omega, out.ready (by omega) rfl⟩⟩
    unfold testFee;omega
  obtain ⟨j,walk,c⟩ := link.run r m.pc no (fun q=>False.elim (zero (e.mp q))) (fun _=>rfl)
  exact ⟨_,j,walk,by unfold testFee; omega,.inr ⟨by omega,m.after legal k.low k.field k.val k.res no⟩⟩

theorem clipped (n fuel deg extra : Nat) (v w : Book F P)
    {k₀ l₀ i₀ : Nat} (place : i₀+1+testFee n≤extra*mass n)
    (check : l₀≤testFee n)
    (body : k₀≤PortGauge.Trim.Yard.Ink.supplement a n fuel deg +
      cost (diff (spent n w) (spent n v)) (tariff a fuel deg n)) :
    l₀+(k₀+i₀) ≤ cost (diff (tab n w) (spent n v)) (tariff a fuel deg n) +
      reserve a n fuel deg extra := by
  have f := spliceCost n fuel deg extra v w (d:=i₀+l₀) (by omega) body
  omega

def Carry (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P)
    (fuel deg extra : Nat) (h : Harvest F P) (d : Bid) (routes : Nat→List Nat)
    (R no : Nat) :=
  ∀ z, 4<u.m → Returned a.tab sc u h d routes R no z →
    ∃ e : Engine a price reject ret middle gap tail sc u fuel deg extra,
      e.boundary (left h u routes) z

theorem close (legal : u.Legal) (hc : threshold a extra≤fuel)
    (site : Site2 a price reject ret middle gap tail copy p more no)
    (pr : h.Restart sc u routes)
    (age : left h u routes+4=u.m)
    (sel : Segment (step (body a price reject ret middle gap tail) sc u) x y i)
    (paid : i+1+testFee u.n≤extra*mass u.n)
    (tags : Ready a.tab u h d v s r q pool R copy
      (branch a.tab p (endPC a price reject ret middle gap) no) y)
    (again : Carry a price reject ret middle gap tail sc u fuel deg extra h d routes R no) :
    ∃ e : Engine a price reject ret middle gap tail sc u fuel deg extra,
      e.inside (u.m-4) v x := by
  obtain ⟨after,z,j,actual,ext,_,last,pay,real⟩ := execute legal hc deg site pr tags
  obtain ⟨z₀,l,go,b,edge⟩ := transfer legal site real age
  have lead := clipped u.n fuel deg extra v after paid b pay
  have run := join (join sel last) go
  rcases edge with ⟨small,finish⟩ | ⟨big,returned⟩
  · let exit₀ := done a price reject ret middle gap tail sc u fuel deg extra
    have stop : exit₀.boundary (u.m-4) z₀ := ⟨by omega,finish⟩
    exact ⟨exit₀.extend actual ext run lead stop,.inr ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨e,restart⟩ := again z₀ big returned
  rw [show left h u routes=u.m-4 by omega] at restart
  exact ⟨e.extend actual ext run lead restart,.inr ⟨rfl,rfl,rfl⟩⟩

#print axioms transfer
#print axioms clipped
#print axioms close
end PortEpoch
