import PortEpochFixed
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two explicit conditional frontiers: target uses the frozen measured
prefix, variant allows a new instrumented prefix but then requires its
measurement too. They differ only in how the first receipt is supplied.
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

theorem precision (wide : 128≤header a.tab) (hk : 0<K) (pass : UniformPrice price C) (hc : threshold a extra≤fuel)
    (site : Census.Together a price reject ret middle gap tail copy pre₀ more no)
    (next : Driver a price reject ret cross middle gap tail fuel deg extra copy pre₀ no) :
    ∃ A : Nat, 0<A ∧
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
        (sc : Scalars P) (u : Input F P), u.Legal →
        FiveMachine.Solved (PortController.program
          (body a price reject ret middle gap tail)) K A sc u := by
  obtain ⟨A,_,bound⟩ := PortWeightedCost.exponent a hk C fuel deg
  refine ⟨2*(A+220),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal
  by_cases easy : u.m%2=1 ∨ u.m=2
  · obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret middle gap tail
    rw [eq]
    exact startSmall a.tab (PortTracked.debit a.tab price) suffix sc K A legal easy
  obtain ⟨i,j,o,w,right,lead,last⟩ :=
    solve wide pass hc site next sc legal (by omega) (by have := legal.1;omega)
  have time := bound u.m u.n u.g i j legal.1 legal.2.1 (by unfold Input.n;omega) lead last
  exact ⟨_,_,FiveMachine.run_iff.mpr ⟨w,Nat.le_refl _⟩,right,
    Nat.le_trans time (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : A≤2*(A+220))) _))⟩




theorem variant (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1)) (reject ret cross : Nat)
    (middle gap tail : Program) (fuel deg extra : Nat) (copy : Bool) (p more : Program)
    (no : Nat), 128≤header a.tab ∧ threshold a extra≤fuel ∧
    Census.Together a program reject ret middle gap tail copy p more no ∧
    Driver a program reject ret cross middle gap tail fuel deg extra copy p no) :
    FiveMachine.Goal := by
  intro k hk
  obtain ⟨a,r,t,e,b,g,l,c,d,X,y,p,w,n,wide,cap,site,q⟩ := impl k hk
  obtain ⟨A,pos,solved⟩ := precision wide hk PriceBank.uniform cap site q
  exact ⟨_,A,pos,fun F P _ _ _ _ _ _ _ _ _ _ sc u legal _ => solved F P sc u legal⟩

theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1)) (reject ret cross : Nat)
    (right gap tail : Program) (fuel deg extra : Nat) (copy : Bool) (p more : Program)
    (no : Nat), 128≤header a.tab ∧ threshold a extra≤fuel ∧
    Census.Together a program reject ret (linked a program cross right) gap tail copy p more no ∧
    Adapter a program reject ret cross right gap tail fuel deg extra copy p no) :
    FiveMachine.Goal := by
  apply variant
  intro k hk
  obtain ⟨a,r,t,e,b,g,l,c,d,X,y,p,w,n,wide,cap,site,q⟩ := impl k hk
  exact ⟨a,r,t,e,linked a program e b,g,l,c,d,X,y,p,w,n,wide,cap,site,q.link wide cap⟩

#print axioms precision
#print axioms variant
#print axioms target
end PortEpoch.Physical.Fixed

