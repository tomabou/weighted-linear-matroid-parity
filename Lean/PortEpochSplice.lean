import PortEpochGauge

/-! Attach the actual final segment, rather than requiring the residual
loop to simulate an exchange it cannot observe. Only the compiler-fixed
constant E is allocated to selection/reindexing in the lead-in. -/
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


theorem layout (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap start : Program) (copy : Bool) (resume : Nat) (more : Program) :
    ∃ tail, Layout a price reject ret middle gap tail copy resume
      (PortPeelSite.pre a ret (front a price reject middle) gap start) more := by
  obtain ⟨tail,link⟩ := PortGauge.Trim.Yard.Ink.site a copy ret
    (front a price reject middle) gap start reject resume more
  exact ⟨tail,⟨link⟩⟩

theorem spliceCost {d e : Nat} (n fuel deg extra : Nat) (v w : Book F P)
    (selector : d+1≤extra*mass n)
    (endCost : e ≤ PortGauge.Trim.Yard.Ink.supplement a n fuel deg +
      cost (diff (spent n w) (spent n v)) (tariff a fuel deg n)) :
    e+d ≤ cost (diff (tab n w) (spent n v)) (tariff a fuel deg n) +
      reserve a n fuel deg extra := by
  have bound := monotone (PortPrefix.last (a:=spent n v) (PortPrefix.below n w)) (tariff a fuel deg n)
  change e ≤ preFee n+1+dualSupplement a n fuel deg+
    cost (diff (spent n w) (spent n v)) (tariff a fuel deg n) at endCost
  unfold reserve
  omega

def Engine.extend (e : Engine a price reject ret middle gap tail sc u fuel deg extra)
    {k : Nat} (last : Account u.n w) (grow : Extends v w)
    (run : Segment (step (body a price reject ret middle gap tail) sc u) x z j)
    (pay : j≤cost (diff (tab u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
      reserve a u.n fuel deg extra)
    (ok : e.boundary k z) : Engine a price reject ret middle gap tail sc u fuel deg extra where
  boundary := e.boundary
  inside := fun t b y => e.inside t b y ∨ (t=k ∧ b=v ∧ y=x)
  enter r a b := by
    obtain ⟨v,p,q⟩ := e.enter r a b
    exact ⟨v,p,.inl q⟩
  stop := e.stop
  advance t b y paid active := by
    rcases active with inside | ⟨rfl,rfl,rfl⟩
    · obtain ⟨out,q₀,m,c,l,walk,n⟩ := e.advance t b y paid inside
      refine ⟨out,q₀,m,c,l,walk,?_⟩
      rcases n with ⟨rank,charge,next⟩ | next
      · exact .inl ⟨rank,charge,.inl next⟩
      exact .inr next
    exact ⟨w,z,j,last,grow,run,.inr ⟨pay,ok⟩⟩

/-- All actual gate copying, support peeling, pivoting, gauge and
dual publication are inside the new local simulation. Only the
selector at the front and the re-entry state are variable. -/
theorem assemble {k : Nat} (legal : u.Legal) (hc : threshold a extra≤fuel)
    (plan : Layout a price reject ret middle gap tail copy resume onset more)
    (pr : h.Restart sc u routes)
    (sel : Segment (step (body a price reject ret middle gap tail) sc u) x y i)
    (costSel : i+1≤extra*mass u.n)
    (tags : Ready a.tab u h d v s r q pool R copy onset y)
    (again : ∀ z, Returned a.tab sc u h d routes R resume z →
      ∃ e : Engine a price reject ret middle gap tail sc u fuel deg extra, e.boundary k z) :
    ∃ e : Engine a price reject ret middle gap tail sc u fuel deg extra, e.inside k v x := by
  obtain ⟨after,z,j,actual,ext,_,last,pay,real⟩ := execute legal hc deg plan pr tags
  obtain ⟨e,active⟩ := again z real
  have lead := spliceCost u.n fuel deg extra v after costSel pay
  exact ⟨e.extend actual ext (join sel last) lead active,.inr ⟨rfl,rfl,rfl⟩⟩

#print axioms layout
#print axioms spliceCost
#print axioms Engine.extend
#print axioms assemble
end PortEpoch
