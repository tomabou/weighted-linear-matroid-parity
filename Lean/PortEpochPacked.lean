import PortEpochCycles

/-! Exact telescoping of all calendar-loop costs including installation.
The only branch using the new policy is a genuinely positive remaining
defect. No assumption about arbitrary probes after the terminal case.
-/
namespace PortEpoch.Later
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

variable {no : Nat}

theorem initialOnce (n : Nat) (hn : 0<n) {v w z : Book F P}
    (a₀ : Account n v) (a₁ : Account n w) (a₂ : Account n z)
    (e : Extends v w) (f : Extends w z) (p : Bill) :
    cost (diff (tab n w) (spent n v)) p + cost (diff (spent n z) (spent n w)) p
      ≤ cost (diff (tab n z) (spent n v)) p := by
  have g := chronological e f
  rw [PortBufferStart.balance n e p,PortBufferStart.balance n g p]
  have h := monotone (PortPrefix.carry (Account.progress hn a₀ a₁ e).1
    (Account.progress hn a₁ a₂ f).1) p
  rw [PortMicro.additive] at h
  omega

variable (p : Policy a price reject ret middle gap tail sc u fuel deg extra)

def Policy.engine (legal : u.Legal) :
    Engine a price reject ret middle gap tail sc u fuel deg extra where
  boundary := Land p.allow (endPC a price reject ret middle gap)
  inside := fun k v x => ∃ c : Archive a.tab sc u x, p.allow c ∧ Loaded c ∧
    c.deficit=k+2 ∧ v=c.zero
  enter k x reached := by
    obtain ⟨c,m,d,r,_⟩:=reached
    exact ⟨c.zero,c.account legal,c,m,d,r,rfl⟩
  advance k v x cap h := by
    obtain ⟨c,m,ready,r,rfl⟩ := h
    obtain ⟨w,y,i,b,e,setup,fund,s,q,installed⟩ := p.install c m ready (by omega)
    have atRank : s.deficit=k+2 := (installed.rank ready).trans r
    obtain ⟨z,t,j,d,f,run,pay,last⟩ := p.walk legal b s q (installed.pages ready) atRank (Nat.lt_succ_self _)
    have bound := initialOnce u.n (Nat.lt_of_lt_of_le legal.1 legal.2.1)
      cap b d e f (tariff a fuel deg u.n)
    exact ⟨z,t,_,d,chronological e f,join setup run,.inr ⟨by omega,last⟩⟩
  stop x stop := by
    obtain ⟨c,_,_,deficit,pc⟩:=stop
    exact c.exit deficit (pc rfl)

/-- The first hand-off still needs long-lived memory and signed
invariants (e.g. an archived page family), not a claim of future
optimality or time. The policy itself is input-uniform as code:
all segments are over exactly the same body. -/
def Again (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P)
    (fuel deg extra : Nat) (h : Harvest F P) (d : Bid) (routes : Nat→List Nat)
    (R no : Nat) :=
  ∀ (x : Ctrl F P) (s : Store F) (restart : h.Restart sc u routes)
    (dual : PortShadow.Dual a.tab u d h (allocate a.tab u R h.board) routes x s),
    4<u.m → x.pc=no → Loaded (x:=x) (u:=u) (t:=a.tab) (sc:=sc) ⟨h,d,routes,R,s,restart,dual⟩ →
    ∃ p : Policy a price reject ret middle gap tail sc u fuel deg extra,
      p.allow (x:=x) ⟨h,d,routes,R,s,restart,dual⟩

theorem Again.carry (legal : u.Legal) (age : left h u routes+4=u.m)
    (pages : ∃ storage, h.Renewal sc u routes storage)
    (again : Again a price reject ret middle gap tail sc u fuel deg extra h d routes R no) :
    Carry a price reject ret middle gap tail sc u fuel deg extra h d routes R no := by
  intro x large h₀
  obtain ⟨s,g⟩ := h₀.physical
  obtain ⟨p,open₀⟩ := again x s h₀.restart g large h₀.pc pages
  exact ⟨p.engine legal,⟨h,d,routes,R,s,h₀.restart,g⟩,open₀,pages,rfl,fun z=>by omega⟩

#print axioms initialOnce
#print axioms Policy.engine
#print axioms Again.carry
end PortEpoch.Later
