import PortEpochPages

/-!
Later local obligations. The allowance for setting up the new table
is collected at **installation**, not again at close. Every renewal
and all retirement/rehit transactions share the same chronological
book; a transaction may bundle microsteps up to the next invoice.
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

abbrev Keep (t : Table) (sc : Scalars P) (u : Input F P) :=
  ∀ {x : Ctrl F P}, Archive t sc u x → Prop
abbrev Active (t : Table) (sc : Scalars P) (u : Input F P) :=
  ∀ {v : Book F P} {x : Ctrl F P}, Survey t sc u v x → Prop

/-- The post-exchange chart is tied to the actual selected contact.
It is not an arbitrary chart with a smaller counter. -/
def Swap (allow : Keep t sc u) (finish : Nat) (c : Survey t sc u v x)
    (y : Ctrl F P) : Prop :=
  ∃ (i j R : Nat) (s : Store F)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (dual : PortShadow.Dual t u c.bid (c.tag i j)
      (allocate t u R (c.tag i j).board) c.routes y s),
    allow (c.finish hit different dual) ∧ (c.deficit=2 → y.pc=finish)

def Land (allow : Keep t sc u) (finish r : Nat) (y : Ctrl F P) : Prop :=
  ∃ c : Archive t sc u y, allow c ∧ Loaded c ∧ c.deficit=r ∧ (r=0 → y.pc=finish)

theorem Swap.lower {allow : Keep t sc u} {exit₀ rank : Nat}
    {c : Survey t sc u v x} (h : Swap allow exit₀ c y) (pages : Pages c) (old : c.deficit=rank+2) :
    Land allow exit₀ rank y := by
  obtain ⟨i,j,R,s,hit,different,dual,ok,pc⟩:=h
  have eq := c.drop hit different dual
  exact ⟨c.finish hit different dual,ok,pages.swap hit different dual,by omega,fun z=>pc (by omega)⟩

/-- A future physical implementation must supply exactly these two
local transitions. Release within an epoch is in react, not install. -/
structure Policy (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P)
    (fuel deg extra : Nat) where
  allow : Keep a.tab sc u
  active : Active a.tab sc u
  install : ∀ {x} (c : Archive a.tab sc u x), allow c → Loaded c → 2≤c.deficit →
    ∃ w y j, Account u.n w ∧ Extends c.zero w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (tab u.n w) (spent u.n c.zero)) (tariff a fuel deg u.n) ∧
      ∃ s : Survey a.tab sc u w y, active s ∧ Installed c s
  react : ∀ {v x} (s : Survey a.tab sc u v x), active s → Pages s → Account u.n v → 2≤s.deficit →
    ∃ w y j, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      ((size v<size w ∧
        j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) ∧
        ∃ z : Survey a.tab sc u w y, active z ∧ Pages z ∧ z.deficit=s.deficit) ∨
       (j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
           reserve a u.n fuel deg extra ∧
        Swap allow (endPC a price reject ret middle gap) s y))

theorem chronological {v w z : Book F P} (e : Extends v w) (f : Extends w z) : Extends v z :=
  ⟨e.same.trans f.same,e.edits.trans f.edits,e.reads.trans f.reads,
    e.outer.trans f.outer,e.inner.trans f.inner⟩

variable (p : Policy a price reject ret middle gap tail sc u fuel deg extra)

/-- A finitely bounded forward slice, including arbitrarily many
releases or re-hits. The exact spend is retained, not just a maximum. -/
theorem Policy.walk (legal : u.Legal) {rank l : Nat} (ok : Account u.n v)
    (s : Survey a.tab sc u v x) (live : p.active s) (pages : Pages s)
    (atRank : s.deficit=rank+2) (room : (diff (ceiling u.n) (spent u.n v)).scan<l) :
    ∃ w y j, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
        reserve a u.n fuel deg extra ∧ Land p.allow (endPC a price reject ret middle gap) rank y := by
  have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
  induction l generalizing v x with
  | zero => omega
  | succ l ih =>
    obtain ⟨w,z,j,b,ext,lead,action⟩ := p.react s live pages ok (by omega)
    rcases action with ⟨strict,price₀,q,valid,tiles,same⟩ | ⟨pay,last⟩
    · have grow := Account.progress hn ok b ext
      have more : (diff (ceiling u.n) (spent u.n w)).scan<l := by
        have bound := (b.spentBound hn).1
        have up := grow.2 strict
        simp only [diff] at room ⊢
        omega
      obtain ⟨v',y,k,c,d,rest,lim,final⟩ := ih b q valid tiles (same.trans atRank) more
      have paid := monotone (PortPrefix.carry grow.1 (Account.progress hn b c d).1)
        (tariff a fuel deg u.n)
      rw [PortMicro.additive] at paid
      exact ⟨v',y,_,c,chronological ext d,join lead rest,by omega,final⟩
    exact ⟨w,z,j,b,ext,lead,pay,last.lower pages atRank⟩

#print axioms Swap.lower
#print axioms Policy.walk
end PortEpoch.Later
