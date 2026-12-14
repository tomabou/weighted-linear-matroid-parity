import PortEpochMortgage
/-! Current period extends the real book at every in-phase event.
Only a terminal rank drop may rebuild a fresh zero-extended overlay
and admit a second copy ledger. This is not a free same-clock reset. -/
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

set_option maxHeartbeats 720000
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
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

variable {no : Nat}

open PortBufferStart (blank)



structure FasterPolicy (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P)
    (fuel deg extra : Nat) where
  allow : Keep a.tab sc u
  active : Active a.tab sc u
  install : ∀ {x} (c : Archive a.tab sc u x), allow c → Loaded c → 2≤c.deficit →
    ∃ (M : FiveStore.Mat F), ∃ w y j, Account u.n w ∧ Extends (blank (P:=P) M) w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (tab u.n w) (spent u.n (blank (P:=P) M))) (tariff a fuel deg u.n) ∧
      ∃ s : Survey a.tab sc u w y, active s ∧ Installed c s
  react : ∀ {v x} (s : Survey a.tab sc u v x), active s → Pages s → Account u.n v → 2≤s.deficit →
    (∃ w y j, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      size v<size w ∧
      j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) ∧
      ∃ z : Survey a.tab sc u w y, active z ∧ Pages z ∧ z.deficit=s.deficit) ∨
    (∃ (M : FiveStore.Mat F), ∃ w y j, Account u.n w ∧ Extends (blank (P:=P) M) w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (spent u.n w) (spent u.n (blank (P:=P) M))) (tariff a fuel deg u.n) +
        reserve a u.n fuel deg extra ∧
      Swap allow (endPC a price reject ret middle gap) s y)


variable (p : FasterPolicy a price reject ret middle gap tail sc u fuel deg extra)

def FasterPolicy.enlarge (legal : u.Legal) :
    FlexiblePolicy a price reject ret middle gap tail sc u (inflate a fuel) deg extra where
  allow := p.allow
  active := p.active
  install c live data rank := by
    obtain ⟨M,w,y,j,q,e,s,f,h⟩:=p.install c live data rank
    exact ⟨M,w,y,j,q,e,s,Nat.le_trans f (more a fuel deg _ _),h⟩
  react c v₀ pages ok room := by
    have hn:=Nat.lt_of_lt_of_le legal.1 legal.2.1
    rcases p.react c v₀ pages ok room with
      ⟨w,z,j,q,e,s,g,f,h⟩ | ⟨M,w,z,j,q,_,s,f,h⟩
    · exact ⟨w,z,j,q,e,s,.inl ⟨g,Nat.le_trans f (more a fuel deg _ _),h⟩⟩
    have spent₀ := q.spentBound hn
    have payment:=monotone
      (PortPrefix.last (a:=spent u.n (blank (P:=P) M)) spent₀) (tariff a fuel deg u.n)
    have limit:=monotone (PortPrefix.avail (ceiling u.n) (spent u.n (blank (P:=P) M)))
      (tariff a fuel deg u.n)
    have allow:=reserveMore a hn fuel deg extra
    unfold period at allow
    refine ⟨_,z,j,ok,⟨rfl,⟨[],by simp⟩,⟨[],by simp⟩,⟨[],by simp⟩,⟨[],by simp⟩⟩,s,
      .inr ⟨?_,h⟩⟩
    omega

def FasterPolicy.engine (legal : u.Legal) :
    Engine a price reject ret middle gap tail sc u (inflate a fuel) deg extra :=
  (p.enlarge legal).engine legal

#print axioms FasterPolicy.engine
end PortEpoch.Later
