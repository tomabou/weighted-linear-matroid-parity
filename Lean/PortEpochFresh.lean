import PortEpochPacked

/-! The compact post-augmentation matrix need not be the pre-compaction
matrix. Permit a different blank invoice, chosen as part of the installed
state. Both invoices genuinely start at zero; every subsequent edit still
extends exactly this one chosen fresh store. -/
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
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

variable {no : Nat}

open PortBufferStart (blank)

structure FlexiblePolicy (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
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
    ∃ w y j, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      ((size v<size w ∧
        j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) ∧
        ∃ z : Survey a.tab sc u w y, active z ∧ Pages z ∧ z.deficit=s.deficit) ∨
       (j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
           reserve a u.n fuel deg extra ∧
        Swap allow (endPC a price reject ret middle gap) s y))

variable (p : FlexiblePolicy a price reject ret middle gap tail sc u fuel deg extra)

/-- A finitely bounded forward slice, including arbitrarily many
releases or re-hits. The exact spend is retained, not just a maximum. -/
theorem FlexiblePolicy.walk (legal : u.Legal) {rank l : Nat} (ok : Account u.n v)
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

noncomputable abbrev FlexiblePolicy.pick {x} (c : Archive a.tab sc u x) (h:p.allow c) (r:Loaded c)
    (k:2≤c.deficit) : FiveStore.Mat F := Classical.choose (p.install c h r k)

def FlexiblePolicy.engine (legal : u.Legal) :
    Engine a price reject ret middle gap tail sc u fuel deg extra where
  boundary := Land p.allow (endPC a price reject ret middle gap)
  inside := fun k v x => ∃ (c : Archive a.tab sc u x) (b : p.allow c) (r : Loaded c) (l : c.deficit=k+2),
    v=blank (P:=P) (p.pick c b r (by omega))
  enter k x reached := by
    obtain ⟨c,m,d,r,_⟩:=reached
    let M := p.pick c m d (by omega)
    have ok : Account u.n (blank (P:=P) M : Book F P) :=
      Account.ofCertified legal.1 legal.2.1 (PortBufferStart.certified _ _ _)
    exact ⟨_,ok,c,m,d,r,rfl⟩
  advance k v x cap h := by
    obtain ⟨c,m,ready,r,rfl⟩ := h
    obtain ⟨w,y,i,b,e,setup,fund,s,q,installed⟩ := Classical.choose_spec (p.install c m ready (by omega))
    change i≤cost (diff (tab u.n w) (spent u.n (blank (P:=P) (p.pick c m ready (by omega)))))
      (tariff a fuel deg u.n) at fund
    have atRank : s.deficit=k+2 := (installed.rank ready).trans r
    obtain ⟨z,t,j,d,f,run,pay,last⟩ := p.walk legal b s q (installed.pages ready) atRank (Nat.lt_succ_self _)
    have bound := initialOnce u.n (Nat.lt_of_lt_of_le legal.1 legal.2.1)
      cap b d e f (tariff a fuel deg u.n)
    exact ⟨z,t,_,d,chronological e f,join setup run,.inr ⟨by omega,last⟩⟩
  stop x stop := by
    obtain ⟨c,_,_,deficit,pc⟩:=stop
    exact c.exit deficit (pc rfl)

#print axioms FlexiblePolicy.engine
end PortEpoch.Later
