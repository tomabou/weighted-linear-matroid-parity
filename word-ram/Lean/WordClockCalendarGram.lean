import WordClockTransientCommit
import WordAuditCampus
import WordFieldCapGenerate
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.FieldCPU WordRAM.Ordinary
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open Repair.Reseat (notClock)
open WordAudit.Foreign.Weave (Surface)
open Low32 Low32.Salary.Roster.Journal.Meter
open Ingest (dir)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6200
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {u:Input F P} {sc:Scalars P} {N b:Nat} {S Z:Mem b}
  {name A D₀:Nat→Nat}

theorem stableSlots (sq:Small b 66) (sm:Small b N)
    (fixed:∀p i j,Small b p→Small b i→Small b j→notClock p i j→
      get Z .gram p i j=get S .gram p i j)
    (a:Ready sc u x) (w:Surface S N x name) (s:Supply S N x A D₀):
    Surface Z N x name ∧ Supply Z N x A D₀:=by
  have many (p i j:Nat) (hi:p≤66) (off:p≠8 ∧ p≠13 ∧ p≠5):
      get Z .gram p i j=get S .gram p i j:=by
    have f:idx b (idx b i).val=idx b i:=Fin.ext (idx_eq (idx b i).isLt)
    have g:idx b (idx b j).val=idx b j:=Fin.ext (idx_eq (idx b j).isLt)
    have got:=fixed p _ _ (sq.down hi) (idx b i).isLt (idx b j).isLt (by unfold notClock;omega)
    unfold WordRAM.get at got ⊢
    rwa [f,g] at got
  have row (i j:Nat) (hi:i≤66) (off:i≠18):
      get Z .gram 8 i j=get S .gram 8 i j:=by
    have g:idx b (idx b j).val=idx b j:=Fin.ext (idx_eq (idx b j).isLt)
    have got:=fixed 8 i _ (sq.down (by decide)) (sq.down hi) (idx b j).isLt
      (by unfold notClock;omega)
    unfold WordRAM.get at got ⊢
    rwa [g] at got
  have key:Chrono.Index Z N x.book:=by
    exact ⟨fun k h=>(many 2 _ _ (by decide) (by decide)).trans (w.ledger.index.first k h),
      fun k h=>(many 2 _ _ (by decide) (by decide)).trans (w.ledger.index.last k h),
      fun k h i l=>(many 7 _ _ (by decide) (by decide)).trans (w.ledger.index.bits k h i l)⟩
  have count:=fixed 5 0 9 (sq.down (by decide)) small_zero (sq.down (by decide)) (by unfold notClock;decide)
  have rebuilt:Surface Z N x name:=by
    refine ⟨⟨key,?_,?_,?_⟩,⟨count.trans w.keys.1,?_⟩,?_,?_⟩
    · intro i mi;exact (row 3 _ (by decide) (by decide)).trans (w.ledger.active i mi)
    · intro i mi
      have d:=w.ledger.view i mi
      exact ⟨(row 12 _ (by decide) (by decide)).trans d.inv,(row 13 _ (by decide) (by decide)).trans d.fwd,
        (row 14 _ (by decide) (by decide)).trans d.row⟩
    · intro k mk i mi;exact (many 15 _ _ (by decide) (by decide)).trans (w.ledger.route k mk i mi)
    · intro i mi;exact (many 14 _ _ (by decide) (by decide)).trans (w.keys.2 i mi)
    · intro i mi;exact (row 0 _ (by decide) (by decide)).trans (w.blocks i mi)
    intro d md;exact (row 19 _ (by decide) (by decide)).trans (w.gates d md)
  refine ⟨rebuilt,⟨⟨?_,?_,rebuilt.keys.2,rebuilt.keys.1⟩,?_,?_,key,s.room,s.bound,s.count,?_,?_⟩⟩
  · intro i mi;exact (many 14 _ _ (by decide) (by decide)).trans (s.journal.left i mi)
  · intro i mi;exact (many 14 _ _ (by decide) (by decide)).trans (s.journal.right i mi)
  · obtain ⟨v,r,q⟩:=s.view
    refine ⟨v,?_,q⟩
    intro i mi
    exact ⟨(row 15 _ (by decide) (by decide)).trans (r i mi).1,
      (row 17 _ (by decide) (by decide)).trans (r i mi).2.1,
      (row 16 _ (by decide) (by decide)).trans (r i mi).2.2⟩
  · intro i mi;exact (row 0 _ (by decide) (by decide)).trans (s.blocks i mi)
  · intro i mi p
    exact (fixed 13 (dir i) 1 (sq.down (by decide)) (sm.down (s.room i mi)) (sq.down (by decide))
      (by unfold notClock dir;omega)).trans (s.first i mi p)
  intro k mk
  exact (fixed 13 (dir (Reopen.tip x.book k)) 0 (sq.down (by decide))
    (sm.down (s.room _ (tipLive a mk))) small_zero (by unfold notClock;omega)).trans (s.last k mk)

#print axioms stableSlots
end WordAudit.Clock.Bind
