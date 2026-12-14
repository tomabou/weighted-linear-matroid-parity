import PortPulseTrace
import PortChartHarvest

/-! Exact chronological forest attached to the computed harvest; the same
real walk gives the selected matching rectangle and the per-prefix receipts.
This is an observer on the semantic sweep, not a claim that those receipts
are evaluated by the physical machine. -/
namespace PortPulse
open Lean.Grind ParityMachine ParityCode ParityPrice
open PortChart PortChart.Exit PortChart.Exit.Sweeper
open PortChart.Exit.Potential (keys white key fresh keyIn narrow rank)
open ForestLine.Executable (Desk Fork Cutout Frontline)
open ForestLine.Executable.Desk (Response)
open PortLedger (Outside Valid created absorbed)
open PortFreshPairs (demand)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {F P : Type} {g : Nat} {s q z y : Frontline F P} {i j k r t d n p m : Nat}
    {b a : Archive}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {w v w' : Books P} {δ : Lex P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortBill (lines)
open PortLaunch (frontline desk)
open ForestLine.Executable (Shelf)
open TensorBlocks (Table)

variable {T : Table} {program : Cmd} {D : Job F P} {x : Ctrl F P}

theorem allocated (boot : PortWeighted.Started T program D x) :
    Names (lines D.u.m D.u.n) (frontline D.u D.sc T x) nil := by
  have p : (List.range (PortController.span D.u)).Perm (desk D.u D.sc T x).shelf.axes := by
    rw [PortLaunch.shelfRead boot]
    simpa only [Shelf.axes,Shelf.rows,Shelf.cols,List.append_nil] using PortLaunch.partition D
  apply zero
  intro k m
  obtain ⟨i,on,rfl⟩ := key.mp m
  have live := List.mem_range.mp (p.mem_iff.mpr on)
  have even := D.even
  change i/2∈List.range (lines D.u.m D.u.n)
  rw [List.mem_range]
  unfold PortController.span Input.n at live
  unfold lines Input.n
  omega

def audit (T : Table) (u : Input F P) (sc : Scalars P) (x : Ctrl F P) :=
  let s := frontline u sc T x
  record (receipt (lines u.m u.n)) sc (3*s.width) s (PortChart.Exit.initial u x) nil

theorem observed (boot : PortWeighted.Started T program D x) :
    let s := frontline D.u D.sc T x
    let w := PortChart.Exit.initial D.u x
    let z := readHarvest T D.u D.sc x
    let g := lines D.u.m D.u.n
    let e := audit T D.u D.sc x
    (∃ p k, Trace D.sc D.u g s w nil z.front z.ledger e e.calls.length p k) ∧
      Valid g (waiting g e.calls) ∧
      (PortLedger.cuts (book g e.calls).last).length=(roots e.calls).length ∧
      ParityNonzero.Only z.board.M z.board.X z.board.Y z.board.matching := by
  let s := frontline D.u D.sc T x
  have base := OpenPhase.actual boot
  have clear : Clear s := by intro i r bad;exact nomatch bad.2.2
  obtain ⟨p,k,m,t⟩ := drive (3*s.width) base clear (allocated boot)
    (Potential.rankBound s.desk s.mark)
  obtain ⟨_,len,names⟩ := t.real
  rw [show nil.calls.length=0 from rfl,Nat.zero_add] at len
  subst m
  exact ⟨⟨p,k,t⟩,names.ready,parent_count,(readSound boot).exact.2.2.2.2.2⟩

#print axioms allocated
#print axioms observed
end PortPulse
