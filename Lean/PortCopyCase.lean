import PortAtlasPC
import PortArmAlternatives
/-! Exact alternatives at the machine's first PP event, not an assumed
fork or a nondeterministic choice between the two continuations. -/
namespace PortAtlasPC
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee)
open PortAtlas (Cycle End charge core)
open PortClip (rootsFee)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrderProgram (left entry)
open PortOrderPanel (lead resume)
open PortNativePC (beginAt)


open PortTracked (debit start)
open PortResidual (period)
variable {u : Input F P} {c C : Nat}

open PortPrefix (spent diff)
open PortResidual (tariff)
open PortDispatchLedger (kernel)

open PortArm.Stack (readFork)
open PortClip (ExchangeAt)
open ForestLine.Executable (Fork)
variable {b : Cycle F P} {same cross : Nat}

theorem Reached.empty (h : Reached prior b y i j same cross) : b.purse.cs=[] := by
  cases eq : b.purse.cs with
  | nil => rfl
  | cons a l =>
    obtain ⟨d,p⟩ := h.ready.actual.phase.base.ports.cover a (by rw [eq];simp)
    rw [h.ready.bare] at p
    contradiction

/-- The same ledger, physical state and ancestor branch determine a real
fork (same root) or a raw augmenting exchange with no provisional dummies. -/
theorem Reached.alternatives (h : Reached prior b y i j same cross) :
    let net := h.ready.actual.session.armed.ready.live.family
    (y.pc=same ∧ y.index 18=1 ∧ b.desk.ancestorAt i=b.desk.ancestorAt j ∧
        Fork net i j (readFork b.desk.s.g.block y)) ∨
    (y.pc=cross ∧ y.index 18=0 ∧ b.desk.ancestorAt i≠b.desk.ancestorAt j ∧
        ExchangeAt D.u (z.index 2) y b.line b.purse) := by
  intro net
  obtain ⟨x,f,m⟩:=h.trace
  rcases m.decide h.hit h.empty with ⟨flag,_,fork⟩|⟨flag,_,path⟩
  · have eq : b.desk.ancestorAt i=b.desk.ancestorAt j := by
      apply Decidable.of_not_not
      intro ne
      have p := h.tested.mpr ne
      rw [test,flag,m.cursor.zero] at p
      exact (by decide : ¬(1:Nat)≤0) p
    exact .inl ⟨h.pc.trans (by simp [land,eq]),flag,eq,fork⟩
  have ne : b.desk.ancestorAt i≠b.desk.ancestorAt j :=
    h.tested.mp (by rw [test,flag];exact Nat.zero_le _)
  exact .inr ⟨h.pc.trans (by simp [land,ne]),flag,ne,path⟩

#print axioms Reached.alternatives
end PortAtlasPC
