import WordGaugeCenters
/-! No change of an idle price visible on both sides of a real debit,
except potentially at the two addresses installed by its mint. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open WordOrbit.Address (axes)
open WordSize (now)
theorem rest (a : Ready sc u x) (m : i∈axes x) (idle : x.line.desk.s.g.role i=.idle) :
    raw x.line i=.idle ∧ inner x.line i=.idle := by
  cases own : x.line.mark (x.line.desk.s.g.block i) with
  | none => simp [raw,inner,own,idle]
  | some d =>
    have ad:=(share a m idle own).2.1
    simp [raw,inner,own,ad]

theorem persistent (p : Debit a D y E b) :
    ∃t d,∀i,i≠t → i≠d → i∈axes x → x.line.desk.s.g.role i=.idle →
      i∈axes y → y.line.desk.s.g.role i=.idle →
      y.line.desk.s.g.h i=x.line.desk.s.g.h i := by
  obtain ⟨t,d,eq⟩:=edits p
  refine ⟨t,d,fun i ne nd m idle n idem=>?_⟩
  have st := a.state.mounted.st
  obtain ⟨fro,inn⟩:=rest a m idle
  have dep := (WordSize.actualFlux p).2.1 i
  rw [depthTick st m,inn] at dep
  rw [st.escrow.passive _ m idle,p.after.state.mounted.st.escrow.passive _ n idem]
  change y.book.p i-depthAt y.book i=x.book.p i-depthAt x.book i
  rw [dep,eq i ne nd fro]
  rfl

#print axioms persistent
end WordOrbit.Raw
