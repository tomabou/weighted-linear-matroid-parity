import PortAtlasTransfer

/-! Run the cold, stable, paired seeding pass immediately after the actual
four-bank build. This step does not assert that the cursors have been
trimmed or that a winning first contact exists. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortSeedPair (Board plant plantRun Frozen)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

structure Seeded (prior : Request t price D x)
    (y : Ctrl F P) (trees : Trees) : Prop extends Ready prior y trees where
  board : Board y D.u.n (x.index 2) (base t D) (labelsOf prior true) (labelsOf prior false)

theorem run (h : Ready prior y trees) (wide : 128≤header t) :
    ∃ z, Runs D.sc D.u plant y z (75*D.N) ∧
      Frozen D.u.n (x.index 2) y z ∧ Seeded prior z trees := by
  obtain ⟨z,r,f,b⟩ := plantRun D.sc D.u (ready h)
  exact ⟨z,r,f,preserve h wide f,b⟩

#print axioms run

end PortAtlas

