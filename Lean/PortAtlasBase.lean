import PortRoleSource
import PortSeedSeal
/-! An arbitrary ordinary (unsheared-after-launch) request. The only
semantic constraint on the desk here is its full work matrix. There is
no requirement that a positive sender is still one of the original
sources, that no clock has moved, or that this search is the first. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}

structure Request (_t : Table) (_price : Cmd) (D : Job F P) (_anchor : Ctrl F P) where
  desk : Desk F P
  matrix : desk.shelf.M=(PortPivot.phase2 D.u D.d).M

abbrev Request.task (p : Request t price D x) := PortRole.task D p.desk

structure Memory (t : Table) (D : Job F P) (y : Ctrl F P) : Prop where
  space : Space t D.u y
  buffer : Buffer t (PortScanRecovered.start D) D.N (width D.u.n) (directory t D.u.n) (tape y)

structure Ready (prior : Request t price D x) (y : Ctrl F P) (trees : Trees) : Prop where
  arena : Arena t D.u (x.index 2) y
  chart : Memory t D y
  heap : Banks y D.u.n (x.index 2) (base t D) prior.task trees
  first : y.index 27=output t D.u
  last : y.index 30≤roles t D.u

theorem Memory.protect (m : Memory t D x) {R : Nat} (ar : Arena t D.u R x)
    (g : Protected t D.u R x y) : Memory t D y :=
  ⟨(g.mask ar).space m.space ((g.strong ar.above).2.1.trans m.space.dim),
    g.buffer ar m.buffer⟩

#print axioms Memory.protect
end PortAtlas
