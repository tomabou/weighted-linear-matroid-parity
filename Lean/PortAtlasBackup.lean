import PortAtlasBase
/-! A 25N-word shadow of the live descriptor band under the old
field frontier, disjoint from the persistent header at the new one.
These are stale index words of the preceding materialized chart. -/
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
open PortFreshBank (top)
open PortScanArena (mark)
def vault (t : Table) (u : Input F P) := top t u+8
def spanShadow (u : Input F P) := 25*physical u.n

theorem vaultBound (boot : PortRosterBootPC.Ready t price D x) :
    vault t D.u+spanShadow D.u≤x.index 2 := by
  let q := boot.toSorted.fresh.live
  have hi := boot.opened.loaded.space.high
  have b := q.order.base
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have r := (q.leftCoeff 0 (by omega)).2.1
  have c := q.cacheEnd
  change x.index (header t+1)+D.N*D.N≤x.index (header t+2) at b
  change x.index (header t+2)+0<x.index (header t+6) at r
  change x.index (header t+6)+D.N≤x.index 2 at c
  change top t D.u+8+25*D.N≤x.index 2
  have scale := Nat.mul_le_mul_right D.N n
  omega

#print axioms vaultBound
end PortAtlas
