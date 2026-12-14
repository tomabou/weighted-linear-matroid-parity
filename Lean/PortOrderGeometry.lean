import PortOrderEnter
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}


def geometry : List Word :=
  [.lit 46 0,.plus 46 41 2,.plus 46 45 2,.mov 47 39,.inc 47,.plus 47 41 2,.plus 47 1 2,
   .mov 48 36,.plus 48 1 280,.mov 49 36,.plus 49 1 272]

structure Layout (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop
    extends Facts t D R x where
  span : x.index 46=PortController.span D.u
  side : x.index 47=extent t D.u
  role : x.index 48=bank D.u.n R
  start : x.index 49=room D.u.n R

theorem geometryRun (sc : Scalars P) (h : Facts t D R x) :
    ∃ y,Runs sc D.u (commands geometry) x y (580*D.N+17) ∧ Quiet x y ∧ Layout t D R y := by
  let y := endAt x geometry
  have q : Quiet x y := by
    simp only [y,geometry,endAt,Word.eval,jumped]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  have count : count D.u≤D.N := by have := D.cap;unfold Job.N;omega
  have m : D.u.m≤D.N := by have := D.m;unfold Job.N;omega
  refine ⟨y,(commandsRun sc D.u x geometry rfl).mono ?_,q,
    ⟨h.dim,h.root,h.address,h.pairs,h.count,h.line,h.first,h.second,h.size⟩,?_,?_,?_,?_⟩
  · change 1+(x.index 41*5+2+(x.index 45*5+2+(1+(1+(x.index 41*5+2+(x.index 1*5+2+
      (1+(x.index 1*283+2+(1+(x.index 1*275+2+0))))))))))≤_
    rw [h.dim,h.count,h.size];omega
  · change 0+x.index 41*2+x.index 45*2=_
    rw [h.count,h.size];unfold PortController.span;have := D.launch;omega
  · change x.index 39+1+x.index 41*2+x.index 1*2=_
    rw [h.address,h.count,h.dim]
    unfold extent positions queueBase flags Job.N;omega
  · change x.index 36+x.index 1*280=_
    rw [h.dim,h.root];unfold bank physical Job.N;omega
  change x.index 36+x.index 1*272=_
  rw [h.dim,h.root];unfold room physical Job.N;omega

#print axioms geometryRun
end PortOrder
