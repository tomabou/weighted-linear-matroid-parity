import PortOrderGeometry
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

def pairs : List Word :=
  [.mov 54 36,.plus 54 1 6,.dec 54,.mov 55 36,.plus 55 1 12,.dec 55,
   .lit 58 0,.plus 58 42 2,.mov 59 58,.inc 59,
   .lit 60 0,.plus 60 41 2,.mov 61 60,.plus 60 44 2,.plus 61 43 2,.lit 62 1]

structure Pins (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop
    extends Layout t D R x where
  rows : x.index 54=top R D.u.n-1
  cols : x.index 55=top (top R D.u.n) D.u.n-1
  low : x.index 58=2*D.d.line
  next : x.index 59=2*D.d.line+1
  mate : x.index 60=SinglePortStart.root D.u D.d.mate
  tip : x.index 61=SinglePortStart.root D.u D.d.top
  temp : x.index 62=1

theorem pinRun (sc : Scalars P) (h : Layout t D R x) :
    ∃ y, Runs sc D.u (commands pairs) x y (44*D.N+22) ∧ Quiet x y ∧ Pins t D R y := by
  let y := endAt x pairs
  have q : Quiet x y := by
    simp only [y,pairs,endAt,Word.eval,jumped]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  have l := D.offer.line
  have w := D.cap
  have m := D.m
  have a := D.offer.row
  have b := D.offer.col
  refine ⟨y,(commandsRun sc D.u x pairs rfl).mono ?_,q,⟨⟨h.dim,h.root,h.address,h.pairs,h.count,
    h.line,h.first,h.second,h.size⟩,h.span,h.side,h.role,h.start⟩,?_,?_,?_,?_,?_,?_,rfl⟩
  · change 1+(x.index 1*9+2+(1+(1+(x.index 1*15+2+(1+(1+(x.index 42*5+2+
      (1+(1+(1+(x.index 41*5+2+(1+(x.index 44*5+2+(x.index 43*5+2+(1+0)))))))))))))))≤_
    rw [h.dim,h.line,h.count,h.first,h.second];unfold Job.N;omega
  · change x.index 36+x.index 1*6-1=_
    rw [h.dim,h.root];unfold top Job.N;omega
  · change x.index 36+x.index 1*12-1=_
    rw [h.dim,h.root];unfold top Job.N;omega
  · change 0+x.index 42*2=_
    rw [h.line];omega
  · change 0+x.index 42*2+1=_
    rw [h.line];omega
  · change 0+x.index 41*2+x.index 44*2=_
    rw [h.count,h.second];unfold SinglePortStart.root;have := D.launch;omega
  change 0+x.index 41*2+x.index 43*2=_
  rw [h.count,h.first];unfold SinglePortStart.root;have := D.launch;omega

#print axioms pinRun
end PortOrder
