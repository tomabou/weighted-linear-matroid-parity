import PortOrderHead
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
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


theorem Quiet.manifest (f : Quiet x y) (wide : 128≤header t)
    (a : Manifest t D.u D.d x) : Manifest t D.u D.d y := by
  have m : 128≤archive t D.u.n := by unfold archive;omega
  exact ⟨(f.keep _ (by omega)).trans a.width,(f.keep _ (by omega)).trans a.pairs,
    (f.keep _ (by omega)).trans a.line,(f.keep _ (by omega)).trans a.top,
    (f.keep _ (by omega)).trans a.mate,(f.keep _ (by omega)).trans a.rank⟩

theorem enterRun (sc : Scalars P) (wide : 128≤header t) (sp : Space t D.u x)
    (ar : Arena t D.u R x) (m : Manifest t D.u D.d x) (dim : x.index 1=D.N) :
    ∃ y,Runs sc D.u (enter t) x y (135*D.N+55) ∧ Quiet x y ∧ Facts t D R y := by
  obtain ⟨v,r,g,o,z⟩ := PortRole.recoverRun sc sp
  have q : Quiet x v := by
    refine ⟨?_,g.val,fun _ _=>congrFun g.field _,g.res⟩
    intro i a
    rcases a with low | eq | high
    · exact g.same _ (by omega)
    · exact z _ (by omega) (by omega)
    exact g.same _ (by omega)
  have d := (q.keep 1 (by decide)).trans dim
  let w := endAt v (aim t)
  have f : Quiet v w := by
    simp only [w,aim,endAt,Word.eval,jumped]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  have pos : w.index 39=archive t D.u.n := by
    change header t+10+v.index 1*12=_
    rw [d];unfold archive Job.N;omega
  obtain ⟨h,b⟩ := pulled sc wide ((q.trans f).manifest wide m) pos d (o.trans ar.first)
  have fee : price v (aim t)=1+(v.index 1*15+2+0) := rfl
  refine ⟨_,(r.seq ((commandsRun sc D.u v (aim t) rfl).seq
    (straight sc D.u w gather))).mono ?_,(q.trans f).trans h,b⟩
  rw [fee,d]
  change 120*D.N+36+1+(1+(D.N*15+2+0)+11)≤_
  omega

#print axioms enterRun
end PortOrder
