import PortOrderPair
/-! Recover the true order of the two moved low coordinates. It is
not derivable just by sorting their raw names; the leading column can
be odd. A real input test handles ordinary lines. On a padding line
the maximal live row is necessarily the odd identity column. -/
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

open PortPivot (X Y gate gate_of_top low_labels)

theorem padTop (D : Job F P) (high : D.u.g≤D.d.line) :
    X D.u D.d.line D.d.top=0 := by
  have a := D.offer.top
  have row := a.row
  have ord : D.u.n≤2*D.d.line := Nat.mul_le_mul_left 2 high
  have count := D.launch
  have line := D.offer.line
  apply Decidable.byContradiction
  intro nz
  have eq : D.d.top+D.u.n=2*D.d.line := by
    rw [X,ParityPad.matrix] at nz
    split at nz
    · split at nz
      · omega
      split at nz
      · assumption
      contradiction
    contradiction
  have small : D.d.top+1<D.u.m := by omega
  have same : Y D.u D.d.line (D.d.top+1)=X D.u D.d.line D.d.top := by
    simp [X,Y,ParityPad.matrix,small,row,show ¬2*D.d.line<D.u.n by omega,
      show ¬2*D.d.line+1<D.u.n by omega,eq,show D.d.top+1+D.u.n=2*D.d.line+1 by omega]
  have := a.max _ small (Or.inr (fun g=>nz (same.symm.trans g)))
  omega

def swapOps : List Atom := [.mov 63 58,.mov 58 59,.mov 59 63]
def align :=
  fork (.le 40 42) skip (PortChart.read 62 43 58 ;;ₚ fork (.zero (.reg 1)) skip (block swapOps))

structure Fixed (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop
    extends Layout t D R x where
  rows : x.index 54=top R D.u.n-1
  cols : x.index 55=top (top R D.u.n) D.u.n-1
  low : x.index 58=trail D.u D.d.line
  next : x.index 59=lead D.u D.d.line
  mate : x.index 60=SinglePortStart.root D.u D.d.mate
  tip : x.index 61=SinglePortStart.root D.u D.d.top

theorem Pins.keep (h : Pins t D R x) (nz : X D.u D.d.line D.d.top=0) :
    Fixed t D R x := by
  refine ⟨h.toLayout,h.rows,h.cols,?_,?_,h.mate,h.tip⟩
  · simp only [trail,gate_of_top D.offer.top,nz,↓reduceIte,h.low]
  simp only [lead,gate_of_top D.offer.top,nz,↓reduceIte,h.next]

theorem alignRun (sc : Scalars P) (h : Pins t D R x) :
    ∃ y, Runs sc D.u align x y 8 ∧ Quiet x y ∧ Fixed t D R y := by
  by_cases c : x.index 40≤x.index 42
  · have high := c
    rw [h.pairs,h.line] at high
    exact ⟨x,(Runs.yes (d:=.le 40 42) c (Runs.skip sc D.u x) _).mono (by decide),
      Quiet.self _,h.keep (padTop D high)⟩
  have l : x.index 43<D.u.m := h.first.symm ▸ D.offer.row
  have b : x.index 58<D.u.n := by
    rw [h.pairs,h.line] at c
    rw [h.low,Input.n];omega
  have r := readRun sc 62 l b
  rw [h.temp,h.first,h.low] at r
  let v := setF x 1 (D.u.a D.d.top (2*D.d.line))
  have t0 : v.field 1=X D.u D.d.line D.d.top := by
    change D.u.a D.d.top (2*D.d.line)=_
    simp only [X,ParityPad.matrix,D.offer.row,←h.low,b,↓reduceIte]
  have q : Quiet x v := ⟨fun _ _=>rfl,rfl,by
    intro i a
    simp [v,setF,put,show i≠1 by omega],rfl⟩
  by_cases z : v.field 1=0
  · have left := Runs.yes (d:=.zero (.reg 1)) z (Runs.skip sc D.u v) (block swapOps)
    exact ⟨v,(Runs.no (d:=.le 40 42) c (r.seq left) skip).mono (by decide),q,
      (show Pins t D R v from
        ⟨⟨⟨h.dim,h.root,h.address,h.pairs,h.count,h.line,h.first,h.second,h.size⟩,h.span,h.side,h.role,
           h.start⟩,h.rows,h.cols,h.low,h.next,h.mate,h.tip,h.temp⟩).keep (t0.symm.trans z)⟩
  have action := Runs.no (d:=.zero (.reg 1)) z (straight sc D.u v swapOps) skip
  have nz : X D.u D.d.line D.d.top≠0 := fun a=>z (t0.trans a)
  refine ⟨_,(Runs.no (d:=.le 40 42) c (r.seq action) skip).mono (by decide),?_,
    ⟨⟨h.dim,h.root,h.address,h.pairs,h.count,h.line,h.first,h.second,h.size⟩,h.span,h.side,h.role,h.start⟩,
    h.rows,h.cols,?_,?_,h.mate,h.tip⟩
  · simp only [swapOps,after,act]
    repeat' apply Quiet.set (ok:=by decide)
    exact q
  · change x.index 59=_
    simp only [trail,gate_of_top D.offer.top,nz,↓reduceIte,h.next]
  change x.index 58=_
  simp only [lead,gate_of_top D.offer.top,nz,↓reduceIte,h.low]

#print axioms alignRun
end PortOrder
