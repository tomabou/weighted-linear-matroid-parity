import PortFreshDesk
import PortRosterLaunch
import PortLaunchSample

/-! Loading the free queue does not perturb the first physical scan,
its compacted inputs, the live chart, or the price registers. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


open PortLaunch (Sorted desk)
open PortPivot (phase2)
open PortRoster.Merge (Raw orderBound)
open PortOuterDebit (record)
open ForestLine.Executable (Shelf)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P}

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P]
    [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Frame.raw (f : Frame t u x y) (a : Raw t u R C x) : Raw t u R C y := by
  have b := PortRoster.bounds t u
  have q : extent t u≤base t u := Nat.le_add_right _ _
  have l := orderBound (64*u.n) R
  have r := orderBound (64*u.n) C
  refine ⟨a.low,?_,(f.low _ (by decide) (by omega)).trans a.first,
    (f.low _ (by decide) (by omega)).trans a.middle,
    (f.low _ (by decide) (by omega)).trans a.last,?_,?_⟩
  · change _≤y.index (header t+1)
    rw [f.low _ (by omega) (by omega)]
    exact a.room
  · exact a.rows.copy (fun _ i j=>f.low _ (by omega) (by omega))
  exact a.cols.copy (fun _ i j=>f.low _ (by omega) (by omega))

theorem Frame.sorted (a : Frame t D.u x y) (lay : Space t D.u x) (h : Sorted t D x) :
    Sorted t D y := by
  have b := before t D.u
  have high : y.index (header t+1)=x.index (header t+1) :=
    a.low _ (by omega) (by omega)
  have keep := a.buffer lay h.start.buffer
  have fresh : Fresh t D y :=
    ⟨h.fresh.signed.move a.val,a.res.trans h.fresh.result,keep.live,keep.directory,keep.ptr,
      high.trans h.fresh.base,fun i hi j hj=>(congrFun a.field _).trans (h.fresh.data i hi j hj)⟩
  have q : flags t D.u.n+count D.u=queueBase t D.u := rfl
  have bits : Tagged t D.u (phase2 D.u D.d).B y := by
    intro i hi
    have lo : 49<flags t D.u.n := by unfold flags;omega
    rw [a.low _ (by omega) (by omega)]
    exact h.archive.flags i hi
  refine ⟨fresh,⟨a.manifest h.archive.metadata,bits,by rw [high];exact h.archive.room⟩,
    by rw [high];exact h.queue,a.res.trans h.empty,
    a.raw (R:=(phase2 D.u D.d).B) (C:=(phase2 D.u D.d).N) h.input,?_⟩
  unfold PortLaunch.origin
  rw [a.val]
  exact h.time

#print axioms Frame.raw
#print axioms Frame.sorted
end PortFreshBank
