import PortPeelRoute
import PortChartRelabel

/-!
The replay edits the flag and position banks, not the descriptor window or
the first ten arithmetic registers. At least one ledger unit is available
for fetching the two cursor addresses: for an empty queue that unit is
drawn from the final-stage reserve, never a fictitious rank operation.
-/
namespace PortReplayBill
open Lean.Grind PortBill PortPrefix PortDispatchLedger
open PortChart (Tracks Manifest Labels tape archive archiveDir flags queueBase positions extent)
open PortChart.Replay (Changed)
open PortPivot (Bid)
open PortPivotSeries (book Legal)
open PortRankLedger (Billed)
open PortFuel (prices)
open StencilRelink (Buffer)
open StencilStartup (directory)
open StencilPivotQueue (Pairs)
open StencilPivotCursor (key)
open StencilPort (header)
open ParityPriceDigits (count)
open ParityCode
open TensorBlocks (Table)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)

variable {F P : Type} {t : Table} {u : Input F P} {xs : Pairs} {x y : Ctrl F P}
    {w c R : Nat} {bill : Bill}

def fee (u : Input F P) (xs : Pairs) :=
  32*(64*u.n)+4*count u+28+xs.length*(15*count u+11)

theorem linear [Field F] (legal : u.Legal) (xs : Pairs) :
    1+fee u xs ≤ 64*(max 1 xs.length*(physical u.n*width u.n)) := by
  have n := Nat.lt_of_lt_of_le legal.1 legal.2.1
  have cap : count u≤u.n := by
    have m := legal.2.1
    unfold count Input.n at *
    omega
  have lin := Nat.le_mul_of_pos_right (physical u.n) (FiveBound.width_pos n)
  have first := Nat.le_mul_of_pos_left (physical u.n*width u.n)
    (show 0<max 1 xs.length by omega)
  have next := Nat.mul_le_mul (show xs.length ≤ max 1 xs.length by omega)
    (show 15*count u+11≤physical u.n*width u.n by unfold physical at *;omega)
  unfold fee physical at *
  omega

variable [Field F] {s : Store F}

theorem buffer (b : Buffer t s (physical u.n) w (directory t u.n) (tape x))
    (room : extent t u≤x.index (header t+1)) (h : Changed t u x y 10) :
    Buffer t s (physical u.n) w (directory t u.n) (tape y) := by
  have high := StencilPivotWindow.ceiling t
  have first : key (directory t u.n) (physical u.n)+2=archive t u.n := (archiveDir _ _).symm
  have lim := (StencilPivotWindow.bounds b).1
  have before : flags t u.n=archive t u.n+6 := rfl
  have span : queueBase t u=flags t u.n+count u := rfl
  have wherePos : positions t u=queueBase t u+2*physical u.n := rfl
  have endAt : extent t u=positions t u+count u := rfl
  refine StencilPivotWindow.keep b ?_ (fun i _ => congrFun h.field i)
  intro i live
  change i<7 ∨ i=9 ∨ (header t≤i ∧ i<key (directory t u.n) (physical u.n)) ∨
      x.index (header t+1)≤i at live
  exact h.same i (by omega) (by omega) (by omega)

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
    [OrderedAdd P] {v : Book F P}

theorem paid (legal : u.Legal) (hc : 64≤c) (deg R : Nat)
    (good : Legal (physical u.n) (eval s) xs)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v)) :
    1+fee u xs≤cost bill (prices u.n c deg R) := by
  rw [PortFuel.scale]
  have cap : 64≤PortAdaptive.factor c deg u.n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  exact Nat.le_trans (linear legal xs) (Nat.mul_le_mul cap
    (PortPeelSalary.amount R good mode work))

#print axioms linear
#print axioms buffer
#print axioms paid
end PortReplayBill
