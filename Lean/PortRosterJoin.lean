import PortRosterMerge
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Read the two merge heads and select the persistent class for the
current slot. This stage advances its two cursors independently and
does not modify the input arrays. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

namespace Merge

def Row (t : Table) (u : Input F P) (x : Ctrl F P) (i : Nat) (R : List Nat) :=
  Tail x.index (queueBase t u) (positions t u) (x.index 10) (x.index 25) (64*u.n) i R

def Col (t : Table) (u : Input F P) (x : Ctrl F P) (i : Nat) (C : List Nat) :=
  Tail x.index (queueBase t u) (positions t u) (x.index 14) (x.index 26) (64*u.n) i C

structure Idle (x y : Ctrl F P) : Prop where
  keep : ∀ k, k≠10 → k≠14 → (k<19 ∨ 21<k) → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def combine :=
  take 10 25 ;;ₚ block [.mov 20 19] ;;ₚ take 14 26 ;;ₚ block [.mov 21 19] ;;ₚ compute .seed

theorem seedInitial (R C : List Nat) (i : Nat) :
    seed (indicator R i) (indicator C i)=initial R C i := by
  by_cases a : i∈R <;> by_cases b : i∈C <;> simp [seed,indicator,initial,a,b]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem combineRun (sc : Scalars P) (h : Row t u x i R) (k : Col t u x i C)
    (p : x.index 15=i) (keys : Keys x) (hi : i<64*u.n) :
    ∃ y, Runs sc u combine x y 21 ∧ Idle x y ∧
      Row t u y (i+1) R ∧ Col t u y (i+1) C ∧ y.index 19=(initial R C i).code := by
  have := bounds t u
  obtain ⟨a,r,f,rt,ra⟩ := takeRun sc u p h hi (by decide)
  let b := setI a 20 (a.index 19)
  have g : Runs sc u (block [.mov 20 19]) a b 1 := straight sc u a _
  have first (j : Nat) (l : j≠10) (m : j≠19) (n : j≠20) : b.index j=x.index j :=
    (set_ne _ _ n).trans (f.keep _ m l)
  have tail : Col t u b i C := by
    unfold Col
    rw [first 14 (by decide) (by decide) (by decide),first 26 (by decide) (by decide) (by decide)]
    exact Tail.copy k (fun _ l _=>first _ (by omega) (by omega) (by omega))
  have reg : b.index 15=i := (first 15 (by decide) (by decide) (by decide)).trans p
  obtain ⟨c,q,d,ct,ca⟩ := takeRun sc u reg tail hi (by decide)
  let v := setI c 21 (c.index 19)
  have step : Runs sc u (block [.mov 21 19]) c v 1 := straight sc u c _
  have both : Idle x v := by
    refine ⟨?_,d.field.trans f.field,d.val.trans f.val,d.res.trans f.res⟩
    intro j l m n
    exact (set_ne _ _ (show j≠21 by omega)).trans
      ((d.keep _ (by omega) m).trans (first _ l (by omega) (by omega)))
  have kv : Keys v :=
    ⟨(both.keep _ (by decide) (by decide) (by decide)).trans keys.zero,
      (both.keep _ (by decide) (by decide) (by decide)).trans keys.one,
      (both.keep _ (by decide) (by decide) (by decide)).trans keys.two,
      (both.keep _ (by decide) (by decide) (by decide)).trans keys.three⟩
  let y := setI v 19 (seed (v.index 20) (v.index 21)).code
  have keep : Idle x y := by
    refine ⟨?_,both.field,both.val,both.res⟩
    intro j l m n
    exact (set_ne _ _ (show j≠19 by omega)).trans (both.keep _ l m n)
  have y10 : y.index 10=a.index 10 := d.keep 10 (by decide) (by decide)
  have y14 : y.index 14=c.index 14 := rfl
  have left : v.index 20=indicator R i := (d.keep 20 (by decide) (by decide)).trans ra
  have right : v.index 21=indicator C i := ca
  refine ⟨y,r.seq (g.seq (q.seq (step.seq (seedRun sc u kv)))),keep,?_,?_,?_⟩
  · unfold Row
    rw [y10,keep.keep 25 (by decide) (by decide) (by decide)]
    exact rt.copy (fun _ l _=>keep.keep _ (by omega) (by omega) (by omega))
  · unfold Col
    have last : y.index 26=b.index 26 := d.keep 26 (by decide) (by decide)
    rw [y14,last]
    apply ct.copy
    intro j l _
    exact (keep.keep _ (by omega) (by omega) (by omega)).trans
      (first j (by omega) (by omega) (by omega)).symm
  change (seed (v.index 20) (v.index 21)).code=_
  rw [left,right,seedInitial]

#print axioms combineRun
end Merge
end PortRoster
