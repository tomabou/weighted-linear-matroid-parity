import PortChartGaugeLoop
import PortChartGaugeLocate

/-! The physical lookup inspects only the opposite axis, in the original order. No values of the stored square's unused half are assumed zero. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Device
open StencilClipSpec (agrees)
open FiveStore (eval dense Store)
open PortBill (physical)
open FiveBound (width)
variable {A : Nat→Nat→F} {s₀ s₁ : Store F}

def query (w : Books P) (k : Nat) : PortGauge.Seek.Query P :=
  ⟨tip w k,rotate w k,w.sets k,w.p (tip w k)+Spine.depths w (tip w k),
    fun i=>Spine.depths w i-w.p i⟩

def opposite (g : Tray F) (w : Books P) (k : Nat) := if row w k then g.cols else g.rows

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem oppositeAxis {g : Tray F} (m : i∈opposite g w k) : i∈g.axes := by
  unfold opposite at m
  split at m
  · exact List.mem_append_right _ m
  exact List.mem_append_left _ m

omit [LE P] [DecidableLE P] in
theorem arrangement : (query w k).left r=first w k r ∧ (query w k).right r=second w k r := by
  cases e : row w k <;> simp [query,PortGauge.Seek.Query.left,PortGauge.Seek.Query.right,
    first,second,rotate,e]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem firstMatch {xs : List Nat} {f h : Nat→Bool} (same : ∀i∈xs,f i=h i) :
    xs.find? f=xs.find? h := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.find?_cons,List.find?_cons,same _ List.mem_cons_self,ih (fun j m=>same j (List.mem_cons_of_mem _ m))]

variable [DecidableEq P]
variable (v : Vault sc u g w) (m : k∈w.cs)
include v m

theorem checked (pre : agrees g.M (eval s₀) g.rows g.cols) (hi : i∈opposite g w k) :
    (query w k).hit s₀ i=Spine.candidate (Spine.depths w) w g k i := by
  have actual : (query w k).probe s₀ i=get g w k (tip w k) i := by
    rw [PortGauge.Seek.Query.probe,arrangement.1,arrangement.2]
    obtain ⟨a,b⟩ := endsOf v m
    by_cases e : row w k=true
    · have t : tip w k∈g.rows := by unfold row at e;rw [tip,ite_eq_left e];exact List.mem_append_right _ a
      rw [opposite,ite_eq_left e] at hi
      rw [first,second,get,ite_eq_left e,ite_eq_left e,ite_eq_left e]
      exact (pre _ t _ hi).symm
    have t : tip w k∈g.cols := by unfold row at e;rw [tip,ite_eq_right e];exact List.mem_append_right _ b
    rw [opposite,ite_eq_right e] at hi
    rw [first,second,get,ite_eq_right e,ite_eq_right e,ite_eq_right e]
    exact (pre _ hi _ t).symm
  have price : (query w k).target=(query w k).score i ↔
      w.p (tip w k)+Spine.depths w (tip w k)+(w.p i-Spine.depths w i)=0 := by
    simp only [query];grind only
  simp only [PortGauge.Seek.Query.hit,actual,price,Spine.candidate]
  rfl

theorem found (pre : agrees g.M (eval s₀) g.rows g.cols) {todo : List Nat}
    (need : k∈todo) :
    (opposite g w k).find? ((query w k).hit s₀)=Spine.first w todo g k := by
  let ok := Spine.candidate (Spine.depths w) w g k
  rw [firstMatch (fun i hi=>checked v m pre hi),Spine.first,Spine.pick,ite_eq_left need,
    Shelf.axes,List.find?_append]
  have touch (i : Nat) (e : ok i=true) := slots v ((Spine.recognize v m (fun _ _=>rfl)).mp e)
  by_cases e : row w k=true
  · have gone : g.rows.find? ok=none := by
      refine List.find?_eq_none.mpr ?_
      intro i hr a
      have t := (touch i a).2.1
      rw [second,ite_eq_left e] at t
      exact Shelf.noCross v.grounded.sparse hr t
    rw [opposite,ite_eq_left e,gone]
    rfl
  have gone : g.cols.find? ok=none := by
    refine List.find?_eq_none.mpr ?_
    intro i hc a
    have t := (touch i a).1
    rw [first,ite_eq_right e] at t
    exact Shelf.noCross v.grounded.sparse t hc
  rw [opposite,ite_eq_right e,gone]
  cases g.rows.find? ok <;> rfl

#print axioms checked
#print axioms found
end Device
end Gauge
end Reopen
end Exit
end PortChart

