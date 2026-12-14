import PortChartGaugeSpineLive

/-! Deterministic first-tight search. Test a candidate with one correctly oriented chart entry and two depth reads, not a full separating-cut sum per entry. The depths are fixed throughout the entire sweep. -/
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

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

abbrev Depth (P : Type) := Nat→Lex P

def depths (w : Books P) : Depth P := depth w.sets w.q w.cs

variable [DecidableEq P]

def candidate (h : Depth P) (w : Books P) (g : Tray F) (k r : Nat) :=
  w.sets k r && decide (w.p (tip w k)+h (tip w k)+(w.p r-h r)=0) &&
    decide (get g w k (tip w k) r≠0)

def pick (h : Depth P) (w : Books P) (todo : List Nat) : Pick F :=
  fun g k=>if k∈todo then g.axes.find? (candidate h w g k) else none

def first (w : Books P) (todo : List Nat) : Pick F := pick (depths w) w todo

variable {h₀ : Depth P} {todo : List Nat}
variable (v : Vault sc u g w) (m : k∈w.cs)
include v m

omit [DecidableEq P] in
theorem deeper (ir : w.sets k r=true) :
    sep w.sets w.q w.cs (tip w k) r=depths w r - depths w (tip w k) := by
  apply ParityShieldPort.diff
  intro l n a
  by_cases same : k=l
  · exact same ▸ ir
  obtain ⟨off,inside⟩ := exclusive v m
  rcases v.top.lam _ m _ n with sub|sub|apart
  · exact sub _ ir
  · have z := sub _ ((shared v m n same).trans a)
    exact False.elim (Bool.false_ne_true (off.symm.trans z))
  exact False.elim (Bool.false_ne_true ((apart _ inside).symm.trans a))

theorem recognize (cache : ∀i∈g.axes,h₀ i=depths w i) :
    candidate h₀ w g k r=true ↔ Pivot g w k r := by
  have key := v.scope k m _ (exclusive v m).2
  simp only [candidate,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨inside,eq⟩,hit⟩
    refine ⟨m,inside,?_,?_⟩
    · rw [get] at hit
      split at hit
      · exact .inl hit
      exact .inr hit
    rw [cache _ key,cache _ (v.scope _ m _ inside)] at eq
    rw [deeper v m inside]
    grind only
  intro p
  refine ⟨⟨p.inside,?_⟩,pivotNonzero v p⟩
  have eq := p.tight
  rw [deeper v m p.inside] at eq
  rw [cache _ key,cache _ (v.scope _ m _ p.inside)]
  grind only

theorem selected (cache : ∀i∈g.axes,h₀ i=depths w i) (need : k∈todo)
    (exist : ∃r,Pivot g w k r) :
    ∃ r, pick h₀ w todo g k=some r ∧ Pivot g w k r ∧
      visit w (pick h₀ w todo) g k=clear g w k r := by
  cases e : pick h₀ w todo g k with
  | none =>
    rw [pick,ite_eq_left need] at e
    obtain ⟨r,h⟩ := exist
    exact False.elim ((List.find?_eq_none.mp e r (v.scope _ m _ h.inside))
      ((recognize v m cache).mpr h))
  | some r =>
    have a := e
    rw [pick,ite_eq_left need] at a
    have p := (recognize v m cache).mp (List.find?_some a)
    exact ⟨r,rfl,p,by simp only [visit,e,ite_eq_left (test.mpr p)]⟩

omit v m [LE P] [DecidableLE P] in
theorem untouched (no : k∉todo) :
    visit w (pick h₀ w todo) g k=g := by
  simp only [visit,pick,ite_eq_right no]


omit v m in
theorem selectedNew [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {h : Harvest F P} {ks : List Nat}
    (ok : h.Sound sc u s w) (mk : k∈h.board.new)
    (reach : Reached (reserve h.board) (first (reserve h.board) h.board.new)
      (rack h.board) g ks)
    (nz : price h.board.signed ((h.board.R++h.board.Z).filter (h.board.zones k))≠0) :
    let v := reserve h.board
    let f := first v h.board.new
    ∃ r, f g k=some r ∧ Pivot g v k r ∧ visit v f g k=clear g v k r := by
  have exist := reachedContact ok reach mk nz
  obtain ⟨pre,_,rfl⟩ := reach
  have now := (tour ok.vault (first (reserve h.board) h.board.new) pre).vault
  exact selected now (List.mem_reverse.mpr (List.mem_append_right _ mk))
    (fun _ _=>rfl) mk exist

#print axioms deeper
#print axioms recognize
#print axioms selected
#print axioms selectedNew
end Spine
end Gauge
end Reopen
end Exit
end PortChart

