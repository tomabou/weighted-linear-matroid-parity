import PortChartRackStation

/-! A same-slot change of gauge at a paid normal. The pivot edge must be genuinely tight, and its non-tip endpoint must be inside the same cut. Both orientations and nested keys are allowed. -/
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

abbrev Tray := ForestLine.Executable.Shelf

/-- Gate k pays exactly for its pair; r is a second, interior mate of its tip. -/
structure Pivot (g : Tray F) (w : Books P) (k r : Nat) : Prop where
  key : k∈w.cs
  inside : w.sets k r=true
  hit : Touch g.M (tip w k) r
  tight : sep w.sets w.q w.cs (tip w k) r=w.p (tip w k)+w.p r

def op (w : Books P) (k r y : Nat) : ParityProjection.Op Nat :=
  ⟨w.sets k (w.link k).1,tip w k,y,r⟩

def step (g : Tray F) (w : Books P) (k r y : Nat) : Tray F :=
  let e := op w k r y
  {g with M:=perform g.M e,K:=ParityInsertFlow.nextK g.M g.K g.E e}

def support (w : Books P) (k : Nat) (xs : List Nat) :=
  xs.filter (fun y=>!(w.sets k y))

def run (g : Tray F) (w : Books P) (k r : Nat) (xs : List Nat) : Tray F :=
  xs.foldl (fun a y=>step a w k r y) g

/-- Rows and columns are selected by the actual donor's orientation. -/
def clear (g : Tray F) (w : Books P) (k r : Nat) : Tray F :=
  run g w k r (support w k g.axes)

omit [DecidableEq F] in
theorem swap (h : Touch g.M i j) : Touch g.M j i := h.symm

variable (v : Vault sc u g w)
include v

theorem noDiag (i : Nat) : ¬Touch g.M i i := by
  intro bad
  have on := v.grounded.sparse.2 i i (bad.elim id id)
  exact Shelf.noCross v.grounded.sparse on.1 on.2

theorem arrive (m : k∈w.cs) (hit : Touch g.M (tip w k) x) :
    w.sets k x=true ∨ x=bud w k := by
  have b := (v.secure k m).2
  obtain ⟨r,c⟩ := endsOf v m
  have l : (w.link k).1∈g.rows := List.mem_append_right _ r
  have q : (w.link k).2∈g.cols := List.mem_append_right _ c
  by_cases xx : w.sets k x=true
  · exact .inl xx
  right
  have off := Bool.eq_false_iff.mpr xx
  by_cases row : w.sets k (w.link k).1=true
  · rw [tip,ite_eq_left row] at hit
    rw [bud,ite_eq_left row]
    rw [ite_eq_left row] at b
    exact b _ off (hit.resolve_right (fun n=>Shelf.noCross v.grounded.sparse l
      (v.grounded.sparse.2 _ _ n).2))
  rw [tip,ite_eq_right row] at hit
  rw [bud,ite_eq_right row]
  rw [ite_eq_right row] at b
  exact b _ off (hit.resolve_left (fun n=>Shelf.noCross v.grounded.sparse
    (v.grounded.sparse.2 _ _ n).1 q))

theorem separate (m : k∈w.cs) (n : l∈w.cs) : tip w k≠bud w l := by
  by_cases eq : k=l
  · subst l;intro e
    exact Bool.false_ne_true ((exclusive v m).1.symm.trans (e ▸ (exclusive v m).2))
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp v.grounded.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have rm := endsOf v m
  have rn := endsOf v n
  rw [v.layout.1,dr,Books.ds,List.map_map] at rd
  rw [v.layout.2,dc,Books.ds,List.map_map] at cd
  intro e
  unfold tip bud at e
  split at e <;> split at e
  · exact ne _ rm.1 _ rn.2 e
  · exact eq (injection rd m n e)
  · exact eq (injection cd m n e)
  exact ne _ rn.1 _ rm.2 e.symm

theorem noTip (m : k∈w.cs) (n : l∈w.cs) : ¬Touch g.M (tip w k) (tip w l) := by
  by_cases eq : k=l
  · subst l;exact noDiag v _
  intro hit
  have i := (arrive v m hit).resolve_right (separate v n m)
  have j := (arrive v n (swap hit)).resolve_right (separate v m n)
  rcases v.top.lam k m l n with sub|sub|apart
  · have off := sub _ ((shared v n m (Ne.symm eq)).trans i)
    exact Bool.false_ne_true ((exclusive v n).1.symm.trans off)
  · have off := sub _ ((shared v m n eq).trans j)
    exact Bool.false_ne_true ((exclusive v m).1.symm.trans off)
  exact Bool.false_ne_true ((apart _ (exclusive v m).2).symm.trans j)

#print axioms arrive
#print axioms noTip
end Gauge
end Reopen
end Exit
end PortChart

