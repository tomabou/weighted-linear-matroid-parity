import PortChartGaugeChild

/-! Executable dictionary recording in a single child-first fold. Only one visibility flag per axis is required; intermediate labels do not search a set of all descendants. -/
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

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}

abbrev MapBook := Nat→List Nat

structure Log (F : Type) where
  tray : Tray F
  table : MapBook
  visible : Nat→Bool

def initialLog (g : Tray F) (routes : MapBook) : Log F := ⟨g,routes,fun _=>true⟩

def port (w : Books P) (a : Log F) (k r i : Nat) : Bool :=
  w.sets k i && decide (i≠tip w k) && decide (i≠r) && a.visible i

def listAt (w : Books P) (pick : Pick F) (a : Log F) (k : Nat) : List Nat :=
  match pick a.tray k with
  | some r => a.tray.axes.filter (port w a k r)
  | none => a.table k

def marker (xs : List Nat) : Nat→Bool :=
  xs.foldl (fun f i j=>if j=i then true else f j) (fun _=>false)

theorem marked (i : Nat) : marker X i=true ↔ i∈X := by
  suffices ∀f : Nat→Bool, X.foldl (fun f i j=>if j=i then true else f j) f i=true ↔
      i∈X ∨ f i=true by
    simp only [marker,this,Bool.false_eq_true,or_false]
  induction X with
  | nil => intro;simp
  | cons j xs ih =>
    intro f
    rw [List.foldl_cons,ih,List.mem_cons]
    by_cases e : i=j <;> simp only [e,↓reduceIte] <;> grind only

variable [DecidableEq P]

def record (w : Books P) (pick : Pick F) (a : Log F) (k : Nat) : Log F :=
  let xs := listAt w pick a k
  let mark := marker xs
  ⟨visit w pick a.tray k,
   (fun j=>if j=k then xs else a.table j),
   (fun i=>if w.sets k i then mark i else a.visible i)⟩

def write (w : Books P) (pick : Pick F) (a : Log F) (xs : List Nat) :=
  xs.foldl (record w pick) a

def archive (w : Books P) (pick : Pick F) (g : Tray F) (routes : MapBook) :=
  write w pick (initialLog g routes) w.cs.reverse

variable {a₀ : Log F} {f : Pick F} {xs ys : List Nat}

omit [LE P] [DecidableLE P] in
theorem appended (w : Books P) (f : Pick F) (a : Log F) (xs ys : List Nat) :
    write w f a (xs++ys)=write w f (write w f a xs) ys := List.foldl_append

omit [LE P] [DecidableLE P] in
theorem trayRead (w : Books P) (f : Pick F) (a : Log F) (xs : List Nat) :
    (write w f a xs).tray=traverse w f a.tray xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons k xs ih => exact ih (record w f a k)

omit [LE P] [DecidableLE P] in
theorem retained (w : Books P) (f : Pick F) (a : Log F) (away : k∉xs) :
    (write w f a xs).table k=a.table k := by
  induction xs generalizing a with
  | nil => rfl
  | cons l xs ih =>
    have ne : k≠l := fun e=>away (List.mem_cons.mpr (.inl e))
    have no : k∉xs := fun m=>away (List.mem_cons_of_mem _ m)
    exact (ih (record w f a l) no).trans (ite_eq_right ne)

omit [LE P] [DecidableLE P] in
theorem allOld (w : Books P) (f : Pick F) (a : Log F) (off : ∀g,f g k=none) :
    (write w f a xs).table k=a.table k := by
  induction xs generalizing a with
  | nil => rfl
  | cons l xs ih =>
    change (write w f (record w f a l) xs).table k=_
    rw [ih]
    by_cases e : k=l
    · subst l;simp only [record,listAt,off,↓reduceIte]
    exact ite_eq_right e

#print axioms marked
#print axioms trayRead
#print axioms retained
#print axioms allOld
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

