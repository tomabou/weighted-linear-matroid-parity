import PortChartRackVault

/-! Disjoint gate names and real labels after actual reinstallation. A bud is the unmasked endpoint, its tip is the masked endpoint; no orientation choice is supplied. -/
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

def bud (w : Books P) (k : Nat) :=
  if w.sets k (w.link k).1 then (w.link k).2 else (w.link k).1

def tip (w : Books P) (k : Nat) :=
  if w.sets k (w.link k).1 then (w.link k).1 else (w.link k).2

def cabin (w : Books P) (k i : Nat) :=
  w.sets k i || decide (i=bud w k)

def headKey (w : Books P) (i : Nat) := w.cs.find? (fun k=>cabin w k i)

def Top (w : Books P) (k : Nat) :=
  k∈w.cs ∧ ∀ l∈w.cs, Below w.sets k l → l=k

omit [IntModule P] [LE P] [DecidableLE P] in
theorem cabin_iff : cabin w k i=true ↔ w.sets k i=true ∨ i=bud w k := by
  simp only [cabin,Bool.or_eq_true,decide_eq_true_eq]

theorem injection {xs : List Nat} {f : Nat→Nat} (h : (xs.map f).Nodup)
    (mk : k∈xs) (ml : l∈xs) (eq : f k=f l) : k=l := by
  induction xs with
  | nil => contradiction
  | cons d ds ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp mk with rfl|kk <;> rcases List.mem_cons.mp ml with rfl|ll
    · rfl
    · exact False.elim (h.1 (eq.symm ▸ (List.mem_map_of_mem ll : f l∈ds.map f)))
    · exact False.elim (h.1 (eq ▸ (List.mem_map_of_mem kk : f k∈ds.map f)))
    exact ih h.2 kk ll

variable (v : Vault sc u g w)
include v

theorem endsOf (m : k∈w.cs) : (w.link k).1∈g.D ∧ (w.link k).2∈g.E := by
  have l : w.link k∈w.ds := List.mem_map_of_mem m
  rw [v.layout.1,v.layout.2]
  exact ⟨List.mem_map_of_mem l,List.mem_map_of_mem l⟩

theorem budSpare (m : k∈w.cs) : bud w k∈g.D ∨ bud w k∈g.E := by
  have e := endsOf v m
  unfold bud
  split <;> grind

theorem budAxis (m : k∈w.cs) : bud w k∈g.axes := by
  rcases budSpare v m with left|right
  · exact List.mem_append_left _ (List.mem_append_right _ left)
  exact List.mem_append_right _ (List.mem_append_right _ right)

theorem exclusive (m : k∈w.cs) : w.sets k (bud w k)=false ∧ w.sets k (tip w k)=true := by
  have ne := (v.own _ m _ m).mpr rfl
  unfold bud tip
  split <;> grind

theorem shared (m : k∈w.cs) (n : l∈w.cs) (ne : k≠l) :
    w.sets l (bud w k)=w.sets l (tip w k) := by
  have eq : w.sets l (w.link k).1=w.sets l (w.link k).2 :=
    Classical.byContradiction (fun h=>ne ((v.own _ n _ m).mp h).symm)
  unfold bud tip
  split <;> grind

theorem budUnique (m : k∈w.cs) (n : l∈w.cs) (eq : bud w k=bud w l) : k=l := by
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp v.grounded.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have rm := endsOf v m
  have rn := endsOf v n
  rw [v.layout.1,dr,Books.ds,List.map_map] at rd
  rw [v.layout.2,dc,Books.ds,List.map_map] at cd
  unfold bud at eq
  split at eq <;> split at eq
  · exact injection cd m n eq
  · exact False.elim (ne _ rn.1 _ rm.2 eq.symm)
  · exact False.elim (ne _ rm.1 _ rn.2 eq)
  exact injection rd m n eq

theorem budNotReal (m : k∈w.cs) (x : i∈ends (graph u)) : i≠bud w k := by
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp v.grounded.sparse.1
  exact (List.nodup_append.mp nd).2.2 i (v.grounded.part.subset x) _
    (List.mem_append.mpr (budSpare v m))

#print axioms budUnique
#print axioms budNotReal
end Reopen
end Exit
end PortChart

