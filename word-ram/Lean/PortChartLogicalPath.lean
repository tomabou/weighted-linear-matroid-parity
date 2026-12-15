import PortChartImagePivot

/-! One successful fixed-slot stream determines a labelled sequence of exchanges of the original matrix. The optional Tight predicate concerns preservation of prices, not existence of a primal basis. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F]



open ParityInit (Table Valid)
open StencilPivotQueue (Pairs)
open PortPivotSeries (ambient Legal)
open FiveStore (Mat)
variable {S : Labels} {n i j k l a b : Nat} {A M : Mat F} {rs E : List Nat}
variable {Q : Table Nat F} {u : Input F P} {xs : Pairs}

namespace Logical

inductive Path : Labels → Table Nat F → Pairs → Table Nat F → Prop where
  | nil (S : Labels) (Q : Table Nat F) : Path S Q [] Q
  | cons {S : Labels} {xs : Pairs} {i j : Nat} {Q Q' : Table Nat F}
      (p : i∈Q.B) (q : j∈Q.N) (nz : Q.M i j≠0)
      (tail : Path (switchAll S (S i).slot (S j).slot) (pivot Q i j) xs Q') :
      Path S Q (((S i).slot,(S j).slot)::xs) Q'

def Tight (c : Nat → P) : Labels → Table Nat F → Pairs → Prop
  | _,_,[] => True
  | S,Q,(a,b)::xs => ∀ i∈Q.B, ∀ j∈Q.N, (S i).slot=a → (S j).slot=b →
      c i=c j ∧ Tight c (switchAll S a b) (pivot Q i j) xs

theorem Path.prices [LE P] [Std.IsPreorder P] {c : Nat → P} {Q' : Table Nat F}
    (path : Path S Q xs Q') (v : Valid A rs E c Q) (nd : E.Nodup) (tight : Tight c S Q xs) :
    Valid A rs E c Q' := by
  induction path with
  | nil => exact v
  | cons p q nz tail ih =>
    rw [Tight] at tight
    obtain ⟨eq,rest⟩ := tight _ p _ q rfl rfl
    exact ih (valid_pivot v nd nz eq) rest

theorem Image.traverse (h : Image A rs E n M S Q) (g : Legal n M xs) :
    ∃ Q', Path S Q xs Q' ∧ Image A rs E n (ambient M xs) (travel S xs) Q' := by
  induction xs generalizing M S Q with
  | nil => exact ⟨_,.nil S Q,h⟩
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    rw [Legal] at g
    obtain ⟨_,_,nz,l⟩ := g
    obtain ⟨⟨i,p,da⟩,⟨j,q,db⟩⟩ := h.visible a b nz
    subst a b
    rw [h.data i p j q] at nz
    obtain ⟨Q',path,m⟩ := ih (h.advance p q nz) l
    exact ⟨Q',.cons p q nz path,m⟩

theorem Image.stored [DecidableEq F] {s : FiveStore.Store F} (n' : Nat)
    (h : Image A rs E n (FiveStore.eval s) S Q) (g : Legal n (FiveStore.eval s) xs) :
    ∃ Q', Path S Q xs Q' ∧
      Image A rs E n (FiveStore.eval (PortPivotSeries.store n' s xs)) (travel S xs) Q' := by
  rw [PortPivotSeries.agreement n' g]
  exact h.traverse g

def evenLabels (S : Labels) : Labels := fun j=>S (2*j)

theorem evenTravel (S : Labels) (xs : Pairs) :
    travel (evenLabels S) xs=evenLabels (travel S xs) := by
  induction xs generalizing S with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    exact ih (switchAll S a b)

theorem Image.identifies (h : Image A rs E n M S Q) (covered : ∀ j<count u,2*j∈E) :
    Identifies u (evenLabels S) Q.B := fun _ hi=>h.row_iff (covered _ hi)

omit [Field F] in
theorem covered (u : Input F P) (j : Nat) (hj : j<count u) : 2*j∈List.range (span u) := by
  rw [List.mem_range]
  unfold span count Input.n at *
  omega

theorem Image.current (h : Image A rs (List.range (span u)) n M S Q) :
    Identifies u (evenLabels S) Q.B := h.identifies (covered u)

#print axioms Image.stored
#print axioms Path.prices
end Logical
end PortChart
