import PortChartPositions
import PortPivotSeries

/-! Logical names of a physical chart. The Valid predicate with constant cost records only the labelled basis and all column equations. No dual optimality is inferred from this projection. -/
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

def initial (B : List Nat) : Labels := fun i=>⟨decide (i∈B),i⟩

structure Image (A : Mat F) (rs E : List Nat) (n : Nat) (M : Mat F) (S : Labels)
    (Q : Table Nat F) : Prop where
  valid : Valid A rs E (fun _=>(0:Nat)) Q
  nd : E.Nodup
  injective : ∀ i j, S i=S j → i=j
  room : ∀ i∈E, (S i).slot<n
  row : ∀ i∈Q.B, (S i).row=true
  col : ∀ j∈Q.N, (S j).row=false
  data : ∀ i∈Q.B, ∀ j∈Q.N, M (S i).slot (S j).slot=Q.M i j
  visible : ∀ a b, M a b≠0 → (∃ i∈Q.B, (S i).slot=a) ∧ (∃ j∈Q.N, (S j).slot=b)

theorem Image.initialized [LE P] {price : Nat → P} (v : Valid A rs E price Q)
    (nd : E.Nodup) (room : ∀ i∈E, i<n) : Image A rs E n Q.M (initial Q.B) Q := by
  refine ⟨⟨v.part,v.basis,v.rep,v.panel,fun _ _ _=>Nat.le_refl _⟩,nd,
    fun i j h=>congrArg Position.slot h,room,?_,?_,fun _ _ _ _=>rfl,?_⟩
  · intro i hi
    simp [initial,hi]
  · intro j hj
    have no : j∉Q.B := fun p=>(List.nodup_append.mp (v.part.nodup_iff.mp nd)).2.2 _ p _ hj rfl
    simp [initial,no]
  · intro i j h
    have p := v.panel _ _ h
    exact ⟨⟨i,p.1,rfl⟩,⟨j,p.2,rfl⟩⟩

theorem Image.split (h : Image A rs E n M S Q) : Q.B.Nodup ∧ Q.N.Nodup := by
  have g := List.nodup_append.mp (h.valid.part.nodup_iff.mp h.nd)
  exact ⟨g.1,g.2.1⟩

theorem Image.row_iff (h : Image A rs E n M S Q) (m : i∈E) :
    (S i).row=true ↔ i∈Q.B := by
  refine ⟨?_,h.row i⟩
  intro e
  rcases List.mem_append.mp (h.valid.part.mem_iff.mp m) with p|p
  · exact p
  · rw [h.col i p] at e; contradiction

theorem Image.rowNe (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.B) (ne : i≠j) :
    (S i).slot≠(S j).slot := by
  intro e
  apply ne
  apply h.injective
  have l := h.row i p
  have r := h.row j q
  exact Position.mk.injEq _ _ _ _ |>.mpr ⟨l.trans r.symm,e⟩

theorem Image.colNe (h : Image A rs E n M S Q) (p : i∈Q.N) (q : j∈Q.N) (ne : i≠j) :
    (S i).slot≠(S j).slot := by
  intro e
  apply ne
  apply h.injective
  have l := h.col i p
  have r := h.col j q
  exact Position.mk.injEq _ _ _ _ |>.mpr ⟨l.trans r.symm,e⟩

theorem Image.offRow (h : Image A rs E n M S Q) (p : i∈Q.B) (q : k∈Q.B) (ne : k≠i) :
    switchAll S (S i).slot b k=S k := by
  simp [switchAll,Position.switch,h.row _ q,h.rowNe q p ne]

theorem Image.offCol (h : Image A rs E n M S Q) (p : j∈Q.N) (q : l∈Q.N) (ne : l≠j) :
    switchAll S a (S j).slot l=S l := by
  simp [switchAll,Position.switch,h.col _ q,h.colNe q p ne]

theorem Image.inRow (h : Image A rs E n M S Q) (p : j∈Q.N) (a : Nat) :
    switchAll S a (S j).slot j=⟨true,a⟩ := by
  simp [switchAll,Position.switch,h.col _ p]

theorem Image.inCol (h : Image A rs E n M S Q) (p : i∈Q.B) (b : Nat) :
    switchAll S (S i).slot b i=⟨false,b⟩ := by
  simp [switchAll,Position.switch,h.row _ p]

theorem Image.afterRow (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.N)
    (r : k∈(pivot Q i j).B) : (switchAll S (S i).slot (S j).slot k).row=true := by
  rcases List.mem_cons.mp r with e|e
  · rw [e,h.inRow q]
  · obtain ⟨ne,v⟩ := h.split.1.mem_erase_iff.mp e
    rw [h.offRow p v ne,h.row _ v]

theorem Image.afterCol (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.N)
    (r : l∈(pivot Q i j).N) : (switchAll S (S i).slot (S j).slot l).row=false := by
  rcases List.mem_cons.mp r with e|e
  · rw [e,h.inCol p]
  · obtain ⟨ne,v⟩ := h.split.2.mem_erase_iff.mp e
    rw [h.offCol q v ne,h.col _ v]

theorem Image.afterRoom (h : Image A rs E n M S Q) (da : a<n) (db : b<n)
    (p : k∈E) : (switchAll S a b k).slot<n := by
  have f := h.room _ p
  unfold switchAll Position.switch
  split <;> split <;> first | exact da | exact db | exact f

theorem Image.afterInj (h : Image A rs E n M S Q) (a b i j : Nat)
    (e : switchAll S a b i=switchAll S a b j) : i=j := by
  have g := congrArg (fun p=>Position.switch p a b) e
  simp only [switchAll,Position.involutive] at g
  exact h.injective i j g

end Logical
end PortChart
