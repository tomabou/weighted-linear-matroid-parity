import PortChartImage

/-! The physical fixed-slot pivot preserves exact agreement with the labelled pivot, including its two exchanged axes and all fresh zeros outside the active panel. -/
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

theorem Image.separate (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.N) : i≠j := by
  intro e
  have r := h.row i p
  rw [e,h.col _ q] at r
  contradiction

theorem Image.afterData (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.N)
    (v : k∈(pivot Q i j).B) (w : l∈(pivot Q i j).N) :
    FiveGraft.pivot M (S i).slot (S j).slot
      (switchAll S (S i).slot (S j).slot k).slot (switchAll S (S i).slot (S j).slot l).slot
      =(pivot Q i j).M k l := by
  rw [pivot_at v w]
  rcases List.mem_cons.mp v with e|e
  · subst k
    rw [h.inRow q,FiveGraft.pivot,ite_eq_left rfl,exchange,ite_eq_left rfl,ratio,prior,h.data _ p _ q]
    rcases List.mem_cons.mp w with g|g
    · subst l
      rw [h.inCol p,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,Field.div_eq_mul_inv]
      grind
    · obtain ⟨ne,r⟩ := h.split.2.mem_erase_iff.mp g
      rw [h.offCol q r ne,ite_eq_right (h.colNe r q ne),ite_eq_right (Ne.symm (h.separate p r)),h.data _ p _ r]
  · obtain ⟨ne,r⟩ := h.split.1.mem_erase_iff.mp e
    rw [h.offRow p r ne,FiveGraft.pivot,ite_eq_right (h.rowNe r p ne),exchange,ite_eq_right (h.separate r q),
      ratio,prior,prior,h.data _ p _ q,h.data _ r _ q]
    rcases List.mem_cons.mp w with g|g
    · subst l
      rw [h.inCol p,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (Ne.symm ne),ite_eq_left rfl]
      simp only [Field.div_eq_mul_inv]
      grind
    · obtain ⟨ne',s⟩ := h.split.2.mem_erase_iff.mp g
      rw [h.offCol q s ne',ite_eq_right (h.colNe s q ne'),ite_eq_right (Ne.symm (h.separate p s)),ite_eq_right (Ne.symm (h.separate p s)),schur,
        h.data _ r _ s,h.data _ p _ s,h.data _ p _ q,h.data _ r _ q]

theorem physicalRow {r c : Nat} (z : FiveGraft.pivot M a b r c≠0) (ne : r≠a) :
    M r b≠0 ∨ M r c≠0 := by
  by_cases e : M r b=0
  · right
    intro v
    apply z
    rw [FiveGraft.pivot,ite_eq_right ne,e]
    split
    · rw [Field.div_eq_mul_inv];grind
    · rw [schur,v,e];grind
  · exact Or.inl e

theorem physicalCol {r c : Nat} (z : FiveGraft.pivot M a b r c≠0) (ne : c≠b) :
    M a c≠0 ∨ M r c≠0 := by
  by_cases e : M a c=0
  · right
    intro v
    apply z
    rw [FiveGraft.pivot,ite_eq_right ne,e]
    split
    · rw [Field.div_eq_mul_inv];grind
    · rw [schur,v,e,Field.div_eq_mul_inv];grind
  · exact Or.inl e

theorem Image.afterVisible (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.N)
    (z : FiveGraft.pivot M (S i).slot (S j).slot a b≠0) :
    (∃ k∈(pivot Q i j).B, (switchAll S (S i).slot (S j).slot k).slot=a) ∧
    (∃ l∈(pivot Q i j).N, (switchAll S (S i).slot (S j).slot l).slot=b) := by
  constructor
  · by_cases e : a=(S i).slot
    · exact ⟨j,List.mem_cons_self,by rw [h.inRow q];exact e.symm⟩
    have m : ∃ k∈Q.B, (S k).slot=a := by
      rcases physicalRow z e with v|v <;> exact (h.visible _ _ v).1
    obtain ⟨k,v,w⟩ := m
    have ne : k≠i := by intro f;subst k;exact e w.symm
    exact ⟨k,List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr v),by rw [h.offRow p v ne,w]⟩
  · by_cases e : b=(S j).slot
    · exact ⟨i,List.mem_cons_self,by rw [h.inCol p];exact e.symm⟩
    have m : ∃ l∈Q.N, (S l).slot=b := by
      rcases physicalCol z e with v|v <;> exact (h.visible _ _ v).2
    obtain ⟨l,v,w⟩ := m
    have ne : l≠j := by intro f;subst l;exact e w.symm
    exact ⟨l,List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr v),by rw [h.offCol q v ne,w]⟩

theorem Image.advance (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.N) (nz : Q.M i j≠0) :
    Image A rs E n (FiveGraft.pivot M (S i).slot (S j).slot) (switchAll S (S i).slot (S j).slot)
      (pivot Q i j) := by
  have da := h.room _ (h.valid.part.mem_iff.mpr (List.mem_append_left _ p))
  have db := h.room _ (h.valid.part.mem_iff.mpr (List.mem_append_right _ q))
  exact ⟨valid_pivot h.valid h.nd nz rfl,h.nd,h.afterInj _ _,fun _ m=>h.afterRoom da db m,
    fun _ m=>h.afterRow p q m,fun _ m=>h.afterCol p q m,fun _ m _ f=>h.afterData p q m f,
    fun _ _ g=>h.afterVisible p q g⟩

end Logical
end PortChart
