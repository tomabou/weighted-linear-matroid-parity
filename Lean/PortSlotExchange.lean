import PortSlotBijection

/-!
For distinct raw row and column projections, replay changes exactly the
indicated logical membership bits, regardless of the order returned by
the matching solver. This derives the new basis, not just its rank.
-/
namespace PortSlotExchange
open Lean.Grind PortChart PortChart.Logical
open PortSlotBijection (slot Disjoint)
open FiveStore (Mat)
open ParityInit (Table)
open StencilPivotQueue (Pairs)

variable {S : Labels} {i j n : Nat} {R C E rs : List Nat} {xs : Pairs}

theorem side (S : Labels) (i : Nat)
    (p : (xs.map Prod.fst).Nodup) (q : (xs.map Prod.snd).Nodup) :
    (travel S xs i).row=true ↔
      ((S i).row=true ∧ slot S i∉xs.map Prod.fst) ∨
      ((S i).row=false ∧ slot S i∈xs.map Prod.snd) := by
  induction xs generalizing S with
  | nil => simp [travel]
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨na,pa⟩ := List.nodup_cons.mp p
    obtain ⟨nb,pb⟩ := List.nodup_cons.mp q
    change a∉xs.map Prod.fst at na
    change b∉xs.map Prod.snd at nb
    rw [travel,ih _ pa pb]
    cases h : (S i).row
    · by_cases s : (S i).slot=b <;>
        simp [switchAll,Position.switch,slot,h,s,na]
    by_cases s : (S i).slot=a <;>
      simp [switchAll,Position.switch,slot,h,s,nb]

variable {F : Type} [Field F] {A M M' : Mat F} {Q Q' : Table Nat F}

def Cut (Q : Table Nat F) (R C : List Nat) :=
  R.Nodup ∧ C.Nodup ∧ R⊆Q.B ∧ C⊆Q.N

theorem Cut.distinct (h : Cut Q R C) (im : Image A rs E n M S Q) :
    (R++C).Nodup ∧ R++C⊆E := by
  refine ⟨List.nodup_append.mpr ⟨h.1,h.2.1,?_⟩,?_⟩
  · intro i hi j hj
    exact im.separate (h.2.2.1 hi) (h.2.2.2 hj)
  intro i hi
  apply im.valid.part.mem_iff.mpr
  exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun z=>h.2.2.1 z) (fun z=>h.2.2.2 z))

theorem Cut.live (h : Cut Q R C) (im : Image A rs E n M S Q) (safe : Disjoint S) :
    (R.map (slot S)++C.map (slot S)).Nodup ∧
      R.map (slot S)++C.map (slot S)⊆List.range n := by
  obtain ⟨d,e⟩ := h.distinct im
  refine ⟨PortSlotBijection.mapped safe d,?_⟩
  rw [←List.map_append]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact List.mem_range.mpr (im.room _ (e hj))

theorem Cut.exact (h : Cut Q R C) (im : Image A rs E n M S Q) (safe : Disjoint S)
    (post : Image A rs E n M' (travel S xs) Q')
    (rp : (xs.map Prod.fst).Perm (R.map (slot S)))
    (cp : (xs.map Prod.snd).Perm (C.map (slot S))) (i : Nat) :
    i∈Q'.B ↔ (i∈Q.B ∧ i∉R) ∨ i∈C := by
  obtain ⟨dR,dC,_⟩ := List.nodup_append.mp (h.live im safe).1
  by_cases g : i∈E
  · rw [←post.row_iff g,side _ _ (rp.nodup_iff.mpr dR) (cp.nodup_iff.mpr dC),
      im.row_iff g,rp.mem_iff,cp.mem_iff,PortSlotBijection.mem safe,PortSlotBijection.mem safe]
    exact or_congr Iff.rfl ⟨And.right, fun hi => ⟨im.col _ (h.2.2.2 hi),hi⟩⟩
  have old : i∉Q.B := fun z => g (im.valid.part.mem_iff.mpr (List.mem_append_left _ z))
  have new : i∉Q'.B := fun z => g (post.valid.part.mem_iff.mpr (List.mem_append_left _ z))
  have no : i∉C :=
    fun z => g (im.valid.part.mem_iff.mpr (List.mem_append_right _ (h.2.2.2 z)))
  simp [old,new,no]

#print axioms side
#print axioms Cut.live
#print axioms Cut.exact
end PortSlotExchange
