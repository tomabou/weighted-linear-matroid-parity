import PortChartAmbientGrid

/-! Lift a physical pivot path through its fixed-slot switches.
The order is arbitrary, subject to the actual nonzero checks and to
the two projection permutations. No nonlive coefficient is read. -/
namespace PortChart.SlotReplay
open Lean.Grind ParityCode ParityBridge ParityInsertAug ParityPeelMixed ParityBud
  ParityNonzero PortChart.Logical PortSlotBijection
open PortPivotSeries (ambient Legal)
open StencilClipSpec (agrees)
open StencilPivotQueue (Pairs)
open FiveStore (Mat)
open ParityInit (Table Valid)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M A : Mat F} {R C X Y B N E : List Nat}
  {S : Labels} {xs : Pairs} {n i j : Nat} {Q : Table Nat F}

theorem placed (hx : xs.map Prod.fst⊆R) (hy : xs.map Prod.snd⊆C)
    (beginning : ((S i).row=true ∧ slot S i∈R) ∨ ((S i).row=false ∧ slot S i∈C)) :
    ((travel S xs i).row=true ∧ slot (travel S xs) i∈R) ∨
      ((travel S xs i).row=false ∧ slot (travel S xs) i∈C) := by
  induction xs generalizing S with
  | nil => exact beginning
  | cons p ps ih =>
    obtain ⟨a,b⟩:=p
    have ar : a∈R := hx List.mem_cons_self
    have bc : b∈C := hy List.mem_cons_self
    rw [travel]
    apply ih (fun _ m=>hx (List.mem_cons_of_mem _ m))
      (fun _ m=>hy (List.mem_cons_of_mem _ m))
    rcases beginning with ⟨e,here⟩|⟨e,here⟩
    · by_cases first : (S i).slot=a
      · right;simp [slot,switchAll,Position.switch,e,first,bc]
      have same : switchAll S a b i=S i := by simp [switchAll,Position.switch,e,first]
      exact .inl ⟨by rw [same,e],by unfold slot;rw [same];exact here⟩
    by_cases sec : (S i).slot=b
    · left;simp [slot,switchAll,Position.switch,e,sec,ar]
    have same : switchAll S a b i=S i := by simp [switchAll,Position.switch,e,sec]
    exact .inr ⟨by rw [same,e],by unfold slot;rw [same];exact here⟩

variable (p : Ready n S M A R C)
include p

theorem Ready.same : agrees M (panel S M R C) (R.map (slot S)) (C.map (slot S)) :=
  fun _ hi _ hj=>(ite_eq_left ⟨hi,hj⟩).symm

theorem Ready.test {f : Nat→Nat} (r : X⊆R) (c : Y⊆C) (pair : Only A X Y f) :
    ∃g,Only M (X.map (slot S)) (Y.map (slot S)) g := by
  have h : Only (chart A R C).M X Y f :=
    ParityAugment.transfer (fun _ hi _ hj=>(ite_eq_left ⟨r hi,c hj⟩).symm) pair
  obtain ⟨g,one⟩:=PortSlotBijection.transport p.safe p.image r c h
  refine ⟨g,ParityAugment.transfer ?_ one⟩
  intro i mi j mj
  apply Eq.symm
  exact p.same i (List.map_subset _ r mi) j (List.map_subset _ c mj)

theorem Ready.replay (cut : PortSlotExchange.Cut (chart A R C) X Y)
    (rp : (xs.map Prod.fst).Perm (X.map (slot S)))
    (cp : (xs.map Prod.snd).Perm (Y.map (slot S))) (good : Legal n M xs) :
    ∃Q', Valid (column R A) R (R++C) (fun _=>(0:Nat)) Q' ∧
      (∀i,i∈Q'.B ↔ (i∈R ∧ i∉X) ∨ i∈Y) ∧
      agrees Q'.M (view (travel S xs) (ambient M xs)) Q'.B Q'.N ∧
      Disjoint (travel S xs) ∧ ∀i∈R++C,slot (travel S xs) i<n := by
  have row : X⊆R := cut.2.2.1
  have col : Y⊆C := cut.2.2.2
  have rx : xs.map Prod.fst⊆R.map (slot S) := fun _ m=>List.map_subset _ row (rp.subset m)
  have cy : xs.map Prod.snd⊆C.map (slot S) := fun _ m=>List.map_subset _ col (cp.subset m)
  obtain ⟨ok,ext⟩:=ambientSame p.same rx cy good
  obtain ⟨Q',path,im⟩:=p.image.traverse ok
  refine ⟨Q',im.valid,cut.exact p.image p.safe im rp cp,?_,travel_safe p.safe p.image path,im.room⟩
  have moved (i : Nat) (live : i∈R++C) :
      ((travel S xs i).row=true ∧ slot (travel S xs) i∈R.map (slot S)) ∨
      ((travel S xs i).row=false ∧ slot (travel S xs) i∈C.map (slot S)) := by
    apply placed rx cy
    rcases List.mem_append.mp live with r|c
    · exact .inl ⟨p.row i r,List.mem_map_of_mem r⟩
    exact .inr ⟨p.col i c,List.mem_map_of_mem c⟩
  intro i hi j hj
  have r := moved i (im.valid.part.mem_iff.mpr (List.mem_append_left _ hi))
  have c := moved j (im.valid.part.mem_iff.mpr (List.mem_append_right _ hj))
  rw [im.row i hi] at r
  rw [im.col j hj] at c
  exact (im.data _ hi _ hj).symm.trans (ext _
    (r.resolve_right (fun e=>Bool.false_ne_true e.1.symm)).2 _
    (c.resolve_left (fun e=>Bool.false_ne_true e.1)).2).symm

#print axioms placed
#print axioms Ready.same
#print axioms Ready.test
#print axioms Ready.replay
end PortChart.SlotReplay
