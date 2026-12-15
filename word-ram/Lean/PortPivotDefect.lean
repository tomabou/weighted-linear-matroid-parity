import PortPivotPair

/-! Exactly two launch singletons disappear. No singleton can be created in an ordinary pair, including the case that the winning pair is a penalty. -/
set_option linter.deprecated false

namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F]
variable {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


open ParityDefect
variable {d : Bid}

omit [DecidableEq F] in
theorem residual_length (o : Offer u d.line d.top d.mate) : (residual u d).length + 2 = u.m := by
  have h : root u d.mate ≠ root u d.top := by have := o.down;unfold root;omega
  have b := (List.mem_erase_of_ne h).mpr (root_mem o.col)
  rw [residual,List.length_erase_of_mem b,List.length_erase_of_mem (root_mem o.row),
    roots,List.length_map,List.length_range]
  have := o.down
  have := o.row
  omega

omit [Field F] [DecidableEq F] in
theorem residual_sub (u : Input F P) (d : Bid) : residual u d ⊆ roots u :=
  fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)

omit [Field F] [DecidableEq F] in
theorem root_high (h : i ∈ roots u) : u.n+u.m ≤ i := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  unfold root;omega

theorem ordinary_member (even : u.m%2=0) (o : Offer u d.line d.top d.mate)
    (h : j < count u) :
    (2*j ∈ (phase2 u d).B ↔ j=d.line) ∧ (2*j+1 ∈ (phase2 u d).B ↔ j=d.line) := by
  have := bounds even
  have e : 2*j ∉ residual u d := fun h => by have := root_high (residual_sub _ _ h);omega
  have f : 2*j+1 ∉ residual u d := fun h => by have := root_high (residual_sub _ _ h);omega
  rw [target_B even o]
  simp only [List.mem_cons,e,f,or_false]
  have := order u d.line
  omega

theorem ordinary_closed (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    (ordinary u).filter (single (phase2 u d).B) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨j,hj,rfl⟩ := ParityPriceDigits.paired u e he
  obtain ⟨x,y⟩ := ordinary_member even o hj
  simp [single,pair,x,y]

theorem launch_member (even : u.m%2=0) (o : Offer u d.line d.top d.mate) (hi : i < u.m) :
    (root u i ∈ (phase2 u d).B ↔ root u i ≠ root u d.mate ∧ root u i ≠ root u d.top) ∧
    root u i + 1 ∉ (phase2 u d).B := by
  obtain ⟨e,f⟩ := low_labels even o.line
  have z : root u i + 1 ∉ roots u := by
    intro h
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    unfold root at eq
    omega
  have h : u.n+u.m ≤ root u i := root_high (root_mem hi)
  rw [target_B even o]
  simp [List.mem_cons,residual,((distinct u).erase _).mem_erase_iff,
    (distinct u).mem_erase_iff,root_mem hi,z]
  omega

theorem singles (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    ((ordinary u ++ units u).filter (single (phase2 u d).B)).map Prod.fst = residual u d := by
  rw [List.filter_append,ordinary_closed even o,List.nil_append,residual,
     ((distinct u).erase _).erase_eq_filter,(distinct u).erase_eq_filter,List.filter_filter,
     ←rootsRows u]
  unfold dr
  rw [List.filter_map]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨f,s⟩ := launch_member even o (List.mem_range.mp hi)
  apply Bool.eq_iff_iff.mpr
  simp [single,f,s]

theorem defect_exact (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    defect (phase2 u d).B (ordinary u ++ units u) + 2 = u.m := by
  have h := residual_length o
  rw [← singles even o,List.length_map] at h
  exact h

omit [Field F] [DecidableEq F] in
theorem initial_defect (even : u.m%2=0) : defect (roots u) (ordinary u ++ units u) = u.m := by
  have no : (ordinary u).filter (single (roots u)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨j,hj,rfl⟩ := ParityPriceDigits.paired u e he
    have := bounds even
    have e : 2*j ∉ roots u := fun h => by have := root_high h;omega
    have f : 2*j+1 ∉ roots u := fun h => by have := root_high h;omega
    simp [single,pair,e,f]
  have all : (units u).filter (single (roots u)) = units u := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have e := root_mem (u:=u) (List.mem_range.mp hi)
    have f : root u i + 1 ∉ roots u := by
      intro h
      obtain ⟨_,_,eq⟩ := List.mem_map.mp h
      unfold root at eq
      omega
    simp [single,e,f]
  rw [defect,List.filter_append,no,all,List.nil_append,units,List.length_map,List.length_range]

end PortPivot

