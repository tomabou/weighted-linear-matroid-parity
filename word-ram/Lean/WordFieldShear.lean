import WordField
/-! Exact single-target physical projection under arbitrary live renaming.
Each visit to a sweep (even an unchanged zero target) can issue the
descriptor computed from metadata only. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
open StencilGraft (op)
variable {col : Bool}

def rename (name : Nat→Nat) (e : Cue) : Cue :=
  ⟨e.column,name e.donor,name e.stem,name e.target⟩

theorem graft (h : Model s name top S)
    (hd : live s d) (hi : live s i) (hr : live s r)
    (nz : (if col then s.desk.shelf.M r d else s.desk.shelf.M d r)≠0)
    (free : PortOwnership.Free (owns s.desk s.mark) d) (req : owns s.desk s.mark i d)
    (b : Nat) :
    ∃ T,Counted b S T [op F col (name d) (name r) [name i]] 0 2 ∧
      Owned T (Rules s name) ∧
      eval T=dense (eval S) (op F col (name d) (name r) [name i]) := by
  have claim : PortOwnership.Claims (owns s.desk s.mark) d [i] := by
    intro j m
    rw [List.mem_singleton.mp m];exact req
  have all : ∀j∈[i], live s j := by
    intro j m
    rw [List.mem_singleton.mp m];exact hi
  rw [h.eq _ hr _ hd,h.eq _ hd _ hr] at nz
  have uniq : PortOwnership.Single (owns s.desk s.mark) := owns.unique
  obtain ⟨T,tk,own,_⟩ := h.own.graft (uniq.lift h.inj) (free.lift hd h.inj)
    (claim.lift hd all) nz
  rw [List.map_singleton] at tk
  let y := FiveStoreBudget.rotate b T
  have tr : tick b S (op F col (name d) (name r) [name i])=some (y.1,y.2) := by
    rw [FiveStoreBudget.tick,tk,Option.map_some]
    cases col <;> rfl
  refine ⟨y.1,⟨⟨y.2,?_⟩,?_,?_,?_⟩,own.rotate b,(tick_spec tr).1⟩
  · rw [FiveStoreBudget.run,tr,Option.bind_some,FiveStoreBudget.run,Option.map_some]
    exact rfl
  all_goals cases col <;> first | exact Nat.le_refl _ | rfl

theorem blankShear (h : Blank S top) (hi : i<top)
    (upd : eval T=dense (eval S) (op F col d r [i])) : Blank T top := by
  intro l k off
  rw [upd]
  cases col <;> simp only [op,dense,Bool.false_eq_true,ite_false,ite_true,
    FiveStore.colCoeff,FiveStore.rowCoeff,List.mem_singleton,h l k off]
  · rcases off with m|m
    · rw [ite_eq_right (show l≠i by omega)];grind
    rw [h _ k (.inr m)];grind
  rcases off with m|m
  · rw [h l _ (.inl m)];grind
  rw [ite_eq_right (show k≠i by omega)];grind

theorem pullShear (h : Model s name top S)
    (hd : live s d) (hi : live s i) (hr : live s r)
    (upd : eval T=dense (eval S) (op F col (name d) (name r) [name i])) :
    ∀ l,live s l→∀ k,live s k→
    dense s.desk.shelf.M (op F col d r [i]) l k=eval T (name l) (name k) := by
  intro l ml k mk
  have eq (j : Nat) (m : live s j) : name j=name i ↔ j=i :=
    ⟨h.inj _ _ m hi,congrArg name⟩
  rw [upd]
  cases col <;> simp only [op,dense,Bool.false_eq_true,ite_false,ite_true,
    FiveStore.colCoeff,FiveStore.rowCoeff,List.mem_singleton,eq l ml,eq k mk,
    h.eq _ ml _ mk,h.eq _ ml _ hr,h.eq _ hd _ hr,h.eq _ hd _ mk,
    h.eq _ hr _ mk,h.eq _ hr _ hd,h.eq _ ml _ hd]

#print axioms graft
#print axioms pullShear
end WordField
