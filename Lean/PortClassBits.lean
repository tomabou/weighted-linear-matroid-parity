import PortClassLaunch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The initial role of *every* slot is recoverable from its two
resident side codes. Padding slots also yield idle. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

open PortRoster (initial)
open PortLaunch (Sorted current)
open TensorBlocks (Table)
open PortPivot PortController SinglePortStart PortEvent ParityGrowth ParityDefect
open ParityPriceDigits (count)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t : Table} {D : Job F P}

def roleBits (r : Roster) (i : Nat) : Nat :=
  if (decide ((r (2*(i/2))).code=1)) ^^ (decide ((r (2*(i/2)+1)).code=1)) then 1 else 2

theorem rosterBit (R C : List Nat) (i : Nat) :
    decide ((initial R C i).code=1) = decide (i∈R) := by
  by_cases a : i∈R <;> by_cases b : i∈C <;> simp [PortRoster.initial,a,b,Slot.code]

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem completePair (D : Job F P) (m : j<grand D.u) :
    ParityCode.pair j∈ordinary D.u ++ units D.u := by
  by_cases h : j < count D.u
  · apply List.mem_append_left
    change ParityCode.pair j ∈ ParityCollision.lines D.u
    rw [ParityPriceDigits.listed]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩
  exact List.mem_append_right _ (memberLaunch D.u D.even h m)

omit [DecidableEq P] in
theorem sourceImplies (D : Job F P) (i : Nat) (yes : source (PortLaunch.B D) (i/2)=true) :
    (current D).role i=.plus := by
  have m : i/2 < grand D.u := by
    by_cases h : i/2<grand D.u
    · exact h
    have non (j : Nat) (hj : 2*(i/2)≤j) : j∉PortLaunch.B D := by
      intro b
      have l := List.mem_range.mp ((PortLaunch.partition D).mem_iff.mpr (List.mem_append_left _ b))
      have := totalColumns D.u D.even
      omega
    simp [source,single,ParityCode.pair,non _ (Nat.le_refl _),non _ (Nat.le_succ _)] at yes
  have hit : 2*(i/2) ∈ residual D.u D.d := by
    rw [←singles D.even D.offer]
    exact List.mem_map.mpr ⟨ParityCode.pair (i/2),List.mem_filter.mpr ⟨completePair D m,yes⟩,rfl⟩
  have on : (residual D.u D.d).any (fun k => k/2 == i/2) = true :=
    List.any_eq_true.mpr ⟨_,hit,beq_iff_eq.mpr (by omega)⟩
  simp only [PortLaunch.current,cutFreeSearch,on,↓reduceIte]

theorem initialBits (h : Sorted t D x) (i : Nat) (_small : i<4*D.u.n) :
    encode h.sample.shot.task i =
      roleBits (initial (phase2 D.u D.d).B (phase2 D.u D.d).N) i := by
  have e : h.sample.shot.task.g.role = (current D).role := PortLaunch.roleRead h.fresh.signed
  rw [encode,e,roleBits,rosterBit,rosterBit]
  change _ = if source (PortLaunch.B D) (i/2) then 1 else 2
  by_cases m : (current D).role i=.plus
  · rw [if_pos m,if_pos (PortLaunch.index D m).2]
  have ed : (current D).role i=.idle := by
    simp only [PortLaunch.current,cutFreeSearch] at m ⊢
    split <;> simp_all
  rw [if_neg m,if_pos ed,if_neg (fun a=>m (sourceImplies D i a))]

#print axioms rosterBit
#print axioms completePair
#print axioms sourceImplies
#print axioms initialBits
end PortClass
