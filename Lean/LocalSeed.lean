import LocalReserveValid
/-! Derive fresh-gate geometry and all old-mask ordering conditions
from whole direct-unit selection and local coverage. -/
namespace LocalReserve
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory
  RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth LocalMarks LocalDiscover
  LocalPick LocalGrowth LocalProgram LocalUnits

variable {F P : Type} {s : State F P} {H J i j k x : Nat} {U : Nat → Bool} {up : Bool}
  {rs : List Nat} {d : Scores}

theorem projectedInside (l : Limbs s.w H (children s.w H)) (b : Block s.w H U)
    (h : mask s H U up x = true) : s.w.S H (project s H x) = true := by
  unfold mask at h
  split at h
  · rename_i e; rw [e,projectRow]; exact (sides l.root).1
  split at h
  · rename_i e; rw [e,projectCol]; exact (sides l.root).1
  exact b.inside _ h

theorem projectedFixed (l : Limbs s.w H (children s.w H)) (b : Block s.w H U)
    (hk : k ∈ children s.w H) (h : s.w.S k (project s H x) = true) :
    mask s H U up x = U (bud s.w k) := by
  have no := (noSlots l hk h).1
  have r : x ≠ row s := by rintro rfl; exact no (projectRow _ _)
  have c : x ≠ col s := by rintro rfl; exact no (projectCol _ _)
  rw [mask,ite_eq_right r,ite_eq_right c]
  exact b.fixed _ hk _ h

variable [IntModule P] [DecidableEq P]

theorem rowName : R (reserve s H U up) (key s) = row s :=
  congrArg Prod.fst (show wires s (key s) = (row s,col s) from ite_eq_left rfl)
theorem colName : C (reserve s H U up) (key s) = col s :=
  congrArg Prod.snd (show wires s (key s) = (row s,col s) from ite_eq_left rfl)

theorem belowParent (l : Limbs s.w H (children s.w H)) (b : Block s.w H U) :
    Below (reserve s H U up).w.S (key s) H := by
  intro x h
  rw [fresh] at h
  exact (existing (s.keys l.root) (.inl l.root)).trans (projectedInside l b h)

theorem orderedSeed (l : Limbs s.w H (children s.w H)) (b : Block s.w H U)
    (coh : Coherent s.w s.cs) (a : Known s H) (m : j ∈ s.cs) :
    Below (cuts s H U up) (key s) j ∨ Below (cuts s H U up) j (key s) ∨
      ∀ x, cuts s H U up (key s) x = true → cuts s H U up j x = false := by
  have use (x) : cuts s H U up (key s) x = mask s H U up x := ite_eq_left rfl
  by_cases v : keep s j
  · by_cases high : Below s.w.S H j
    · left
      intro x h
      rw [use] at h
      exact (existing m v).trans (high _ (projectedInside l b h))
    rcases coh.lam j m H (s.keys l.root) with low|hi|apart
    · have ne : j ≠ H := by rintro rfl; exact high (fun _ h => h)
      have live : j ∈ s.w.keys := v.elim id (fun nz => a _ m nz ne low)
      obtain ⟨k,hk,p⟩ := l.shadow _ live ne low
      have uniform (x) (h : cuts s H U up j x = true) :
          cuts s H U up (key s) x = U (bud s.w k) := by
        rw [existing m v] at h
        rw [use]
        exact projectedFixed l b hk (p _ h)
      cases value : U (bud s.w k)
      · right; right
        intro x h
        cases eq : cuts s H U up j x
        · rfl
        exact False.elim (Bool.false_ne_true (value.symm.trans ((uniform _ eq).symm.trans h)))
      exact .inr (.inl (fun x h => (uniform _ h).trans value))
    · exact False.elim (high hi)
    right; right
    intro x h
    rw [use] at h
    rw [existing m v]
    cases eq : s.w.S j (project s H x)
    · rfl
    exact False.elim (Bool.false_ne_true ((apart _ eq).symm.trans (projectedInside l b h)))
  exact .inr (.inr (fun _ _ => erased m v))

theorem seed (l : Limbs s.w H (children s.w H)) (b : Block s.w H U)
    (coh : Coherent s.w s.cs) (a : Known s H) : Seed (reserve s H U up) (key s) := by
  refine ⟨unused s,?_,?_,?_,?_,?_,?_,fun _ m => orderedSeed l b coh a m⟩
  · rw [rowName,panel]; exact rowFree s
  · rw [colName,panel]; exact colFree s
  · rw [rowName,colName,fresh,fresh,maskRow,maskCol]
    cases up <;> decide
  · intro j m
    change j ∈ s.cs at m
    rw [rowName,colName]
    change cuts s H U up j (row s) = cuts s H U up j (col s)
    by_cases v : keep s j
    · rw [existing m v,existing m v,projectRow,projectCol]
    rw [erased m v,erased m v]
  · intro j m
    change j ∈ s.w.keys at m
    rw [fresh,fresh]
    change mask s H U up (wires s j).1 = mask s H U up (wires s j).2
    rw [oldWire m,maskOld (left m),maskOld (right m)]
    exact LocalUnits.intact l b m (.inl rfl) (.inr rfl)
  intro e m
  change e ∈ s.w.G at m
  rw [fresh,fresh,maskOld (List.mem_append_left _ (ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩)),
    maskOld (List.mem_append_left _ (ParityTight.ends_iff.mpr ⟨_,m,.inr rfl⟩))]
  exact b.whole _ m

variable [Field F] [LE P] [LT P]
theorem protectsQueue (w : Work s rs H d) (b : Block s.w H U) (m : J ∈ rs) :
    Nested (reserve s H U up).w.S (key s) J := by
  have hJ := (w.active.pending J m).1
  have p : Pending (reserve s H U up).w H J :=
    pending (layer w).root hJ (w.first J m)
  have low := belowParent (up:=up) (layer w) b
  rcases p with h|h
  · exact .inl ⟨fun e => unused s (e.symm ▸ s.keys hJ),fun i t => h i (low i t)⟩
  exact .inr (fun i t => h _ (low i t))

#print axioms projectedInside
#print axioms projectedFixed
#print axioms rowName
#print axioms colName
#print axioms belowParent
#print axioms orderedSeed
#print axioms seed
#print axioms protectsQueue

end LocalReserve
