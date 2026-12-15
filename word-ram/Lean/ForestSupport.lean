import ForestFirst

/-!
Exact ordered row/column slots of the first pivot, with confinement of all
nonzero entries to the declared axes. No restriction to active senders,
real-only submatrices, or one choice of pivot orientation.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityBridge ParityLayout ParityProjection ParityInsert
namespace Border
variable {F : Type} [Field F] {M : Nat → Nat → F} {U : Nat → Bool}
  {r g t d i j : Nat} {B N : List Nat}

theorem rectangular (old : ∀ i j, M i j ≠ 0 → i ∈ B ∧ j ∈ N)
    (nz : create false U U M r g t d i j ≠ 0) :
    i ∈ B++[t] ∧ j ∈ N++[d] := by
  by_cases hi : i = t
  · subst i
    refine ⟨List.mem_append_right _ List.mem_cons_self,?_⟩
    by_cases hj : j = d
    · subst j; exact List.mem_append_right _ List.mem_cons_self
    simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right hj] at nz
    exact List.mem_append_left _ (old _ _ (scaled nz).2).2
  by_cases hj : j = d
  · subst j
    simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right hi] at nz
    exact ⟨List.mem_append_left _ (old _ _ (copied nz).2).1,
      List.mem_append_right _ List.mem_cons_self⟩
  rcases support hi hj nz with e|⟨a,b⟩
  · exact ⟨List.mem_append_left _ (old _ _ e).1,List.mem_append_left _ (old _ _ e).2⟩
  exact ⟨List.mem_append_left _ (old _ _ a).1,List.mem_append_left _ (old _ _ b).2⟩

theorem transposed (old : ∀ i j, M i j ≠ 0 → i ∈ B ∧ j ∈ N)
    (nz : create true U U M r g d t i j ≠ 0) :
    i ∈ B++[d] ∧ j ∈ N++[t] := by
  rw [transpose] at nz
  exact (rectangular (M:=turn M) (fun a b h => (old b a h).symm) nz).symm

#print axioms rectangular
#print axioms transposed

end Border
namespace Post
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {r : Axis u t z} (q : Post w)

def ds := if q.parent.isSome then [slot u] else []

theorem slotsOf (pr : q.parent = some r) :
    q.ds.map q.pairAt = [pack t u r.val] := by
  simp only [ds,pr,Option.isSome_some,↓reduceIte,List.map_cons,List.map_nil,pairAt]
  rfl

theorem noSlots (pr : q.parent = none) : q.ds.map q.pairAt = [] := by simp [ds,pr]

theorem ordered (v : ParityPriceEvent.Valid u sc t) :
    ∃ K, Represents (ParityPad.matrix u) u.rows t.B t.N
      (dr (q.ds.map q.pairAt)) (dc (q.ds.map q.pairAt)) q.table K := by
  have live (i : Nat) (hi : i ∈ t.B ++ t.N) : i/2 ∈ ids u :=
    (live_iff u i).mp (v.part.mem_iff.mpr hi)
  have rowT : tip u ∉ t.B++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_left _ (by simpa using h)))).1 rfl
  have colT : tip u ∉ t.N++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_right _ (by simpa using h)))).1 rfl
  have rowD : bud u ∉ t.B++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_left _ (by simpa using h)))).2 rfl
  have colD : bud u ∉ t.N++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_right _ (by simpa using h)))).2 rfl
  rcases q.pivot with ⟨root,_⟩|⟨r,g,pa,pg,_⟩
  · rw [q.noSlots root,table,root]; exact ⟨_,v.rep⟩
  rw [q.slotsOf pa,pack]
  by_cases row : r.val ∈ t.B
  · simp only [table,pa,pg,ite_eq_left row]
    exact ⟨_,ParityInsert.create_ok v.rep rowT colD false _ _ _ _⟩
  simp only [table,pa,pg,ite_eq_right row]
  exact ⟨_,ParityInsert.create_ok v.rep rowD colT true _ _ _ _⟩

theorem axesNodup (v : ParityPriceEvent.Valid u sc t) :
    (t.B ++ t.N ++ ParityBud.ends (q.ds.map q.pairAt)).Nodup := by
  have nd := v.part.nodup_iff.mp (ParityPad.nd u)
  have new (i : Nat) (hi : i ∈ t.B ++ t.N) : i ≠ tip u ∧ i ≠ bud u :=
    fresh ((live_iff u i).mp (v.part.mem_iff.mpr hi))
  rcases q.pivot with ⟨root,_⟩|⟨r,g,pa,pg,_⟩
  · rw [q.noSlots root,ParityBud.ends,List.append_nil]
    exact nd
  rw [q.slotsOf pa,pack]
  have ne : tip u ≠ bud u := by unfold bud; omega
  split
  · exact List.nodup_append.mpr ⟨nd,by simp [ParityBud.ends,ne],by
      intro i hi j hj
      simp [ParityBud.ends] at hj
      exact hj.elim (fun e => e.symm ▸ (new i hi).1) (fun e => e.symm ▸ (new i hi).2)⟩
  exact List.nodup_append.mpr ⟨nd,by simp [ParityBud.ends,Ne.symm ne],by
    intro i hi j hj
    simp [ParityBud.ends] at hj
    exact hj.elim (fun e => e.symm ▸ (new i hi).2) (fun e => e.symm ▸ (new i hi).1)⟩

theorem allSupport (v : ParityPriceEvent.Valid u sc t) (i j : Nat) (nz : q.table i j ≠ 0) :
    i ∈ t.B++dr (q.ds.map q.pairAt) ∧ j ∈ t.N++dc (q.ds.map q.pairAt) := by
  rcases q.pivot with ⟨root,_⟩|⟨r,g,pa,pg,_⟩
  · rw [q.noSlots root,dr,dc,List.map_nil,List.map_nil,List.append_nil,List.append_nil]
    rw [table,root] at nz
    exact v.panel _ _ nz
  rw [q.slotsOf pa,pack]
  by_cases row : r.val ∈ t.B
  · simp only [table,pa,pg,ite_eq_left row] at nz ⊢
    exact Border.rectangular v.panel nz
  simp only [table,pa,pg,ite_eq_right row] at nz ⊢
  exact Border.transposed v.panel nz



#print axioms slotsOf
#print axioms noSlots
#print axioms ordered
#print axioms axesNodup
#print axioms allSupport
end Post
end ForestLine
