import ForestPrepared

/-!
Relate the real-axis scan to the full exchange matrix. In particular the
deleted gate really has no exterior neighbor, and the only cross-cut
neighbor of either dummy in the forbidden direction is its mate (BT2).
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityInsert ParityProjection ForestErasure ForestChain
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y g : Nat} {r : Axis u t z}

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  [Std.IsLinearOrder P] [OrderedAdd P] in
theorem real (v : ParityPriceEvent.Valid u sc t) (m : Touch t.M x y) :
    x/2 ∈ ids u ∧ y/2 ∈ ids u := by
  have a (i j : Nat) (nz : t.M i j ≠ 0) : i/2 ∈ ids u ∧ j/2 ∈ ids u :=
    ⟨(live_iff u _).mp (v.part.mem_iff.mpr (List.mem_append_left _ (v.panel _ _ nz).1)),
     (live_iff u _).mp (v.part.mem_iff.mpr (List.mem_append_right _ (v.panel _ _ nz).2))⟩
  exact m.elim (a _ _) (fun h => (a _ _ h).symm)

#print axioms real

namespace Post
variable (q : Post w)

theorem tipOut : mask q.lines (tip u) = false :=
  outside (fun h => (fresh (q.reached _ h).1).1 rfl)

theorem contact (pr : q.parent = some r) (pg : q.gate = some g)
    (adj : Touch q.table x y) :
    Border.Contact t.M (mask q.lines) r.val g (tip u) (bud u) x y ∨
    Border.Contact t.M (mask q.lines) r.val g (tip u) (bud u) y x := by
  by_cases row : r.val ∈ t.B
  · simp only [table,pr,pg,ite_eq_left row] at adj
    exact Border.touch adj
  simp only [table,pr,pg,ite_eq_right row] at adj
  exact Border.other adj

theorem rowCol (v : ParityPriceEvent.Valid u sc t)
    (hx : x/2 ∈ ids u) (hy : y/2 ∈ ids u) (nz : q.table x y ≠ 0) :
    x ∈ t.B ∧ y ∉ t.B := by
  have old (e : t.M x y ≠ 0) : x ∈ t.B ∧ y ∉ t.B :=
    ⟨(ParityPriceEvent.split u sc v _ _ e).1,(ParityPriceEvent.split u sc v _ _ e).2.1⟩
  rcases q.pivot with ⟨h,_⟩|⟨r,g,pr,pg,_⟩
  · simp only [table,h] at nz; exact old nz
  by_cases row : r.val ∈ t.B
  · simp only [table,pr,pg,ite_eq_left row] at nz
    rcases Border.support (fresh hx).1 (fresh hy).2 nz with e|⟨a,b⟩
    · exact old e
    exact ⟨(ParityPriceEvent.split u sc v _ _ a).1,(ParityPriceEvent.split u sc v _ _ b).2.1⟩
  simp only [table,pr,pg,ite_eq_right row,transpose] at nz
  rcases Border.support (fresh hy).1 (fresh hx).2 nz with e|⟨a,b⟩
  · exact old e
  exact ⟨(ParityPriceEvent.split u sc v _ _ b).1,(ParityPriceEvent.split u sc v _ _ a).2.1⟩

theorem oldEdge (v : ParityPriceEvent.Valid u sc t)
    (hx : x/2 ∈ ids u) (hy : y/2 ∈ ids u) (nz : Touch q.table x y) : q.edge x y := by
  rcases nz with a|a
  · obtain ⟨l,n⟩ := q.rowCol v hx hy a
    exact .inl ⟨by simp [l],by simp [n],a⟩
  obtain ⟨l,n⟩ := q.rowCol v hy hx a
  exact .inr ⟨by simp [l],by simp [n],a⟩

theorem hiddenGate (v : ParityPriceEvent.Valid u sc t)
    (pg : q.gate = some g) (hx : x/2 ∈ ids u) (out : ¬q.lines (x/2)) :
    ¬Touch q.table x g := by
  rcases q.pivot with ⟨_,ng⟩|⟨r,k,pr,hk,_,ing,nz⟩
  · rw [pg] at ng; contradiction
  rw [pg] at hk
  cases hk
  have fx := fresh hx
  have fg := fresh (q.reached _ ing).1
  rcases nz with ⟨row,_,piv⟩|⟨_,_,piv⟩
  · simp only [table,pr,pg,ite_eq_left row]
    have gg : t.M g x = 0 := Classical.byContradiction (fun e =>
      (ParityPriceEvent.split u sc v _ _ piv).2.1 (ParityPriceEvent.split u sc v _ _ e).1)
    exact Border.gate piv (inside ing) (outside out) gg fx.1 fx.2 fg.1 fg.2
  have col := (ParityPriceEvent.split u sc v _ _ piv).2.1
  have gg : (turn t.M) g x = 0 := Classical.byContradiction (fun e =>
    (ParityPriceEvent.split u sc v _ _ e).2.1 (ParityPriceEvent.split u sc v _ _ piv).1)
  have z' := Border.gate (M:=turn t.M) piv (inside ing) (outside out) gg fx.1 fx.2 fg.1 fg.2
  simp only [table,pr,pg,ite_eq_right col,Touch,transpose]
  exact fun e => z' e.symm

def BT2 :=
  q.parent ≠ none →
    Touch q.table (tip u) (bud u) ∧
    (∀ y, Touch q.table (tip u) y → y = bud u ∨ q.lines (y/2)) ∧
    (∀ y, Touch q.table (bud u) y → y = tip u ∨ ¬q.lines (y/2))

theorem border (v : ParityPriceEvent.Valid u sc t) : q.BT2 := by
  intro np
  obtain ⟨r,g,pr,pg,_⟩ := q.pivot.resolve_left (fun e => np e.1)
  have td : tip u ≠ bud u := by unfold bud; omega
  have tip0 := q.tipOut
  have bud0 := q.budOut
  have noT (j : Nat) (m : Touch t.M (tip u) j) := (fresh (real v m).1).1 rfl
  have noD (j : Nat) (m : Touch t.M (bud u) j) := (fresh (real v m).1).2 rfl
  have mt (j : Nat) (m : mask q.lines j = true) : q.lines (j/2) := by
    simpa [mask] using m
  have mf (j : Nat) (m : mask q.lines j = false) : ¬q.lines (j/2) := by
    simpa [mask] using m
  have check (x y : Nat) (h : Border.Contact t.M (mask q.lines) r.val g (tip u) (bud u) x y) :
      (x = tip u → y = bud u ∨ q.lines (y/2)) ∧
      (y = tip u → x = bud u ∨ q.lines (x/2)) ∧
      (x = bud u → y = tip u ∨ ¬q.lines (y/2)) ∧
      (y = bud u → x = tip u ∨ ¬q.lines (x/2)) := by
    cases h with
    | real nz =>
      have a := fresh (real v nz).1
      have b := fresh (real v nz).2
      grind
    | mix _ _ nz nz' =>
      have a := fresh (real v nz).1
      have b := fresh (real v nz').2
      grind
    | tip hi nz =>
      have a := fresh (real v nz).2
      have b := mt _ hi
      grind
    | bud ho nz =>
      have a := fresh (real v nz).1
      have b := mf _ ho
      grind
    | pair => grind
  refine ⟨?_,?_,?_⟩
  · by_cases row : r.val ∈ t.B
    · simp only [table,pr,pg,ite_eq_left row]
      exact .inl (Border.pair _ _ _ _ _ _ _)
    simp only [table,pr,pg,ite_eq_right row]
    exact .inr (Border.pair _ _ _ _ _ _ _)
  · intro y e
    rcases q.contact pr pg e with h|h
    · exact (check _ _ h).1 rfl
    exact (check _ _ h).2.1 rfl
  intro y e
  rcases q.contact pr pg e with h|h
  · exact (check _ _ h).2.2.1 rfl
  exact (check _ _ h).2.2.2 rfl
#print axioms tipOut
#print axioms contact
#print axioms rowCol
#print axioms oldEdge
#print axioms hiddenGate
#print axioms border

end Post
end ForestLine
