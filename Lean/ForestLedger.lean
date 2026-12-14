import ForestFull

/-!
Witness the actual insertion in the repository's event and real-price
ledger types. The key assigned to the new unit is the fresh index
immediately beyond the original line indices. The pivot proof works
uniformly on *every* submatrix of old real axes, not just an empty
witness.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPricePlain ParityPriceMotion ParityBud ParityProgressNext
  ParityTight ParityProgressWitness ParityShieldPort
  ParityProgressEdit ParityProgressRun ParityInvariantPrice ParityPad
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {r : Axis u t z}

abbrev slot (u : Input F P) := u.g + u.m/2

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P]
  [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem slots (k : Nat) (m : k ∈ cuts u t) : k ≠ slot u := by
  have a : k < slot u := List.mem_range.mp (List.mem_filter.mp m).1
  omega

#print axioms slots

namespace Post
variable (q : Post w)

def cutId (u : Input F P) (k : Nat) : Option Nat :=
  if k = slot u then none else some k

noncomputable def area (k : Nat) := q.zone (cutId u k)
def rates (u : Input F P) (z : Result P) (k : Nat) := rate z (cutId u k)

def pack (t : ParityInit.Table Nat F) (u : Input F P) (i : Nat) : Nat × Nat :=
  if i ∈ t.B then (tip u,bud u) else (bud u,tip u)

def pairAt (k : Nat) :=
  if k = slot u then pack t u ((q.parent.map axis).getD 0) else pair k

def before (xs ys : List Nat) : Board Nat Nat F (Lex P) :=
  ⟨xs,ys,[],cuts u t,t.M,q.signed,rates u z⟩

omit [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P] [LT P]
  [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem zero : rates u z (slot u) = 0 := by rw [rates,cutId,ite_eq_left rfl,rate]

theorem insertPivot (pr : q.parent = some r) {xs ys : List Nat}
    (hx : ∀ x ∈ xs, x/2 ∈ ids u) (hy : ∀ y ∈ ys, y/2 ∈ ids u) :
    Pivot q.area q.pairAt (q.before xs ys) (slot u) q.table := by
  have atSlot : q.pairAt (slot u) = pack t u r.val := by
    rw [pairAt,ite_eq_left rfl,pr]
    rfl
  have dummy := (q.dummyDF pr).1
  refine ⟨?_,?_,?_,zero,?_,?_,?_⟩
  · change (q.pairAt (slot u)).1 ∉ xs
    rw [atSlot,pack]; split
    · exact fun a => (fresh (hx _ a)).1 rfl
    exact fun a => (fresh (hx _ a)).2 rfl
  · change (q.pairAt (slot u)).2 ∉ ys
    rw [atSlot,pack]; split
    · exact fun a => (fresh (hy _ a)).2 rfl
    exact fun a => (fresh (hy _ a)).1 rfl
  · intro j hj
    rw [atSlot,area,cutId,ite_eq_right (slots _ hj),zone,pack]
    split <;> simp [S,bud,tip] <;> apply decide_eq_decide.mpr <;> omega
  · change q.signed _ + q.signed _ = 0
    rw [atSlot,pack]
    split
    · exact dummy
    rw [AddCommMonoid.add_comm]
    exact dummy
  · obtain ⟨a,g,pa,pg,_⟩ := q.pivot.resolve_left (by rw [pr]; simp)
    rw [pr] at pa
    cases pa
    rw [atSlot,pack,table,pr,pg]
    by_cases h : r.val ∈ t.B <;>
      simp only [h,↓reduceIte,ParityInsert.create,Bool.false_eq_true] <;>
      exact ParityInsert.unit _ _ _ _ _
  intro i hi j hj
  rcases q.recovers (hx _ hi) (hy _ hj) with ⟨h,_⟩|⟨a,pa,sch⟩
  · rw [pr] at h; contradiction
  rw [pr] at pa
  cases pa
  rw [atSlot,pack]
  by_cases h : r.val ∈ t.B <;> simpa [h,before] using sch

theorem edited (v : ParityPriceEvent.Valid u sc t) :
    Ledger u sc (drop P) t.B t.N q.table q.signed := by
  have axes (x : Nat) (m : x ∈ t.B ++ t.N) : x/2 ∈ ids u :=
    (live_iff u x).mp (v.part.mem_iff.mpr m)
  have old : Ledger u sc (drop P) t.B t.N t.M q.signed :=
    .display w.ledger (.refl _) (.refl _) (fun _ h => q.oldPrice (axes _ h))
  cases pr : q.parent with
  | none => rw [table,pr]; exact old
  | some r =>
    let b := q.before t.B t.N
    let c := bordered q.pairAt b (slot u) q.table
    have ev : Event (ParityCollision.lines u) t.B q.area q.pairAt (tip u) b c none :=
      .makeNormal (q.insertPivot pr (fun _ h => axes _ (List.mem_append_left _ h))
        (fun _ h => axes _ (List.mem_append_right _ h)))
    exact Ledger.edit (b:=b) (c:=c) old (History.next ev (.empty c))

theorem df1 (v : ParityPriceEvent.Valid u sc t) (e : Nat × Nat) (m : e ∈ ParityCollision.lines u) :
    (drop P).map (amount t.B q.signed e) = target u sc e :=
  (summary (q.edited v)).2 e m

#print axioms zero
#print axioms insertPivot
#print axioms edited
#print axioms df1

end Post
end ForestLine
