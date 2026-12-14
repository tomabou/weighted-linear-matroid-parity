import ParityImmBuild
import ParityImmEdges

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ImmApply
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityPad ParityCollision ParityBridge ImmReady
  ParityNonzero ImmBuild
variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)

theorem distinct (B N : List Nat) (off : ∀ i ∈ B, i ∉ N)
    (hg : g ∈ N) (ha : a ∈ N) (ga : g/2 = a/2) (ne : g ≠ a) (i : Nat) (hi : i ∈ B) :
    i/2 ≠ g/2 := by
  have ig : i ≠ g := fun e => off i hi (e ▸ hg)
  have ia : i ≠ a := fun e => off i hi (e ▸ ha)
  omega

include v b w out in
theorem edits :
    ImmEdges.Edit (ParityPricePlain.graph u t z.h z.time).edge
        (G u t z r g a).edge r g a (T u) (D u) := by
  have ex := ImmData.exclusive u sc v w out b.data
  have sep := dis u sc v
  rcases b.orient with m|m
  · exact ImmEdges.edit m (info u b sc v) (direct u m.row)
      (q:=fun _ => z.time) (fun _ _ => Iff.rfl) sep b.data.links.1
      (fun i hi => ex i (distinct _ _ sep m.left m.right b.data.together m.ne i hi))
  · have rev : ∀ i ∈ t.N, i ∉ t.B := fun i h x => sep i x h
    have x := rev _ m.row
    exact ImmEdges.edit m (other u b sc v) (flip u x)
      (q:=fun _ => z.time) (fun i j => and_congr (ImmEdges.flip _ _ _ i j).symm Iff.rfl)
      rev b.data.links.1
      (fun i hi => ex i (distinct _ _ rev m.left m.right b.data.together m.ne i hi))

theorem append {A B : List Nat} {x y : Nat} (h : (A++B).Nodup)
    (hx : x ∉ A++B) (hy : y ∉ A++B) (n : x ≠ y) :
    ((A++[x])++(B++[y])).Nodup := by
  simp only [List.nodup_append,List.mem_append,List.nodup_cons,List.nodup_nil,
    List.mem_cons,List.not_mem_nil] at h hx hy ⊢
  grind

include v in
omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq P] [DecidableEq F] in
theorem nodup (r : Nat) : ((t.B++[row u t r])++(t.N++[col u t r])).Nodup := by
  have h := v.part.nodup_iff.mp (nd u)
  have a : T u ∉ t.B++t.N := fun m => fresh u _ (.inl rfl) (v.part.mem_iff.mpr m)
  have d : D u ∉ t.B++t.N := fun m => fresh u _ (.inr rfl) (v.part.mem_iff.mpr m)
  unfold row col
  split
  · exact append h a d (by unfold T D; omega)
  · exact append h d a (by unfold T D; omega)

#print axioms distinct
#print axioms edits
#print axioms append
#print axioms nodup
end ImmApply
