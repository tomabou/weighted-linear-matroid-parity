import RebuildPrices

/-! A common signed panel, together with oriented, movable minor witnesses.
Rows and columns are the actual list arguments of the determinant. -/
namespace RebuildLive
open Lean.Grind ParityBud ParityOptimal ParityProgressShape
  RebuildGeometry RebuildMove RebuildSlack RebuildPrices
variable {F P : Type} [Field F] [IntModule P]

structure State (F P : Type) where
  w : World
  cs : List Nat
  M : Nat → Nat → F
  p : Prices P
  nd : cs.Nodup
  keys : w.keys ⊆ cs

def Live (s : State F P) (J v : Nat) (X Y : List Nat) :=
  Witness s.w s.cs s.M s.p J v X Y ∧
  (∀ k ∈ s.w.keys,
    ((s.w.t k).1 ∈ X ↔ s.w.S J (s.w.t k).1 = true) ∧
    ((s.w.t k).2 ∈ Y ↔ s.w.S J (s.w.t k).2 = true))

def Waiting (s : State F P) (J v : Nat) := ∃ X Y, Live s J v X Y

variable {s : State F P} {J v k H : Nat} {X Y X' Y' ks : List Nat}

def paid (s : State F P) (H : Nat) (ks : List Nat) (δ : P) :=
  {s with p := move s.w H ks δ s.p}

theorem moveLive (f : Live s J v X Y) (l : Layer s.w H ks)
    (pending : Pending s.w H J) (δ : P) : Live (paid s H ks δ) J v X Y :=
  ⟨⟨f.1.foot,f.1.det,(preserve _ _ s.nd s.keys f.1.foot pending l).trans f.1.gap⟩,f.2⟩

omit [IntModule P] in
theorem square {M : Nat → Nat → F} (d : minor M X Y ≠ 0) : X.length = Y.length := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => rfl
    | cons _ _ => simp [minor] at d
  | cons x xs ih =>
    rw [minor] at d
    obtain ⟨y,ys,p,_,nz⟩ := expand_term _ _ _ _ d
    have e := p.length_eq
    rw [List.nil_append,List.length_cons] at e
    rw [List.length_cons,ih nz,e]

theorem ordered (f : Live s J v X Y) (px : X.Perm X') (py : Y.Perm Y') :
    Live s J v X' Y' := by
  let z := f.1.foot
  have h := px.append py
  have mem : ∀ i, i ∈ X'++Y' ↔ i ∈ X++Y := fun _ => h.symm.mem_iff
  have perm := h.cons v
  have n := perm.nodup_iff.mp z.nd
  have nd := List.nodup_append.mp (List.nodup_cons.mp n).2
  have b : X'.length = Y'.length := by
    have size := square f.1.det
    exact px.length_eq.symm.trans (size.trans py.length_eq)
  refine ⟨⟨⟨z.parent,z.vertex,n,fun _ h => z.panel ((mem _).mp h),?_,?_,?_⟩,?_,?_⟩,?_⟩
  · exact fun i t => z.inside i (perm.mem_iff.mpr t)
  · exact fun _ e => perm.symm.mem_iff.trans ((z.complete _ e).trans perm.mem_iff)
  · exact fun _ a _ m => (mem _).trans (z.stored _ a _ m)
  · exact ParityRank.free_minor _ _ _ nd.1 nd.2.1 b
      (ParityPeel.reorder (ParityConverse.minor_free _ _ _ f.1.det) px py)
  · rw [RebuildMove.cost,gap,←ParityProgressEdit.floor_points _ _ _ h,←price_perm _ h]
    exact f.1.gap
  intro j hj
  exact ⟨px.symm.mem_iff.trans (f.2 j hj).1,py.symm.mem_iff.trans (f.2 j hj).2⟩

theorem minorSize (f : Live s J v X Y) : X.length = Y.length :=
  square f.1.det

#print axioms moveLive
#print axioms square
#print axioms ordered
#print axioms minorSize
end RebuildLive
