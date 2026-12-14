import ForestShelf

/-! The new table has exactly the same domain guarantee as the old
one. No artificial support on gates, tips, buds or unused names is
silently added outside the new rectangle. -/
namespace ForestLine.Executable.Shelf
open Lean.Grind ParityInsert ParityProjection
variable {F : Type} [Field F] {s : Shelf F} {d : Clip} {t b r : Nat}

theorem borderBox {a c : Nat → F} {i j : Nat} (v : s.Box)
    (ac : ∀ x, a x ≠ 0 → x ∈ s.rows) (cc : ∀ y, c y ≠ 0 → y ∈ s.cols)
    (nz : border s.M t b a c i j ≠ 0) :
    (i = t ∨ i ∈ s.rows) ∧ (j = b ∨ j ∈ s.cols) := by
  by_cases it : i = t
  · refine ⟨.inl it,?_⟩
    by_cases jb : j = b
    · exact .inl jb
    rw [border,ite_eq_left it,ite_eq_right jb] at nz
    exact .inr (cc j nz)
  by_cases jb : j = b
  · rw [border,ite_eq_right it,ite_eq_left jb] at nz
    exact ⟨.inr (ac i nz),.inl jb⟩
  by_cases e : s.M i j = 0
  · rw [border,ite_eq_right it,ite_eq_right jb,e] at nz
    exact ⟨.inr (ac i (fun z => nz (by rw [z]; grind))),
      .inr (cc j (fun z => nz (by rw [z]; grind)))⟩
  exact ⟨.inr (v i j e).1,.inr (v i j e).2⟩

theorem box (v : s.Box) (d : Clip) (r : Nat) (row : Bool) (t b : Nat) :
    (s.prepare d r row t b).Box := by
  intro i j nz
  have h : (i = t ∨ i ∈ s.rows) ∧ (j = b ∨ j ∈ s.cols) := by
    cases row
    · exact borderBox (a:=external d.inside s.M d.gate) (c:=alpha d.inside s.M r d.gate)
        v (fun _ e => (v _ _ (Border.copied e).2).1)
        (fun _ e => (v _ _ (Border.scaled e).2).2) nz
    exact borderBox (a:=alpha d.inside (turn s.M) r d.gate)
      (c:=external d.inside (turn s.M) d.gate)
      v (fun _ e => (v _ _ (Border.scaled e).2).1)
      (fun _ e => (v _ _ (Border.copied e).2).2) nz
  exact ⟨(List.perm_middle (a:=t) (l₁:=s.B) (l₂:=s.D)).mem_iff.mpr (List.mem_cons.mpr h.1),
    (List.perm_middle (a:=b) (l₁:=s.N) (l₂:=s.E)).mem_iff.mpr (List.mem_cons.mpr h.2)⟩

omit [Field F] in
theorem permute (l m : List Nat) (x : Nat) :
    (l ++ x::m).Perm (x::(l ++ m)) := List.perm_middle

theorem order (s : Shelf F) (d : Clip) (r : Nat) (row : Bool) (t b : Nat) :
    (s.prepare d r row t b).axes.Perm (t::b::s.axes) := by
  have p := (permute s.B s.D t).append (permute s.N s.E b)
  exact p.trans (.cons _ (permute s.rows s.cols b))

theorem prepared (v : s.Sparse) (ht : t ∉ s.axes) (hb : b ∉ s.axes) (ne : t ≠ b)
    (d : Clip) (r : Nat) (row : Bool) : (s.prepare d r row t b).Sparse :=
  ⟨(s.order d r row t b).nodup_iff.mpr (List.nodup_cons.mpr
    ⟨fun m => (List.mem_cons.mp m).elim ne ht,List.nodup_cons.mpr ⟨hb,v.1⟩⟩),
    box v.2 d r row t b⟩

theorem sparse (v : s.Sparse) (fresh : s.Fresh d) : (s.applyClip d).Sparse := by
  obtain ⟨ht,hb,n⟩ := fresh
  unfold applyClip
  cases d.stem with
  | none => exact v
  | some =>
    dsimp only
    split
    · exact prepared v ht hb n _ _ _
    exact prepared v hb ht n.symm _ _ _

#print axioms borderBox
#print axioms box
#print axioms permute
#print axioms order
#print axioms prepared
#print axioms sparse

end ForestLine.Executable.Shelf
