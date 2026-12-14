import BoardRoute
/-!
Four-endpoint obstruction extracted from BR4. If two existing matching
edges do not lie entirely inside a common positive mask (for either
edge), every crossed matching using the same four endpoints obeys the
same positive-cut quota. Thus uniqueness forbids its two support edges.
No noncancellation over the field is postulated.
-/
namespace BoardWalk
open ParityBR
variable {G : Graph Nat} {live : Nat → Prop} {m : Nat → Nat} {x y z w i : Nat}

def swapped (m : Nat → Nat) (x y z w i : Nat) : Nat :=
  if i = x then z else if i = y then w else if i = z then x else if i = w then y else m i

def Clear (G : Graph Nat) (x y : Nat) :=
  ∀ c, G.pos c → c x → c y → False

theorem square (h : Match G live m) (lx : live x) (lz : live z)
    (xy : m x = y) (zw : m z = w) (ne : x ≠ z) (off : y ≠ z)
    (cx : Clear G x y) (cz : Clear G z w)
    (a : G.edge x z) (b : G.edge z x) (c : G.edge y w) (d : G.edge w y) :
    Match G live (swapped m x y z w) := by
  have ly := xy ▸ h.maps _ lx
  have lw := zw ▸ h.maps _ lz
  have yx : m y = x := by rw [←xy,h.inv x lx]
  have wz : m w = z := by rw [←zw,h.inv z lz]
  have nx : x ≠ y := fun e => h.non _ lx (e.trans xy.symm)
  have nz : z ≠ w := fun e => h.non _ lz (e.trans zw.symm)
  have yw : y ≠ w := fun e => ne (yx.symm.trans ((congrArg m e).trans wz))
  have xw : x ≠ w := fun e => off (xy.symm.trans ((congrArg m e).trans wz))
  let q := swapped m x y z w
  have qx : q x = z := ite_eq_left rfl
  have qy : q y = w := by simp [q,swapped,nx.symm]
  have qz : q z = x := by simp [q,swapped,ne.symm,off.symm]
  have qw : q w = y := by simp [q,swapped,xw.symm,yw.symm,nz.symm]
  have ready (i : Nat) (mi : live i) :
      live (q i) ∧ q (q i) = i ∧ i ≠ q i ∧ G.edge i (q i) := by
    by_cases ix : i = x
    · rw [ix,qx,qz]; exact ⟨lz,rfl,ne,a⟩
    by_cases iy : i = y
    · rw [iy,qy,qw]; exact ⟨lw,rfl,yw,c⟩
    by_cases iz : i = z
    · rw [iz,qz,qx]; exact ⟨lx,rfl,ne.symm,b⟩
    by_cases iw : i = w
    · rw [iw,qw,qy]; exact ⟨ly,rfl,yw.symm,d⟩
    have eq : q i = m i := by simp [q,swapped,ix,iy,iz,iw]
    rw [eq]
    refine ⟨h.maps i mi,?_,h.non i mi,h.edge i mi⟩
    have rev := h.inv i mi
    simp only [q,swapped]
    split <;> grind only
  refine ⟨fun i hi => (ready _ hi).1,fun i hi => (ready _ hi).2.1,
    fun i hi => (ready _ hi).2.2.1,fun i hi => (ready _ hi).2.2.2,?_⟩
  intro mask pos i j l r
  have sub (p : Nat) (u : live p ∧ mask p ∧ ¬mask (q p)) :
      live p ∧ mask p ∧ ¬mask (m p) := by
    obtain ⟨lp,mp,no⟩ := u
    refine ⟨lp,mp,?_⟩
    have one := cx mask pos
    have two := cz mask pos
    unfold q swapped at no
    split at no <;> grind only
  exact h.tight _ pos i j (sub i l) (sub j r)

theorem noSquare (unique : ParityBR.Unique G live) (h : Match G live m)
    (lx : live x) (lz : live z)
    (xy : m x = y) (zw : m z = w) (ne : x ≠ z) (off : y ≠ z)
    (cx : Clear G x y) (cz : Clear G z w)
    (a : G.edge x z) (b : G.edge z x) (c : G.edge y w) (d : G.edge w y) : False := by
  obtain ⟨_,_,one⟩ := unique
  have s := square h lx lz xy zw ne off cx cz a b c d
  have eq := ((one _ h _ lx).trans (one _ s _ lx).symm)
  exact off (xy.symm.trans (eq.trans (ite_eq_left rfl)))

#print axioms square
#print axioms noSquare
end BoardWalk
