import ParityPivotDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A change at an unexchanged entry witnesses a nonzero bordered minor
with the top left position forced to zero. Every nonzero term must
cross a cut containing the two labels and avoiding the pivot set twice.
-/
namespace ParityShield
open Lean.Grind ParityBud ParityBridge ParityInsertAug ParityRank ParityOptimal
variable {V F K P : Type} [Field F] [DecidableEq V]
  {X Y H L Z T : List V} {M G : V → V → F} {i j : V}

/-- Old coordinates on the exchanged rows and on a single common row. -/
theorem restrict (a : X.Perm (H++L)) (b : Y.Perm (H++Z)) (nx : X.Nodup)
    (fresh : ∀ z ∈ Z, z ∉ X) (eq : Product X Y T M G)
    (hi : i ∈ H) (hj : j ∈ T) (out : j ∉ X) :
    (∀ x ∈ L, M x j = dot M Z (fun z => G z j) x) ∧
    M i j = G i j + dot M Z (fun z => G z j) i := by
  have nd := a.nodup_iff.mp nx
  have onH (u : V) (hu : u ∈ H) : u ∈ X :=
    a.mem_iff.mpr (List.mem_append.mpr (.inl hu))
  have base (x : V) (hx : x ∈ X) :
      M x j = lin H (fun y => (if x = y then (1:F) else 0)*G y j) +
        dot M Z (fun z => G z j) x := by
    have e := eq x hx j hj
    rw [column,if_neg out,val,lin_perm _ b,lin_append] at e
    rw [e]
    congr 1
    · apply congr_lin
      intro y hy
      rw [column,if_pos (onH y hy)]
      grind
    · apply congr_lin
      intro z hz
      rw [column,if_neg (fresh z hz)]
  constructor
  · intro x hx
    rw [base x (a.mem_iff.mpr (List.mem_append.mpr (.inr hx))),
      zero_lin _ _ (by
        intro y hy
        have ne : x ≠ y := fun e => no_overlap nd hx (e.symm ▸ hy)
        rw [if_neg ne]
        grind)]
    grind
  · rw [base i (onH i hi),ParityCheck.pick H (fun y => G y j) i hi (List.nodup_append.mp nd).1]

def punched (M : V → V → F) (i j x y : V) :=
  if x = i ∧ y = j then 0 else M x y

theorem border (reg : Free M L Z) (ni : i ∉ L) (nj : j ∉ Z)
    (v : V → F) (ev : ∀ x ∈ L, M x j = dot M Z v x)
    (nz : dot M Z v i ≠ 0) : Free (punched M i j) (i::L) (j::Z) := by
  intro u hu t ht
  have old (x : V) :
      dot (punched M i j) Z u x = dot M Z u x := by
    apply congr_lin
    intro y hy
    rw [punched,if_neg (fun a : x = i ∧ y = j => nj (a.2 ▸ hy))]
  have mix : ∀ y ∈ Z, u j * v y - (-1) * u y = 0 := by
    apply reg (fun y => u j * v y - (-1) * u y)
    intro x hx
    have ne : x ≠ i := fun e => ni (e ▸ hx)
    have f := hu x (List.mem_cons_of_mem _ hx)
    rw [dot_cons,old,punched,if_neg (fun a => ne a.1),ev x hx] at f
    rw [dot_sub]
    grind
  have zero : u j = 0 := by
    have f := hu i List.mem_cons_self
    rw [dot_cons,old,punched,if_pos ⟨rfl,rfl⟩] at f
    have g : dot M Z (fun y => u j * v y - (-1) * u y) i = 0 := by
      apply zero_lin
      intro y hy
      dsimp only
      rw [mix y hy]
      grind
    rw [dot_sub] at g
    have := Field.mul_inv_cancel nz
    grind
  rcases List.mem_cons.mp ht with e|e
  · exact e.symm ▸ zero
  · have := mix t e
    grind

theorem changed (a : X.Perm (H++L)) (b : Y.Perm (H++Z)) (nx : X.Nodup)
    (ny : Y.Nodup) (size : L.length = Z.length)
    (fresh : ∀ z ∈ Z, z ∉ X) (reg : Free M L Z) (eq : Product X Y T M G)
    (hi : i ∈ H) (hj : j ∈ T) (out : j ∉ X) (absent : j ∉ Y) (ne : G i j ≠ M i j) :
    minor (punched M i j) (i::L) (j::Z) ≠ 0 := by
  obtain ⟨ev,t⟩ := restrict a b nx fresh eq hi hj out
  have dl := List.nodup_append.mp (a.nodup_iff.mp nx)
  have ni : i ∉ L := fun u => dl.2.2 _ hi _ u rfl
  have nj : j ∉ Z := fun u => absent (b.mem_iff.mpr (List.mem_append.mpr (.inr u)))
  apply free_minor _ _ _ (List.nodup_cons.mpr ⟨ni,dl.2.1⟩)
    (List.nodup_cons.mpr ⟨nj,(List.nodup_append.mp (b.nodup_iff.mp ny)).2.1⟩)
    (by rw [List.length_cons,List.length_cons,size])
  exact border reg ni nj (fun z => G z j) ev (by grind)


variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : K → V → Bool} {q : K → P} {cs : List K} {h : V → P} {J : K}

theorem witness (nz : minor (punched M i j) (i::L) (j::Z) ≠ 0)
    (ok : ∀ x ∈ i::L, ∀ y ∈ j::Z, M x y ≠ 0 → sep S q cs x y ≤ h x + h y) :
    ∃ es, (ends es).Perm (i::j::(L++Z)) ∧
      (∃ z ∈ Z, (i,z) ∈ es) ∧ cost (sep S q cs) es ≤ price h (i::L) + price h (j::Z) := by
  have adv (x : V) (hx : x ∈ i::L) (y : V) (hy : y ∈ j::Z)
      (e : punched M i j x y ≠ 0) : sep S q cs x y ≤ h x + h y := by
    apply ok _ hx _ hy
    unfold punched at e
    split at e <;> first | contradiction | assumption
  rw [minor] at nz
  obtain ⟨z,R,pr,edge,rest⟩ := expand_term _ _ _ _ nz
  rw [List.nil_append] at pr
  have mem := pr.mem_iff.mpr List.mem_cons_self
  have jz : z ≠ j := fun e => edge (if_pos ⟨rfl,e⟩)
  have hz := (List.mem_cons.mp mem).resolve_left jz
  have v := adv i List.mem_cons_self z mem edge
  obtain ⟨es,hp,u⟩ := ParityPivotDual.term _ _ _ (sep S q cs) h h rest (fun x hx y hy =>
    adv _ (List.mem_cons_of_mem i hx) _ (pr.mem_iff.mpr (List.mem_cons_of_mem z hy)))
  refine ⟨(i,z)::es,?_,⟨z,hz,List.mem_cons_self⟩,?_⟩
  · have e : (z::ends es).Perm (L++z::R) := (hp.cons _).trans List.perm_middle.symm
    exact ((e.trans (pr.symm.append_left _)).trans List.perm_middle).cons _
  · rw [cost,price_perm _ pr]
    change _ ≤ h i + price h L + (h z + price h R)
    grind

theorem gap (nz : minor (punched M i j) (i::L) (j::Z) ≠ 0)
    (ok : ∀ x ∈ i::L, ∀ y ∈ j::Z, M x y ≠ 0 → sep S q cs x y ≤ h x + h y)
    (nn : ∀ k ∈ cs, 0 ≤ q k)
    (balanced : price h (L++Z) = 0)
    (even : ∀ k ∈ cs, 0 < q k → pop (S k) (L++Z) % 2 = 0)
    (mem : J ∈ cs) (pos : 0 < q J) (inside : S J i = S J j)
    (away : ∀ z ∈ Z, S J z ≠ S J i) :
    sep S q cs i j + (q J + q J) ≤ h i + h j := by
  obtain ⟨es,perm,⟨z,hz,edge⟩,up⟩ := witness nz ok
  have cross := crossed (s := S J) edge (Ne.symm (away z hz))
  have parity := crossing_parity (S J) es
  rw [pop_perm _ perm,pop,pop,inside] at parity
  have e := even J mem pos
  have low := cost_two perm nn even mem inside (by omega)
  rw [price_append] at balanced
  change _ ≤ h i + price h L + (h j + price h Z) at up
  grind

/-- The inequality can be strict even for an entry originally zero.
Testing the price alone suffices to forbid any change. -/
theorem stable (a : X.Perm (H++L)) (b : Y.Perm (H++Z)) (nx : X.Nodup)
    (ny : Y.Nodup) (size : L.length = Z.length)
    (fresh : ∀ z ∈ Z, z ∉ X) (reg : Free M L Z) (eq : Product X Y T M G)
    (hi : i ∈ H) (hj : j ∈ T) (out : j ∉ X) (absent : j ∉ Y)
    (ok : ∀ x ∈ i::L, ∀ y ∈ j::Z, M x y ≠ 0 → sep S q cs x y ≤ h x + h y)
    (nn : ∀ k ∈ cs, 0 ≤ q k)
    (balanced : price h (L++Z) = 0)
    (even : ∀ k ∈ cs, 0 < q k → pop (S k) (L++Z) % 2 = 0)
    (mem : J ∈ cs) (pos : 0 < q J) (inside : S J i = S J j)
    (away : ∀ z ∈ Z, S J z ≠ S J i)
    (tight : h i + h j < sep S q cs i j + (q J + q J)) :
    G i j = M i j := by
  apply Classical.byContradiction
  intro ne
  have low := gap (changed a b nx ny size fresh reg eq hi hj out absent ne)
    ok nn balanced even mem pos inside away
  grind

#print axioms restrict
#print axioms border
#print axioms changed
#print axioms witness
#print axioms gap
#print axioms stable
end ParityShield
