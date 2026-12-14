import ParityImmDual
import ParityImmMatrix
import ParityNonzero

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact effect on the tight graph of enclosing an ordinary
pair with two contacts to the same sender. -/
namespace ImmEdges
open Lean.Grind ImmMatrix ParityProjection ParityNonzero

structure Edit (G H : Nat → Nat → Prop) (r g a t d : Nat) : Prop where
  rev : ∀ i j, H i j → H j i
  tip : ∀ i, H t i ↔ i=g ∨ i=a ∨ i=d
  gate : ∀ i, H g i ↔ i=t
  mate : ∀ i, H a i ↔ i=t
  bud : ∀ i, H d i ↔ i=t ∨ i=r
  plain : ∀ i j, i ∉ [d,t,g,a] → j ∉ [d,t,g,a] → (H i j ↔ G i j)
  copy : ∀ i, i ≠ t → i ≠ d → (H i d ↔ G i g)
  real : ∀ i j, i ≠ t → i ≠ d → j ≠ t → j ≠ d → H i j → G i j
  rd : H r d

open ParityBud
variable {F Q : Type} [Field F] {M : Nat → Nat → F} {B N : List Nat}
  {r g a t d i j : Nat} {G E : Nat → Nat → Prop}
  [IntModule Q] [LT Q] {S : Nat → Nat → Bool} {cs : List Nat}
  {h q : Nat → Q}

theorem flip (M : Nat → Nat → F) (B N : List Nat) (i j : Nat) :
    edge (turn M) N B i j ↔ edge M B N i j := by
  unfold edge turn
  grind

structure Context (M : Nat → Nat → F) (B N : List Nat) (r g a t d : Nat)
    (G E : Nat → Nat → Prop) (S : Nat → Nat → Bool) (cs : List Nat) (h q : Nat → Q) : Prop where
  b : Data M B N r g a t d
  p : ImmDual.Info S cs h t d g a B N
  eq : ∀ i j, E i j ↔ edge (L M r g a t d) (t::B) (d::N) i j
  old : ∀ i j, G i j ↔ edge M B N i j ∧ sep S q cs i j = h i + h j
  off : ∀ i ∈ B, i ∉ N
  contact : G r g
  only : ∀ i ∈ B, G i g ∨ G i a → i=r

variable (z : Context M B N r g a t d G E S cs h q)

include z

theorem rev (i j : Nat) (e : (ImmDual.graph E S q cs h t d g).edge i j) : (ImmDual.graph E S q cs h t d g).edge j i := by
  exact ImmDual.rev _ _ _ _ _ _ _ (fun x y a =>
    (z.eq y x).mpr ((z.eq x y).mp a).symm) i j e

omit [LT Q] in
theorem offGN : g ∉ t::B ∧ a ∉ t::B ∧ d ∉ t::B ∧ t ∉ d::N := by
  have c := z.p.nd
  have tn := z.p.newT
  have dn := z.p.newD
  have ng : g ∉ B := fun m => z.off _ m z.b.left
  have na : a ∉ B := fun m => z.off _ m z.b.right
  simp at c tn dn ⊢
  grind

theorem tip (i : Nat) : (ImmDual.graph E S q cs h t d g).edge t i ↔ i=g ∨ i=a ∨ i=d := by
  obtain ⟨d0,g0,a0,_⟩ := ImmDual.paths z.b z.p q z.eq
  constructor
  · intro e
    rcases (z.eq _ _).mp e.1 with ⟨_,_,nz⟩|⟨_,tm,_⟩
    · exact (tip_iff z.b).mp nz
    · exact False.elim ((offGN z).2.2.2 tm)
  · rintro (rfl|rfl|rfl)
    · exact g0
    · exact a0
    · exact d0

theorem gate (i : Nat) : (ImmDual.graph E S q cs h t d g).edge g i ↔ i=t := by
  constructor
  · intro e
    rcases (z.eq _ _).mp e.1 with ⟨m,_,_⟩|⟨_,_,nz⟩
    · exact False.elim ((offGN z).1 m)
    exact Classical.byContradiction (fun ne => nz (zero_g z.b ne))
  · rintro rfl
    exact rev z _ _ ((tip z _).mpr (.inl rfl))

omit [LT Q] in
theorem oldcol (hi : i ∈ B) {y : Nat} (hy : y ∈ [g,a,d])
    (eq : sep S q cs i y = ImmDual.height h t d g i + ImmDual.height h t d g y) :
    sep S q cs i g = h i + h g := by
  rw [ImmDual.real z.p _ (List.mem_append_left _ hi),
    (ImmDual.copy z.p q i hy).1,(ImmDual.copy z.p q i hy).2] at eq
  exact eq

theorem changed (hi : i ≠ t) (e : (ImmDual.graph E S q cs h t d g).edge i a) :
    i ∈ B ∧ (G i a ∨ G i g) := by
  rcases (z.eq _ _).mp e.1 with ⟨m,_,nz⟩|⟨m,_,_⟩
  · have ib := (List.mem_cons.mp m).resolve_left hi
    have fg := ImmDual.real z.p _ (List.mem_append_left _ ib)
    have fa := ImmDual.real z.p _ (List.mem_append_right _ z.b.right)
    refine ⟨ib,?_⟩
    rcases ImmMatrix.old z.b hi (ad z.b) nz with n|⟨_,n⟩
    · exact .inl ((z.old _ _).mpr ⟨.inl ⟨ib,z.b.right,n⟩,by rw [←fg,←fa]; exact e.2⟩)
    · exact .inr ((z.old _ _).mpr ⟨.inl ⟨ib,z.b.left,n⟩,
        oldcol z ib (y:=a) (by simp) e.2⟩)
  exact False.elim ((offGN z).2.1 m)

theorem mate (i : Nat) : (ImmDual.graph E S q cs h t d g).edge a i ↔ i=t := by
  constructor
  · intro e
    by_cases tr : i=t
    · exact tr
    obtain ⟨m,u⟩ := changed z tr (rev z _ _ e)
    have er := z.only i m u.symm
    subst i
    rcases (z.eq _ _).mp e.1 with ⟨y,_,_⟩|⟨_,_,nz⟩
    · exact False.elim ((offGN z).2.1 y)
    exact False.elim (nz (zero_a z.b))
  · rintro rfl
    exact rev z _ _ ((tip z _).mpr (.inr (.inl rfl)))

theorem copy_of_real (i : Nat) (hi : i ≠ t) : (ImmDual.graph E S q cs h t d g).edge i d ↔ G i g := by
  constructor
  · intro e
    rcases (z.eq _ _).mp e.1 with ⟨m,_,nz⟩|⟨m,_,_⟩
    · have ib := (List.mem_cons.mp m).resolve_left hi
      rw [ImmMatrix.bud hi] at nz
      exact (z.old _ _).mpr ⟨.inl ⟨ib,z.b.left,nz⟩,
        oldcol z ib (y:=d) (by simp) e.2⟩
    · exact False.elim ((offGN z).2.2.1 m)
  · intro e
    obtain ⟨m,eq⟩ := (z.old _ _).mp e
    rcases m with ⟨ib,_,nz⟩|⟨gb,_,_⟩
    · refine ⟨(z.eq _ _).mpr (.inl ⟨List.mem_cons_of_mem _ ib,List.mem_cons_self,
        by rw [ImmMatrix.bud hi]; exact nz⟩),?_⟩
      obtain ⟨s,t⟩ := ImmDual.copy z.p q i (x:=d) (by simp)
      rw [s,t,ImmDual.real z.p _ (List.mem_append_left _ ib)]
      exact eq
    · exact False.elim (z.off _ gb z.b.left)

theorem rd : (ImmDual.graph E S q cs h t d g).edge r d := (copy_of_real z r (rt z.b)).mpr z.contact

theorem bud (i : Nat) : (ImmDual.graph E S q cs h t d g).edge d i ↔ i=t ∨ i=r := by
  constructor
  · intro e
    by_cases f : i = t
    · exact .inl f
    have old := (copy_of_real z i f).mp (rev z _ _ e)
    rcases ((z.old _ _).mp old).1 with ⟨ib,_,_⟩|⟨gb,_,_⟩
    · exact .inr (z.only _ ib (.inl old))
    · exact False.elim (z.off _ gb z.b.left)
  · rintro (rfl|rfl)
    · exact rev z _ _ ((tip z _).mpr (.inr (.inr rfl)))
    · exact rev z _ _ (rd z)

omit [LT Q] in
theorem ordinary (i j : Nat) (x : i ∉ [d,t,g,a]) (y : j ∉ [d,t,g,a]) :
    E i j ↔ edge M B N i j := by
  have it : i ≠ t := fun e => x (by simp [e])
  have id : i ≠ d := fun e => x (by simp [e])
  have ig : i ≠ g := fun e => x (by simp [e])
  have ia : i ≠ a := fun e => x (by simp [e])
  have jt : j ≠ t := fun e => y (by simp [e])
  have jd : j ≠ d := fun e => y (by simp [e])
  have jg : j ≠ g := fun e => y (by simp [e])
  have ja : j ≠ a := fun e => y (by simp [e])
  rw [z.eq]
  simp only [edge,List.mem_cons,it,id,jt,jd,false_or,
    untouched it jd jg ja,untouched jt id ig ia]

theorem plain (i j : Nat) (x : i ∉ [d,t,g,a]) (y : j ∉ [d,t,g,a]) :
    (ImmDual.graph E S q cs h t d g).edge i j ↔ G i j := by
  change E i j ∧ sep S q cs i j =
    ImmDual.height h t d g i + ImmDual.height h t d g j ↔ _
  rw [z.old,ordinary z i j x y]
  have it : i ≠ t := fun e => x (by simp [e])
  have id : i ≠ d := fun e => x (by simp [e])
  have jt : j ≠ t := fun e => y (by simp [e])
  have jd : j ≠ d := fun e => y (by simp [e])
  simp only [ImmDual.height,it,id,jt,jd,↓reduceIte]

theorem real (i j : Nat) (it : i ≠ t) (id : i ≠ d) (jt : j ≠ t) (jd : j ≠ d)
    (e : (ImmDual.graph E S q cs h t d g).edge i j) : G i j := by
  have ig : i ≠ g := by intro l; subst i; exact jt ((gate z _).mp e)
  have ia : i ≠ a := by intro l; subst i; exact jt ((mate z _).mp e)
  have jg : j ≠ g := by intro l; subst j; exact it ((gate z _).mp (rev z _ _ e))
  have ja : j ≠ a := by intro l; subst j; exact it ((mate z _).mp (rev z _ _ e))
  exact (plain z i j (by simp [it,id,ig,ia]) (by simp [jt,jd,jg,ja])).mp e

omit z in
theorem edit (b : ImmMatrix.Data M B N r g a t d) (p : ImmDual.Info S cs h t d g a B N)
    (eq : ∀ i j, E i j ↔ edge (L M r g a t d) (t::B) (d::N) i j)
    (old : ∀ i j, G i j ↔ edge M B N i j ∧ sep S q cs i j = h i + h j)
    (off : ∀ i ∈ B, i ∉ N) (contact : G r g) (only : ∀ i ∈ B, G i g ∨ G i a → i=r) :
    Edit G (ImmDual.graph E S q cs h t d g).edge r g a t d := by
  let ctx : Context M B N r g a t d G E S cs h q := ⟨b,p,eq,old,off,contact,only⟩
  exact ⟨rev ctx,tip ctx,gate ctx,mate ctx,bud ctx,plain ctx,
    fun i hi _ => copy_of_real ctx i hi,real ctx,rd ctx⟩

omit z
/- Without a price test, the mate may have other external neighbours.
The next identities describe that precise distinction. -/
variable (b : ImmMatrix.Data M B N r g a t d)
    (nd : ((t::B) ++ (d::N)).Nodup)

include b nd

theorem raw_tip (i : Nat) :
    edge (L M r g a t d) (t::B) (d::N) t i ↔ i=g ∨ i=a ∨ i=d := by
  have off := (List.nodup_append.mp (show ((t::B)++(d::N)).Nodup from nd)).2.2
  constructor
  · rintro (⟨_,_,nz⟩|⟨_,n,_⟩)
    · exact (tip_iff b).mp nz
    · exact False.elim (off _ List.mem_cons_self _ n rfl)
  · intro e
    have nz := (tip_iff b).mpr e
    exact .inl ⟨List.mem_cons_self,(support b _ _ nz).2,nz⟩

theorem raw_gate (i : Nat) :
    edge (L M r g a t d) (t::B) (d::N) i g ↔ i=t := by
  have off := (List.nodup_append.mp (show ((t::B)++(d::N)).Nodup from nd)).2.2
  constructor
  · rintro (⟨_,_,nz⟩|⟨m,_,_⟩)
    · exact Classical.byContradiction (fun ne => nz (zero_g b ne))
    · exact False.elim (off _ m _ (List.mem_cons_of_mem _ b.left) rfl)
  · rintro rfl
    exact (raw_tip b nd g).mpr (.inl rfl)

theorem raw_bud (i : Nat) :
    edge (L M r g a t d) (t::B) (d::N) i d ↔ i=t ∨ edge M B N i g := by
  have off := (List.nodup_append.mp (show ((t::B)++(d::N)).Nodup from nd)).2.2
  constructor
  · rintro (⟨m,_,nz⟩|⟨m,_,_⟩)
    · by_cases it : i=t
      · exact .inl it
      rw [ImmMatrix.bud it] at nz
      exact .inr (.inl ⟨(List.mem_cons.mp m).resolve_left it,b.left,nz⟩)
    · exact False.elim (off _ m _ List.mem_cons_self rfl)
  · rintro (e|⟨m,_,nz⟩|⟨m,_,_⟩)
    · subst i; exact (raw_tip b nd d).mpr (.inr (.inr rfl))
    · have it : i ≠ t := fun h => b.freshT (h ▸ m)
      exact .inl ⟨List.mem_cons_of_mem _ m,List.mem_cons_self,
        by rw [ImmMatrix.bud it]; exact nz⟩
    · exact False.elim (off _ (List.mem_cons_of_mem _ m) _
        (List.mem_cons_of_mem _ b.left) rfl)

theorem raw_parent : ¬edge (L M r g a t d) (t::B) (d::N) r a := by
  have off := (List.nodup_append.mp (show ((t::B)++(d::N)).Nodup from nd)).2.2
  rintro (⟨_,_,nz⟩|⟨m,_,_⟩)
  · exact nz (zero_a b)
  · exact off _ m _ (List.mem_cons_of_mem _ b.right) rfl

theorem raw_mate (i : Nat) (e : edge (L M r g a t d) (t::B) (d::N) i a) :
    i = t ∨ (i ≠ r ∧ (edge M B N i a ∨ edge M B N i g)) := by
  have off := (List.nodup_append.mp (show ((t::B)++(d::N)).Nodup from nd)).2.2
  by_cases it : i=t
  · exact .inl it
  refine .inr ⟨fun er => raw_parent b nd (er ▸ e),?_⟩
  rcases e with ⟨m,_,nz⟩|⟨m,_,_⟩
  · have z := (List.mem_cons.mp m).resolve_left it
    rcases ImmMatrix.old b it (ad b) nz with f|⟨_,f⟩
    · exact .inl (.inl ⟨z,b.right,f⟩)
    · exact .inr (.inl ⟨z,b.left,f⟩)
  exact False.elim (off _ m _ (List.mem_cons_of_mem _ b.right) rfl)

#print axioms flip
#print axioms rev
#print axioms offGN
#print axioms tip
#print axioms gate
#print axioms oldcol
#print axioms changed
#print axioms mate
#print axioms copy_of_real
#print axioms rd
#print axioms bud
#print axioms ordinary
#print axioms plain
#print axioms real
#print axioms edit
#print axioms raw_tip
#print axioms raw_gate
#print axioms raw_bud
#print axioms raw_parent
#print axioms raw_mate
end ImmEdges
