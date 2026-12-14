import ParityAugment

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Generate the copy matrix from the actual masks, in any order consistent
with Before. The Gate names refer to the post-pivot row and column,
so the pre-pivot row of the copy is gate.col.
-/
namespace ParityInstall
open Lean.Grind ParityPeelPass ParityCopies ParityNonzero
variable {V F : Type} [Field F] {M : V → V → F} {R C : List V} {m : V → V}
  {ys : List (Gate V)} {p q : Gate V}

structure Tags (V : Type) where
  src : V → V
  row : V → V
  mask : V → V → Bool

structure Schedule (R C : List V) (m : V → V) (a : Tags V)
    (ys : List (Gate V)) : Prop where
  order : ys.Pairwise Before
  cols : ∀ p ∈ ys, p.row ∉ C
  rows : ∀ p ∈ ys, p.col ∉ R
  key : ∀ p ∈ ys, a.row p.row = p.col
  mark : ∀ p ∈ ys, a.mask p.row = p.mark
  fromRow : ∀ p ∈ ys, a.src p.row ∈ R
  cross : ∀ p ∈ ys, p.mark (a.src p.row) = true ∧ p.mark (m (a.src p.row)) = false

theorem side_order (b : Before p q) {x y : V} (h : p.mark x = true ∧ p.mark y = false)
    (k : q.mark x = true ∧ q.mark y = false) :
    (∀ i, p.mark i = true → q.mark i = true) ∨ (∀ i, q.mark i = true → p.mark i = true) := by
  cases e : p.tipRow
  · right
    intro i hi
    cases t : p.mark i
    · have w := b.same i y (.inl (t.trans e.symm)) (.inl (h.2.trans e.symm))
      rw [hi,k.2] at w
      contradiction
    · rfl
  · left
    intro i hi
    exact (b.same i x (.inl (hi.trans e.symm)) (.inl (h.1.trans e.symm))).trans k.1

theorem ordered_pair (o : ys.Pairwise Before) (u : p ∈ ys) (v : q ∈ ys) (d : p.row ≠ q.row) :
    Before p q ∨ Before q p := by
  induction ys with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp u with h|h <;> rcases List.mem_cons.mp v with k|k
    · subst p; subst q; contradiction
    · subst p; exact .inl (first q k)
    · subst q; exact .inr (first p h)
    · exact ih rest h k

variable [DecidableEq V] (a : Tags V)

def write (a : Tags V) (m : V → V) (M : V → V → F) (p : Gate V) (i j : V) : F :=
  if i = p.col then if p.mark j then 0 else M (a.src p.row) j
  else if j = p.row then if p.mark i then M i (m (a.src p.row)) else 0
  else M i j

def build (a : Tags V) (m : V → V) (M : V → V → F) (ys : List (Gate V)) := ys.foldl (write a m) M

theorem keep (a : Tags V) (m : V → V) (M : V → V → F) (i j : V)
    (ri : ∀ p ∈ ys, i ≠ p.col) (cj : ∀ p ∈ ys, j ≠ p.row) : build a m M ys i j = M i j := by
  induction ys generalizing M with
  | nil => rfl
  | cons p ps ih =>
    change build a m (write a m M p) ps i j = M i j
    rw [ih _ (fun t h => ri t (by simp [h])) (fun t h => cj t (by simp [h])),
      write,if_neg (ri _ List.mem_cons_self),if_neg (cj _ List.mem_cons_self)]

variable {a} (s : Schedule R C m a ys)
omit [DecidableEq V] in
theorem shorten (s : Schedule R C m a (p::ys)) : Schedule R C m a ys where
  order := (List.pairwise_cons.mp s.order).2
  cols := fun q h => s.cols q (List.mem_cons_of_mem p h)
  rows := fun q h => s.rows q (List.mem_cons_of_mem p h)
  key := fun q h => s.key q (List.mem_cons_of_mem p h)
  mark := fun q h => s.mark q (List.mem_cons_of_mem p h)
  fromRow := fun q h => s.fromRow q (List.mem_cons_of_mem p h)
  cross := fun q h => s.cross q (List.mem_cons_of_mem p h)

def FC (a : Tags V) (m : V → V) (M : V → V → F) (p : Gate V) (i : V) :=
  M i p.row = if p.mark i then M i (m (a.src p.row)) else 0
def FR (a : Tags V) (M : V → V → F) (p : Gate V) (j : V) :=
  M p.col j = if p.mark j then 0 else M (a.src p.row) j

include s
theorem column (dest : m (a.src p.row) ∈ C) (hp : p ∈ ys) {i : V} (hi : i ∈ R) :
    FC a m (build a m M ys) p i := by
  have aux : ∀ (l : List (Gate V)) (P : V → V → F), Schedule R C m a l →
      p ∈ l → FC a m (build a m P l) p i := by
    have hy := dest
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      intro P t h
      rcases List.mem_cons.mp h with e|e
      · subst q
        have r : ∀ q ∈ p::qs, i ≠ q.col := fun q h e => t.rows q h (e ▸ hi)
        have c : ∀ q ∈ qs, p.row ≠ q.row :=
          fun q h => Ne.symm ((List.pairwise_cons.mp t.order).1 q h).row
        have d : ∀ q ∈ p::qs, m (a.src p.row) ≠ q.row :=
          fun q h e => t.cols q h (e ▸ hy)
        unfold FC
        rw [keep _ _ _ _ _ r d]
        change build a m (write a m P p) qs i p.row = _
        rw [keep _ _ _ _ _ (fun q h => r q (by simp [h])) c,write,if_neg (r p (by simp)),if_pos rfl]
      · exact ih (write a m P q) (shorten t) e
  exact aux _ _ s hp

theorem line (hp : p ∈ ys) {j : V} (hj : j ∈ C) : FR a (build a m M ys) p j := by
  have aux : ∀ (l : List (Gate V)) (P : V → V → F), Schedule R C m a l →
      p ∈ l → FR a (build a m P l) p j := by
    have hy := s.fromRow p hp
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      intro P t h
      rcases List.mem_cons.mp h with e|e
      · subst q
        have r : ∀ q ∈ qs, p.col ≠ q.col :=
          fun q h => Ne.symm ((List.pairwise_cons.mp t.order).1 q h).col
        have c : ∀ q ∈ p::qs, j ≠ q.row := fun q h e => t.cols q h (e ▸ hj)
        have d : ∀ q ∈ p::qs, a.src p.row ≠ q.col :=
          fun q h e => t.rows q h (e ▸ hy)
        unfold FR
        rw [keep _ _ _ _ _ d c]
        change build a m (write a m P p) qs p.col j = _
        rw [keep _ _ _ _ _ r (fun q h => c q (by simp [h])),write,if_pos rfl]
      · exact ih (write a m P q) (shorten t) e
  exact aux _ _ s hp

theorem corner (M : V → V → F) (hp : p ∈ ys) : build a m M ys p.col p.row = 0 := by
  induction ys generalizing M with
  | nil => contradiction
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with e|e
    · subst q
      have b := (List.pairwise_cons.mp s.order).1
      change build a m (write a m M p) qs p.col p.row = _
      rw [keep _ _ _ _ _ (fun q h => Ne.symm (b q h).col)
        (fun q h => Ne.symm (b q h).row),write,if_pos rfl,if_pos p.mr]
    · exact ih (shorten s) (write a m M q) e

omit s [DecidableEq V] in
theorem advance (s : Schedule R C m a (p::ys)) : Schedule (p.col::R) (p.row::C) m a ys where
  order := (List.pairwise_cons.mp s.order).2
  cols := fun q h t => (shorten s).cols q h
    ((List.mem_cons.mp t).resolve_left ((List.pairwise_cons.mp s.order).1 q h).row)
  rows := fun q h t => (shorten s).rows q h
    ((List.mem_cons.mp t).resolve_left ((List.pairwise_cons.mp s.order).1 q h).col)
  key := (shorten s).key
  mark := (shorten s).mark
  fromRow := fun q h => List.mem_cons_of_mem _ ((shorten s).fromRow q h)
  cross := (shorten s).cross

theorem between (M : V → V → F) (hp : p ∈ ys) (hq : q ∈ ys) (ne : p.row ≠ q.row)
    (dest : m (a.src q.row) ∈ C) :
    FC a m (build a m M ys) q p.col ∨ FR a (build a m M ys) p q.row := by
  induction ys generalizing M with
  | nil => contradiction
  | cons t l ih =>
    rcases List.mem_cons.mp hp with h|h <;> rcases List.mem_cons.mp hq with k|k
    · subst p; subst q; contradiction
    · subst t
      exact .inl (column (M:=write a m M p) (advance s)
        (List.mem_cons_of_mem _ dest) k List.mem_cons_self)
    · subst t
      exact .inr (line (M:=write a m M q) (advance s) h List.mem_cons_self)
    · exact ih (shorten s) (write a m M t) h k

omit s [DecidableEq V] in
theorem distant (b : Before p q) : p.mark q.row = p.mark q.col := by
  have x := b.outR
  have y := b.outC
  unfold inside at x y
  cases e : p.tipRow <;> simp [e] at x y <;> rw [x,y]

def copies (t : Schedule R C m a ys) (pair : Pair M R C m) :
    Copies (build a m M ys) R C (ys.map Gate.row) m where
  row := a.row
  src := a.src
  U := a.mask
  start := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    exact t.fromRow _ hq
  crosses := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    rw [t.mark _ hq]; exact t.cross _ hq
  newPair := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    rw [t.mark _ hq,t.key _ hq]; exact ⟨q.mr,q.mc⟩
  together := by
    intro j hj k hk ne
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    rw [t.key _ hp,t.mark _ hq]
    rcases ordered_pair t.order hp hq ne with b|b
    · exact b.same _ _ (.inr (.inl rfl)) (.inr (.inr rfl))
    · exact distant b
  comparable := by
    intro j hj k hk he
    by_cases e : j = k
    · subst k; exact .inl (fun _ h => h)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    have cp := t.cross p hp
    have cq := t.cross q hq
    rw [he] at cp
    unfold leSide
    rw [t.mark p hp,t.mark q hq]
    rcases ordered_pair t.order hp hq e with b|b
    · exact side_order b cp cq
    · exact (side_order b cq cp).symm
  colCopy := by
    intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    rw [t.mark _ hp]
    exact column t (pair.row _ (t.fromRow _ hp)).1 hp hi
  rowCopy := by
    intro j hj i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    rw [t.key _ hp,t.mark _ hp]
    exact line t hp hi
  zero := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    rw [t.key _ hp]
    exact corner t M hp
  later := by
    intro j hj k hk ne
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    rw [t.mark _ hp,t.mark _ hq,t.key _ hp]
    exact between t M hp hq ne (pair.row _ (t.fromRow _ hq)).1

theorem same (M : V → V → F) : ParityAugment.Same M (build a m M ys) R C :=
  fun _ hi _ hj => (keep _ _ _ _ _ (fun p hp ne => s.rows p hp (ne ▸ hi))
    (fun p hp ne => s.cols p hp (ne ▸ hj))).symm

#print axioms side_order
#print axioms ordered_pair
#print axioms keep
#print axioms shorten
#print axioms column
#print axioms line
#print axioms corner
#print axioms advance
#print axioms between
#print axioms distant
#print axioms same
end ParityInstall
