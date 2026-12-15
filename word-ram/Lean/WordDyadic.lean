import WordTreeBuild

/-! Contiguous DFS intervals and sparse canonical complements for a
laminar-mask lookup. The represented interval is half-open. -/
namespace WordDyadic

theorem dfs_contiguous {t : WordTree.Tree} {k : Nat} {xs : List Nat}
    (mem : (k,xs) ∈ WordTree.families t) :
    ∃ before after, WordTree.leaves t = before ++ xs ++ after := by
  induction t with
  | leaf i => simp [WordTree.families] at mem
  | wrap j t ih =>
    rw [WordTree.families,List.mem_cons] at mem
    rcases mem with eq|h
    · have hz := congrArg Prod.snd eq
      exact ⟨[],[],by simpa only [WordTree.leaves,List.nil_append,List.append_nil] using hz.symm⟩
    exact ih h
  | join l r il ir =>
    rw [WordTree.families,List.mem_append] at mem
    rcases mem with h|h
    · obtain ⟨a,b,p⟩ := il h
      exact ⟨a,b++WordTree.leaves r,by simp [WordTree.leaves,p,List.append_assoc]⟩
    · obtain ⟨a,b,p⟩ := ir h
      exact ⟨WordTree.leaves l++a,b,by simp [WordTree.leaves,p,List.append_assoc]⟩

theorem mask_interval {S : WordTree.Masks} {tip : Nat → Nat}
    {cs xs : List Nat} {t : WordTree.Tree} {k : Nat}
    (tree : WordTree.Local S tip cs xs t) (mk : k ∈ cs)
    (nonempty : WordTree.hit S k xs) :
    ∃ before middle after,
      WordTree.leaves t = before ++ middle ++ after ∧ middle.Perm (WordTree.sub S xs k) := by
  obtain ⟨middle,mem,p⟩ := tree.group k mk nonempty
  obtain ⟨before,after,e⟩ := dfs_contiguous mem
  exact ⟨before,middle,after,e,p⟩

/-- Retaining one representative per tag and relabelling it preserves
the interval shape. Whether a cut is saturated on tag pairs is a separate
source-level invariant, not assumed by this filter operation. -/
theorem filtered_mask_interval {S : WordTree.Masks} {tip : Nat → Nat}
    {cs xs : List Nat} {t : WordTree.Tree} {k : Nat} {A : Type}
    (tree : WordTree.Local S tip cs xs t) (mk : k ∈ cs)
    (nonempty : WordTree.hit S k xs) (keep : Nat → Bool) (label : Nat → A) :
    ∃ before middle after,
      ((WordTree.leaves t).filter keep).map label = before ++ middle ++ after ∧
      middle.Perm ((((WordTree.sub S xs k).filter keep)).map label) := by
  obtain ⟨a,b,c,e,perm⟩ := mask_interval tree mk nonempty
  refine ⟨(a.filter keep).map label,(b.filter keep).map label,(c.filter keep).map label,?_,?_⟩
  · simp only [e,List.filter_append,List.map_append]
  exact (perm.filter keep).map label

structure Piece where
  start : Nat
  height : Nat

def Piece.has (p : Piece) (i : Nat) : Prop :=
  p.start ≤ i ∧ i < p.start + 2^p.height

def covered (ps : List Piece) (i : Nat) : Prop := ∃ p ∈ ps, p.has i

def pref : Nat → Nat → Nat → List Piece
  | 0,b,q => if b < q then [⟨b,0⟩] else []
  | d+1,b,q =>
    let mid := b + 2^d
    if q ≤ mid then pref d b q
    else ⟨b,d⟩ :: pref d mid q

def suffix : Nat → Nat → Nat → List Piece
  | 0,b,q => if q ≤ b then [⟨b,0⟩] else []
  | d+1,b,q =>
    let mid := b + 2^d
    if mid ≤ q then suffix d mid q
    else ⟨mid,d⟩ :: suffix d b q

theorem covered_cons (p : Piece) (ps : List Piece) (i : Nat) :
    covered (p::ps) i ↔ p.has i ∨ covered ps i := by
  simp only [covered,List.mem_cons]
  constructor
  · rintro ⟨a,⟨rfl⟩|m,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,m,h⟩
  · rintro (h|⟨a,m,h⟩)
    · exact ⟨p,Or.inl rfl,h⟩
    · exact ⟨a,Or.inr m,h⟩

theorem prefix_exact (d b q i : Nat) :
    covered (pref d b q) i ↔ b ≤ i ∧ i < b+2^d ∧ i < q := by
  induction d generalizing b with
  | zero =>
    simp only [pref,Nat.pow_zero]
    split
    · rw [covered_cons]
      simp only [covered,List.not_mem_nil,false_and,exists_false,or_false,Piece.has,Nat.pow_zero]
      omega
    · simp only [covered,List.not_mem_nil,false_and,exists_false]
      constructor
      · intro h; contradiction
      · rintro ⟨hi,cap,e'⟩; omega
  | succ d ih =>
    rw [pref,Nat.pow_succ]
    split
    · rw [ih]
      omega
    · rw [covered_cons,ih]
      change (b ≤ i ∧ i < b+2^d) ∨
        (b+2^d ≤ i ∧ i < b+2^d+2^d ∧ i < q) ↔ _
      omega

theorem suffix_exact (d b q i : Nat) :
    covered (suffix d b q) i ↔ b ≤ i ∧ i < b+2^d ∧ q ≤ i := by
  induction d generalizing b with
  | zero =>
    simp only [suffix,Nat.pow_zero]
    split
    · rw [covered_cons]
      simp only [covered,List.not_mem_nil,false_and,exists_false,or_false,Piece.has,Nat.pow_zero]
      omega
    · simp only [covered,List.not_mem_nil,false_and,exists_false]
      constructor
      · intro h; contradiction
      · rintro ⟨hi,cap,e'⟩; omega
  | succ d ih =>
    rw [suffix,Nat.pow_succ]
    split
    · rw [ih]
      omega
    · rw [covered_cons,ih]
      change (b+2^d ≤ i ∧ i < b+2^d+2^d) ∨
        (b ≤ i ∧ i < b+2^d ∧ q ≤ i) ↔ _
      omega

/-- Number of pieces at a height. At each recursive step there is only one recursive call. -/
theorem prefix_total (d b q : Nat) : (pref d b q).length ≤ d+1 := by
  induction d generalizing b with
  | zero => unfold pref; split <;> simp
  | succ d ih =>
    rw [pref]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.succ_le_succ (ih _)

theorem suffix_total (d b q : Nat) : (suffix d b q).length ≤ d+1 := by
  induction d generalizing b with
  | zero => unfold suffix; split <;> simp
  | succ d ih =>
    rw [suffix]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.succ_le_succ (ih _)

def outside (d b lo hi : Nat) : List Piece := pref d b lo ++ suffix d b hi

theorem outside_exact (d b lo hi i : Nat) :
    covered (outside d b lo hi) i ↔ b ≤ i ∧ i < b+2^d ∧ (i < lo ∨ hi ≤ i) := by
  have e : covered (outside d b lo hi) i ↔
      covered (pref d b lo) i ∨ covered (suffix d b hi) i := by
    simp [outside,covered,List.mem_append,or_and_right,exists_or]
  rw [e,prefix_exact,suffix_exact]
  omega

theorem outside_total (d b lo hi : Nat) : (outside d b lo hi).length ≤ 2*(d+1) := by
  simp only [outside,List.length_append]
  have x := prefix_total d b lo
  have y := suffix_total d b hi
  omega

theorem pref_height {d b q : Nat} {p : Piece} (mem : p ∈ pref d b q) :
    p.height < d ∨ (d = 0 ∧ p.height = 0) := by
  induction d generalizing b with
  | zero =>
    right; refine ⟨rfl,?_⟩
    first | unfold pref at mem | unfold suffix at mem
    split at mem <;> simp_all
  | succ d ih =>
    rw [pref] at mem
    split at mem
    · have e := ih mem
      omega
    · rcases List.mem_cons.mp mem with rfl|h
      · simp
      · have e := ih h
        omega

theorem suff_height {d b q : Nat} {p : Piece} (mem : p ∈ suffix d b q) :
    p.height < d ∨ (d = 0 ∧ p.height = 0) := by
  induction d generalizing b with
  | zero =>
    right; refine ⟨rfl,?_⟩
    first | unfold pref at mem | unfold suffix at mem
    split at mem <;> simp_all
  | succ d ih =>
    rw [suffix] at mem
    split at mem
    · have e := ih mem
      omega
    · rcases List.mem_cons.mp mem with rfl|h
      · simp
      · have e := ih h
        omega

def atHeight (j : Nat) (p : Piece) : Bool := decide (p.height = j)

theorem pref_level (d b q j : Nat) : (pref d b q).countP (atHeight j) ≤ 2 := by
  induction d generalizing b with
  | zero => have e := prefix_total 0 b q; exact Nat.le_trans List.countP_le_length (by omega)
  | succ d ih =>
    rw [pref]
    split
    · exact ih _
    · rw [List.countP_cons]
      by_cases e : d = j
      · subst j
        by_cases dz : d = 0
        · subst d
          have e := prefix_total 0 (b+2^0) q
          have g := @List.countP_le_length Piece (atHeight 0) (pref 0 (b+2^0) q)
          simp only [atHeight,decide_true,ite_true]
          omega
        have z : (pref d (b+2^d) q).countP (atHeight d) = 0 := by
          rw [List.countP_eq_zero]
          intro p pm ph
          have e := pref_height pm
          have h : p.height = d := of_decide_eq_true ph
          omega
        rw [z]
        simp [atHeight]
      · simpa [atHeight,e] using ih (b+2^d)

theorem suff_level (d b q j : Nat) : (suffix d b q).countP (atHeight j) ≤ 2 := by
  induction d generalizing b with
  | zero => have e := suffix_total 0 b q; exact Nat.le_trans List.countP_le_length (by omega)
  | succ d ih =>
    rw [suffix]
    split
    · exact ih _
    · rw [List.countP_cons]
      by_cases e : d = j
      · subst j
        by_cases dz : d = 0
        · subst d
          have e := suffix_total 0 b q
          have g := @List.countP_le_length Piece (atHeight 0) (suffix 0 b q)
          simp only [atHeight,decide_true,ite_true]
          omega
        have z : (suffix d b q).countP (atHeight d) = 0 := by
          rw [List.countP_eq_zero]
          intro p pm ph
          have e := suff_height pm
          have h : p.height = d := of_decide_eq_true ph
          omega
        rw [z]
        simp [atHeight]
      · simpa [atHeight,e] using ih b

theorem outside_level (d b lo hi j : Nat) :
    (outside d b lo hi).countP (atHeight j) ≤ 4 := by
  simp only [outside,List.countP_append]
  have x := pref_level d b lo j
  have y := suff_level d b hi j
  omega

def disjoint (a b : Piece) : Prop := ∀ i, a.has i → b.has i → False

theorem prefix_pairwise (d b q : Nat) : (pref d b q).Pairwise disjoint := by
  induction d generalizing b with
  | zero => rw [pref]; split <;> simp
  | succ d ih =>
    rw [pref]
    split
    · exact ih _
    · rw [List.pairwise_cons]
      refine ⟨?_,ih _⟩
      intro p pm i hl hr
      have right := (prefix_exact d (b+2^d) q i).mp ⟨p,pm,hr⟩
      change b ≤ i ∧ i < b+2^d at hl
      omega

theorem suffix_pairwise (d b q : Nat) : (suffix d b q).Pairwise disjoint := by
  induction d generalizing b with
  | zero => rw [suffix]; split <;> simp
  | succ d ih =>
    rw [suffix]
    split
    · exact ih _
    · rw [List.pairwise_cons]
      refine ⟨?_,ih _⟩
      intro p pm i hr hl
      have left := (suffix_exact d b q i).mp ⟨p,pm,hl⟩
      change b+2^d ≤ i ∧ i < b+2^d+2^d at hr
      omega

theorem outside_pairwise {d b lo hi : Nat} (ok : lo ≤ hi) :
    (outside d b lo hi).Pairwise disjoint := by
  rw [outside,List.pairwise_append]
  refine ⟨prefix_pairwise d b lo,suffix_pairwise d b hi,?_⟩
  intro p mp q mq i hp hq
  have low := (prefix_exact d b lo i).mp ⟨p,mp,hp⟩
  have high := (suffix_exact d b hi i).mp ⟨q,mq,hq⟩
  omega

def aligned (b : Nat) (p : Piece) : Prop := ∃ k, p.start = b+2^p.height*k

theorem aligned_shift {b d : Nat} {p : Piece} (h : p.height ≤ d)
    (e : aligned (b+2^d) p) : aligned b p := by
  obtain ⟨k,x⟩ := e
  refine ⟨2^(d-p.height)+k,?_⟩
  rw [Nat.mul_add,←Nat.pow_add,Nat.add_sub_of_le h]
  simpa only [Nat.add_assoc] using x

theorem pref_aligned {d b q : Nat} {p : Piece} (m : p∈pref d b q) :
    aligned b p := by
  induction d generalizing b with
  | zero =>
    rw [pref] at m
    split at m
    · rcases List.mem_singleton.mp m with rfl
      exact ⟨0,by simp⟩
    · contradiction
  | succ d ih =>
    rw [pref] at m
    split at m
    · exact ih m
    · rcases List.mem_cons.mp m with rfl|m
      · exact ⟨0,by simp⟩
      · have h := pref_height m
        exact aligned_shift (by omega) (ih m)

theorem suff_aligned {d b q : Nat} {p : Piece} (m : p∈suffix d b q) :
    aligned b p := by
  induction d generalizing b with
  | zero =>
    rw [suffix] at m
    split at m
    · rcases List.mem_singleton.mp m with rfl
      exact ⟨0,by simp⟩
    · contradiction
  | succ d ih =>
    rw [suffix] at m
    split at m
    · have h := suff_height m
      exact aligned_shift (by omega) (ih m)
    · rcases List.mem_cons.mp m with rfl|m
      · exact ⟨1,by simp⟩
      · exact ih m

theorem outside_aligned {d b lo hi : Nat} {p : Piece} (m : p∈outside d b lo hi) :
    aligned b p := by
  rw [outside,List.mem_append] at m
  exact m.elim pref_aligned suff_aligned

#print axioms outside_pairwise
#print axioms outside_aligned
#print axioms outside_level
#print axioms mask_interval
#print axioms outside_exact
#print axioms outside_total
end WordDyadic
