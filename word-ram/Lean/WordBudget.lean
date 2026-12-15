import WordGram

/-!
An algebraic budget for the comparison data structure. This is a count of
summands and table entries, conditional on a workload. It is independent of
the proof obligation that a parity-search round has such a workload.
-/
namespace WordBudget

def query (r w k : Nat) := r*(k*k) + k*w

-- Coordinates of one new label, off-diagonal entries, then diagonal.
def insert (n r m k : Nat) := n*k + r*(m*k + k*k)

-- One initialization or compaction of the coordinate and Gram arrays.
def copy (n r m : Nat) := n*m + r*(m*m)

def bill (n r w m k queries inserts scans : Nat) :=
  queries * query r w k + inserts * insert n r m k + scans * (n*k) + 2 * copy n r m

theorem scan_budget {K D B : Type}
    (V : K → D → Int) (cells : B → List D) (G : B → K → K → Int)
    (xs : WordGram.Terms K) (bs : List B) {w : Nat}
    (width : ∀ b ∈ bs, (cells b).length ≤ w) :
    (WordGram.scan V cells G xs bs).2 ≤ query bs.length w xs.length :=
  WordGram.scan_reads _ _ _ _ _ _ width

/-- n = number of coordinates, s = ceil(sqrt n), l absorbs polylogs.
No asymptotic hypothesis on l is needed in this statement. -/
theorem phase {n s l r w m k q i d : Nat}
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hl : 1 ≤ l)
    (blocks : r ≤ s) (width : w ≤ s)
    (labels : m ≤ n*l) (terms : k ≤ l)
    (queries : q ≤ n*n*l) (inserts : i ≤ n*l) (scans : d ≤ n*l) :
    bill n r w m k q i d ≤ 10 * (n*n*s*l*l*l) := by
  have lift (a b : Nat) (h : 1 ≤ b) : a ≤ a*b := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a h
  have lift' (a b : Nat) (h : 1 ≤ b) : a ≤ b*a := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a h
  have hq : query r w k ≤ s*(l*l) + s*(l*l) := by
    apply Nat.add_le_add (Nat.mul_le_mul blocks (Nat.mul_le_mul terms terms))
    rw [Nat.mul_comm k]
    exact Nat.mul_le_mul width (Nat.le_trans terms (lift _ _ hl))
  have hi : insert n r m k ≤ n*l + s*(n*l*l + n*l*l) := by
    exact Nat.add_le_add (Nat.mul_le_mul_left n terms)
      (Nat.mul_le_mul blocks (Nat.add_le_add (Nat.mul_le_mul labels terms)
        (Nat.mul_le_mul (Nat.le_trans terms (lift' l n hn)) terms)))
  have hc : copy n r m ≤ n*(n*l) + s*(n*l*(n*l)) := by
    exact Nat.add_le_add (Nat.mul_le_mul_left n labels)
      (Nat.mul_le_mul blocks (Nat.mul_le_mul labels labels))
  have hu : bill n r w m k q i d ≤
      n*n*l*(s*(l*l) + s*(l*l)) + n*l*(n*l + s*(n*l*l + n*l*l)) +
      n*l*(n*l) + 2*(n*(n*l) + s*(n*l*(n*l))) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul queries hq)
      (Nat.mul_le_mul inserts hi)) (Nat.mul_le_mul scans (Nat.mul_le_mul_left n terms)))
      (Nat.mul_le_mul_left 2 hc)
  let t := n*n*s*l*l*l
  have a : n*n*l*(s*(l*l)) = t := by unfold t; ac_rfl
  have b : n*l*(s*(n*l*l)) = t := by unfold t; ac_rfl
  have c : s*(n*l*(n*l)) ≤ t := by
    apply Nat.le_trans (lift _ _ hl)
    exact Nat.le_of_eq (by unfold t; ac_rfl)
  have e : n*l*(n*l) ≤ t := Nat.le_trans (lift' _ _ hs) c
  have f : n*(n*l) ≤ t := Nat.le_trans (Nat.mul_le_mul_right _ (lift n l hl)) e
  rw [Nat.mul_add (n*n*l), a, Nat.mul_add (n*l), Nat.mul_add s, Nat.mul_add (n*l) (s*_),
    b] at hu
  change _ ≤ 10*t
  omega

#print axioms phase
#print axioms scan_budget
end WordBudget
