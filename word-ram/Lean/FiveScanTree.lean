import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A cached tournament for a set of cursor streams. Internal nodes retain
one key. A pop changes one root-to-leaf path and asks just one cursor
for a new item. The merged lists in model are for verification only.
-/
namespace FiveScanTree
variable {A S : Type}

inductive Tree (A S : Type) where
  | leaf (v : Option (A × S))
  | node (key : Option A) (l r : Tree A S)

def top : Tree A S → Option A
  | .leaf v => v.map Prod.fst
  | .node k _ _ => k

def depth : Tree A S → Nat
  | .leaf _ => 0
  | .node _ l r => max (depth l) (depth r) + 1

variable (le : A → A → Bool) (next : S → Option (A × S)) (seq : S → List A)

def prefer : Option A → Option A → Bool
  | none, _ => false
  | some _, none => true
  | some a, some b => le a b

def join (l r : Tree A S) : Tree A S :=
  .node (if prefer le (top l) (top r) then top l else top r) l r

def pop : Tree A S → Tree A S × Nat
  | .leaf v => (.leaf (v.bind fun p => next p.2),1)
  | .node _ l r =>
    if prefer le (top l) (top r) then
      let p := pop l
      (join le p.1 r,p.2+1)
    else
      let p := pop r
      (join le l p.1,p.2+1)

def build : Nat → List S → Tree A S
  | 0, xs => .leaf (xs.head?.bind next)
  | k+1, xs =>
    let n := xs.length/2
    join le (build k (xs.take n)) (build k (xs.drop n))

def rest : Option (A × S) → List A
  | none => []
  | some (x,s) => x :: seq s

def Cursor := ∀ s, rest seq (next s) = seq s

def model : Tree A S → List A
  | .leaf v => rest seq v
  | .node _ l r => (model l).merge (model r) le

def Good : Tree A S → Prop
  | .leaf _ => True
  | .node k l r => Good l ∧ Good r ∧ k = ((model le seq l).merge (model le seq r) le).head?

theorem front {t : Tree A S} (h : Good le seq t) : top t = (model le seq t).head? := by
  cases t with
  | leaf v => cases v <;> rfl
  | node _ _ _ => exact h.2.2

theorem joined {l r : Tree A S} (hl : Good le seq l) (hr : Good le seq r) :
    Good le seq (join le l r) := by
  refine ⟨hl,hr,?_⟩
  rw [front le seq hl,front le seq hr]
  cases model le seq l with
  | nil => simp [prefer]
  | cons a xs =>
    cases model le seq r with
    | nil => simp [prefer]
    | cons b ys =>
      simp only [List.cons_merge_cons,prefer,List.head?_cons]
      split <;> simp_all

theorem serving (c : Cursor next seq) {t : Tree A S} (h : Good le seq t) :
    Good le seq (pop le next t).1 ∧ model le seq (pop le next t).1 = (model le seq t).tail ∧
    depth (pop le next t).1 = depth t ∧ (pop le next t).2 ≤ depth t + 1 := by
  induction t with
  | leaf v =>
    cases v with
    | none => exact ⟨trivial,rfl,rfl,Nat.le_refl _⟩
    | some p => exact ⟨trivial,c p.2,rfl,Nat.le_refl _⟩
  | node k l r il ir =>
    obtain ⟨hl,hr,_⟩ := h
    obtain ⟨gl,ml,dl,cl⟩ := il hl
    obtain ⟨gr,mr,dr,cr⟩ := ir hr
    rw [pop]
    split
    · rename_i left
      refine ⟨joined le seq gl hr,?_,?_,?_⟩
      · simp only [join,model,ml]
        rw [front le seq hl,front le seq hr] at left
        cases a : model le seq l <;> cases b : model le seq r <;>
          simp [a,b,prefer] at left <;> simp [left]
      · simp [depth,join,dl]
      · dsimp only [depth]; omega
    · rename_i right
      refine ⟨joined le seq hl gr,?_,?_,?_⟩
      · simp only [join,model,mr]
        rw [front le seq hl,front le seq hr] at right
        cases a : model le seq l <;> cases b : model le seq r <;>
          simp [a,b,prefer] at right <;> simp [right]
      · simp [depth,join,dr]
      · dsimp only [depth]; omega

theorem built (k : Nat) (xs : List S) :
    Good le seq (build le next k xs) ∧ depth (build le next k xs) = k := by
  induction k generalizing xs with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    rw [build]
    exact ⟨joined le seq (ih _).1 (ih _).1,by simp [depth,join,(ih _).2]⟩

theorem merged (c : Cursor next seq) (k : Nat) (xs : List S) (size : xs.length ≤ 2^k) :
    (model le seq (build le next k xs)).Perm (xs.flatMap seq) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .refl _
    | cons x xs =>
      have e : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons,Nat.pow_zero] at size; omega)
      subst xs
      simp [model,build,c x]
  | succ k ih =>
    rw [Nat.pow_succ] at size
    let i := xs.length/2
    have l := ih (xs.take i) (by simp [i]; omega)
    have r := ih (xs.drop i) (by simp [i]; omega)
    rw [build,join,model]
    have both := l.append r
    rw [←List.flatMap_append,List.take_append_drop] at both
    exact (List.merge_perm_append le).trans both

theorem sorted (c : Cursor next seq)
    (tr : ∀ a b d, le a b = true → le b d = true → le a d = true)
    (tot : ∀ a b, (le a b || le b a) = true) (k : Nat) (xs : List S)
    (ord : ∀ s ∈ xs, (seq s).Pairwise (fun a b => le a b = true)) :
    (model le seq (build le next k xs)).Pairwise (fun a b => le a b = true) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .nil
    | cons x xs => simpa [model,build,c x] using ord x List.mem_cons_self
  | succ k ih =>
    rw [build,join,model]
    apply List.pairwise_merge tr tot
    · exact ih _ (fun s m => ord s (List.mem_of_mem_take m))
    · exact ih _ (fun s m => ord s (List.mem_of_mem_drop m))

#print axioms front
#print axioms joined
#print axioms serving
#print axioms built
#print axioms merged
#print axioms sorted
end FiveScanTree
