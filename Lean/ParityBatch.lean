import ParityInstall

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
An exact divide-and-conquer implementation at the level of matrix products.
A node sees only the rows and columns requested by its leaves.
Each leaf emits two outer products on the full coordinate space.
-/
namespace ParityBatch
open Lean.Grind ParityInstall ParityPeelPass ParityInsertFlow
variable {V F : Type} [Field F] [DecidableEq V]

inductive Job (V : Type) where
  | copy (a : Tags V) (m : V → V) (p : Gate V)
  | repair (p : Gate V)

abbrev Term (V F : Type) := (V → F) × (V → F)
abbrev Table (V F : Type) := V → V → F
def touch : Job V → List V × List V
  | .copy a m p => ([a.src p.row,p.col],[m (a.src p.row),p.row])
  | .repair p => ([p.row],[p.col])

def step (M : Table V F) : Job V → Table V F
  | .copy a m p => write a m M p
  | .repair p => fix M p

def emit (M : Table V F) : Job V → List (Term V F)
  | .copy a m p =>
    [(fun i => if i = p.col then 1 else 0,
      fun j => (if p.mark j then 0 else M (a.src p.row) j) - M p.col j),
     (fun i => if i = p.col then 0 else
        (if p.mark i then M i (m (a.src p.row)) else 0) - M i p.row,
      fun j => if j = p.row then 1 else 0)]
  | .repair p =>
    [(fun i => -coeffR M p i, M p.row),
     (fun i => -(M i p.col - coeffR M p i * M p.row p.col), coeffC M p)]

def applyTerms (M : Table V F) (a : List (Term V F)) (i j : V) :=
  M i j + (a.map (fun v => v.1 i * v.2 j)).sum

omit [DecidableEq V] in
theorem append_terms (M : Table V F) (a b : List (Term V F)) :
    applyTerms M (a++b) = applyTerms (applyTerms M a) b := by
  funext i j
  have ss (x y : List F) : (x++y).sum = x.sum + y.sum := by
    induction x with
    | nil => simp only [List.nil_append,List.sum_nil]; grind
    | cons i xs ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons]; grind
  rw [applyTerms,List.map_append,ss,applyTerms,applyTerms]; grind

theorem single (M : Table V F) (p : Job V) : applyTerms M (emit M p) = step M p := by
  funext i j
  cases p with
  | copy a m p =>
    simp only [applyTerms,emit,step,write,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    by_cases h : i = p.col <;> by_cases t : j = p.row <;> simp only [h,t,↓reduceIte] <;> grind
  | repair p =>
    simp only [applyTerms,emit,step,fix,rows,cols,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

def readAt (ps : List (Job V)) (i j : V) : Prop :=
  ∃ p ∈ ps, i ∈ (touch p).1 ∨ j ∈ (touch p).2

instance panelDec (ps : List (Job V)) (i j : V) : Decidable (readAt ps i j) := by
  unfold readAt; infer_instance

def restrict (ps : List (Job V)) (M : Table V F) (i j : V) := if readAt ps i j then M i j else 0

theorem locality (M N : Table V F) (p : Job V)
    (eq : ∀ i j, i ∈ (touch p).1 ∨ j ∈ (touch p).2 → M i j = N i j) :
    emit M p = emit N p := by
  cases p with
  | copy a m p =>
    have x : M (a.src p.row) = N (a.src p.row) := funext fun j => eq _ _ (by simp [touch])
    have y : M p.col = N p.col := funext fun j => eq _ _ (by simp [touch])
    have u : ∀ i, M i (m (a.src p.row)) = N i (m (a.src p.row)) := fun i => eq _ _ (by simp [touch])
    have v : ∀ i, M i p.row = N i p.row := fun i => eq _ _ (by simp [touch])
    simp only [emit,x,y,u,v]
  | repair p =>
    have x : M p.row = N p.row := funext fun j => eq _ _ (by simp [touch])
    have y : ∀ i, M i p.col = N i p.col := fun i => eq _ _ (by simp [touch])
    have c : coeffC M p = coeffC N p := by funext i; simp only [coeffC,x]
    simp only [emit,coeffR,c,x,y]

inductive Tree (V : Type) where
  | empty
  | leaf (p : Job V)
  | join (l r : Tree V)

def list : Tree V → List (Job V)
  | .empty => []
  | .leaf p => [p]
  | .join l r => list l ++ list r

def factors : Tree V → Table V F → List (Term V F)
  | .empty, _ => []
  | .leaf p, M => emit M p
  | .join l r, M =>
    let a := factors l (restrict (list l) M)
    a ++ factors r (restrict (list r) (applyTerms M a))

theorem exact_tree (t : Tree V) (M N : Table V F) (eq : ∀ i j, readAt (list t) i j → N i j = M i j) :
    applyTerms M (factors t N) = (list t).foldl step M ∧
      (factors t N).length = 2*(list t).length := by
  induction t generalizing M N with
  | empty =>
    constructor
    · funext i j; simp only [factors,list,List.foldl_nil,applyTerms,List.map_nil,List.sum_nil]; grind
    · rfl
  | leaf p =>
    rw [factors,locality N M p (fun i j e => eq i j ⟨p,List.mem_cons_self,e⟩)]
    exact ⟨single M p,by cases p <;> rfl⟩
  | join l r ih ir =>
    let a := factors l (restrict (list l) N)
    have left := ih M (restrict (list l) N) (by
      intro i j h
      rw [restrict,if_pos h]
      obtain ⟨p,hp,e⟩ := h
      exact eq i j ⟨p,List.mem_append.mpr (.inl hp),e⟩)
    have right := ir (applyTerms M a) (restrict (list r) (applyTerms N a)) (by
      intro i j h
      rw [restrict,if_pos h,applyTerms,applyTerms]
      obtain ⟨p,hp,e⟩ := h
      rw [eq i j ⟨p,List.mem_append.mpr (.inr hp),e⟩])
    dsimp only [a] at right
    rw [left.1] at right
    simp only [factors,list,append_terms,List.foldl_append,List.length_append,left.2,right.2,
      left.1,Nat.mul_add]
    exact ⟨right.1,trivial⟩

def divide (ps : List (Job V)) : Tree V :=
  if h : ps.length ≤ 1 then
    match ps with
    | [] => .empty
    | p::_ => .leaf p
  else
    .join (divide (ps.take (ps.length/2))) (divide (ps.drop (ps.length/2)))
termination_by ps.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

omit [DecidableEq V] in
theorem flatten (ps : List (Job V)) : list (divide ps) = ps := by
  induction ps using divide.induct with
  | case1 => simp [divide,list]
  | case2 p ps h => rw [divide,dif_pos h]; cases ps <;> simp_all [list]
  | case3 ps h l r =>
    rw [divide,dif_neg h,list,l,r,List.take_append_drop]

def bulk (M : Table V F) (ps : List (Job V)) :=
  applyTerms M (factors (divide ps) (restrict ps M))

theorem result (M : Table V F) (ps : List (Job V)) :
    bulk M ps = ps.foldl step M ∧ (factors (divide ps) (restrict ps M)).length = 2*ps.length := by
  have h := exact_tree (divide ps) M (restrict ps M)
  rw [flatten] at h
  exact h (fun _ _ e => if_pos e)

theorem install (M : Table V F) (a : Tags V) (m : V → V) (ys : List (Gate V)) :
    bulk M (ys.map (Job.copy a m)) = build a m M ys := by
  rw [(result _ _).1,List.foldl_map]; rfl

theorem restore (M : Table V F) (ps : List (Gate V)) :
    bulk M (ps.map Job.repair) = run M ps := by
  rw [(result _ _).1,List.foldl_map]
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih => exact ih (fix M p)

#print axioms append_terms
#print axioms single
#print axioms locality
#print axioms exact_tree
#print axioms flatten
#print axioms result
#print axioms install
#print axioms restore
end ParityBatch
