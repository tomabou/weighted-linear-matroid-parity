import FiveScan

/-! In a signed search, a cap may pre-empt even the first probe. An
uncapped stream with a strict cutoff on the winning head has exactly
the capped stream as its prefix, including stable ordering of ties. -/
namespace PortChart.Cutoff
open Lean.Grind FiveScan FiveScanTree
variable {A P F V K : Type} [LE P] [DecidableLE P] [Std.IsLinearOrder P]
    [IntModule P] [DecidableEq K]

def before (p : Option P) (h : P) : Bool :=
  match p with
  | none => true
  | some c => decide (¬ c ≤ h)

set_option linter.unusedSectionVars false
theorem lower {p : Option P} {h k : P} (a : h ≤ k) (b : before p k=true) :
    before p h=true := by
  cases p with
  | none => rfl
  | some p =>
    exact decide_eq_true (fun u : p≤h => of_decide_eq_true b (Std.le_trans u a))

set_option linter.unusedSectionVars false

theorem parts (r : A → A → Prop) (cmp : A → A → Bool) (xs ys:List A)
    (h : (xs.merge ys cmp).Pairwise r) : xs.Pairwise r ∧ ys.Pairwise r := by
  induction xs generalizing ys with
  | nil => exact ⟨.nil,by simpa using h⟩
  | cons x xs ih =>
    induction ys with
    | nil => exact ⟨by simpa using h,.nil⟩
    | cons y ys jh =>
      by_cases d : cmp x y=true
      · rw [List.cons_merge_cons_pos _ _ _ d,List.pairwise_cons] at h
        have a := ih _ h.2
        exact ⟨List.pairwise_cons.mpr ⟨fun i m=>h.1 _ ((List.merge_perm_append cmp).mem_iff.mpr
          (List.mem_append_left _ m)),a.1⟩,a.2⟩
      rw [List.cons_merge_cons_neg _ _ _ d,List.pairwise_cons] at h
      have a := jh h.2
      exact ⟨a.1,List.pairwise_cons.mpr ⟨fun i m=>h.1 _ ((List.merge_perm_append cmp).mem_iff.mpr
          (List.mem_append_right _ m)),a.2⟩⟩

theorem afterEnd (f : A → P) (c : Option P) {x : A} {xs : List A}
    (h : (x::xs).Pairwise (fun i j => f i ≤ f j))
    (off : ¬before c (f x)=true) :
    (x::xs).filter (fun y=>before c (f y))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro y m
  rcases List.mem_cons.mp m with rfl | my
  · exact off
  exact fun e=>off (lower ((List.pairwise_cons.mp h).1 _ my) e)

theorem filteredMerge (f : A → P) (c : Option P) (xs ys : List A)
    (u: xs.Pairwise (fun i j => f i ≤ f j))
    (v: ys.Pairwise (fun i j => f i ≤ f j)) :
    let cmp := fun i j => decide (f i ≤ f j)
    let test := fun i => before c (f i)
    (xs.merge ys cmp).filter test = (xs.filter test).merge (ys.filter test) cmp := by
  dsimp only
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    induction ys with
    | nil => simp
    | cons y ys jh =>
      by_cases d : f x ≤ f y
      · rw [List.cons_merge_cons_pos _ _ _ (decide_eq_true d),List.filter_cons,ih _ u.tail v]
        by_cases hx : before c (f x)=true
        · rw [ite_eq_left hx,List.filter_cons_of_pos (p:=fun i=>before c (f i)) hx]
          by_cases hy : before c (f y)=true
          · rw [List.filter_cons_of_pos (p:=fun i=>before c (f i)) hy,List.cons_merge_cons_pos _ _ _ (decide_eq_true d)]
          · rw [afterEnd f c v hy];simp
        · rw [ite_eq_right hx,List.filter_cons_of_neg (p:=fun i=>before c (f i)) hx]
      · have nd : ¬decide (f x ≤ f y)=true:=fun e=>d (of_decide_eq_true e)
        rw [List.cons_merge_cons_neg _ _ _ nd,List.filter_cons,jh v.tail]
        by_cases hy : before c (f y)=true
        · rw [ite_eq_left hy,List.filter_cons_of_pos (p:=fun i=>before c (f i)) hy]
          by_cases hx : before c (f x)=true
          · rw [List.filter_cons_of_pos (p:=fun i=>before c (f i)) hx,List.cons_merge_cons_neg _ _ _ nd]
          · rw [afterEnd f c u hx,List.nil_merge,List.nil_merge]
        · rw [ite_eq_right hy,List.filter_cons_of_neg (p:=fun i=>before c (f i)) hy]

def capped (a : Task V K P F) (c : Option P) : Task V K P F := {a with cap := c}

theorem streamCut (a : Task V K P F) (c : Option P) (s : Lane V) :
    stream (capped a c) s =
      (stream (capped a none) s).filter (fun i => before c (due a i)) := by
  unfold stream
  rw [List.filter_filter]
  congr 1
  funext e
  simp only [eligible,capped,below, Bool.and_true]
  rw [Bool.and_comm];cases c <;> rfl

theorem modelCut (a : Task V K P F) (c : Option P) (n : Nat) (ls : List (Lane V))
    (h:(model (earlier a) (stream (capped a none)) (build (earlier a) (next (capped a none)) n ls)).Pairwise
      (fun i j=>due a i≤due a j)) :
    model (earlier a) (stream (capped a c)) (build (earlier a) (next (capped a c)) n ls) =
    (model (earlier a) (stream (capped a none)) (build (earlier a) (next (capped a none)) n ls)).filter
      (fun i => before c (due a i)) := by
  induction n generalizing ls with
  | zero =>
    cases ls with
    | nil => rfl
    | cons s ls =>
      simp only [build,List.head?_cons,Option.bind_some,model]
      rw [cursor _ s,cursor _ s]
      exact streamCut a c s
  | succ n ih =>
    rw [build,build]
    simp only [join,model]
    rw [build,join,model] at h
    have b := parts _ _ _ _ h
    rw [ih _ b.1,ih _ b.2]
    exact (filteredMerge (due a) c _ _ b.1 b.2).symm

variable [LT P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem orderCut (a : Task V K P F) (c : Option P) :
    order (capped a c) = (order (capped a none)).filter (fun i => before c (due a i)) :=
  modelCut a c (levels a) (lanes a) (FiveScan.sorted (capped a none))


#print axioms parts
#print axioms afterEnd
#print axioms lower
#print axioms filteredMerge
#print axioms streamCut
#print axioms modelCut
#print axioms orderCut
end PortChart.Cutoff
