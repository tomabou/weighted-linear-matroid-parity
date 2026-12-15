import WordAuditScan

/-! Price comparisons only. Selection, splitting and copying of identifiers
are not price comparisons. Merge and bisection expose their comparison
counts in the result, rather than bounding a supplied transcript. -/
namespace WordAudit
open Lean.Grind
set_option maxHeartbeats 2000000
variable {α β:Type}

def merge (le:α→α→Bool) : Nat→List α→List α→List α × Nat
  | 0,xs,ys => (xs++ys,0)
  | _+1,[],ys => (ys,0)
  | _+1,xs,[] => (xs,0)
  | d+1,x::xs,y::ys =>
    if le x y then
      let t:=merge le d xs (y::ys)
      (x::t.1,t.2+1)
    else
      let t:=merge le d (x::xs) ys
      (y::t.1,t.2+1)

theorem merged (le:α→α→Bool) (d:Nat) (xs ys:List α) (fit:xs.length+ys.length≤d) :
    (merge le d xs ys).1=xs.merge ys le ∧ (merge le d xs ys).2≤d := by
  induction d generalizing xs ys with
  | zero =>
    have hx:xs=[]:=List.length_eq_zero_iff.mp (by omega)
    have hy:ys=[]:=List.length_eq_zero_iff.mp (by omega)
    simp [hx,hy,merge]
  | succ d ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        simp only [List.length_cons] at fit
        rw [merge,List.merge]
        split
        · obtain ⟨h,n⟩:=ih xs (y::ys) (by rw [List.length_cons];omega)
          exact ⟨congrArg (List.cons x) h,Nat.succ_le_succ n⟩
        obtain ⟨h,n⟩:=ih (x::xs) ys (by rw [List.length_cons];omega)
        exact ⟨congrArg (List.cons y) h,Nat.succ_le_succ n⟩

def sort (le:α→α→Bool) : Nat→List α→List α × Nat
  | 0,xs => (xs,0)
  | d+1,xs =>
    let m:=xs.length/2
    let a:=sort le d (xs.take m)
    let b:=sort le d (xs.drop m)
    let c:=merge le xs.length a.1 b.1
    (c.1,a.2+b.2+c.2)

theorem sorted (le:α→α→Bool)
    (trans:∀ i j k,le i j→le j k→le i k) (total:∀ i j,le i j || le j i)
    (d:Nat) (xs:List α) (fit:xs.length≤2^d) :
    (sort le d xs).1.Perm xs ∧ (sort le d xs).1.Pairwise (fun i j=>le i j=true) ∧
      (sort le d xs).2≤xs.length*d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sort]
    | cons x xs =>
      have hx:xs=[]:=List.length_eq_zero_iff.mp (by rw [Nat.pow_zero,List.length_cons] at fit;omega)
      simp [hx,sort]
  | succ d ih =>
    rw [Nat.pow_succ] at fit
    let m:=xs.length/2
    have a:=ih (xs.take m) (by rw [List.length_take];unfold m;omega)
    have b:=ih (xs.drop m) (by rw [List.length_drop];unfold m;omega)
    let as:=(sort le d (xs.take m)).1
    let bs:=(sort le d (xs.drop m)).1
    have eq:(as++bs).Perm xs:=(a.1.append b.1).trans (List.Perm.of_eq (List.take_append_drop _ _))
    obtain ⟨c,g⟩:=merged le xs.length as bs (by rw [←List.length_append,eq.length_eq];exact Nat.le_refl _)
    rw [sort]
    dsimp only
    change (merge le xs.length as bs).1.Perm xs ∧ (merge le xs.length as bs).1.Pairwise (fun i j=>le i j=true) ∧ _
    rw [c]
    refine ⟨List.Perm.trans (List.merge_perm_append le) eq,List.pairwise_merge trans total _ _ a.2.1 b.2.1,?_⟩
    have price:=Nat.add_le_add a.2.2 b.2.2
    rw [←Nat.add_mul,←List.length_append,List.take_append_drop] at price
    rw [Nat.mul_succ]
    exact Nat.add_le_add price g

def compareBy [LE β] [DecidableLE β] (h:α→β) (i j:α) := decide (h i≤h j)

theorem orderBy [LE β] [DecidableLE β] [Std.IsLinearOrder β] (h:α→β)
    (d:Nat) (xs:List α) (fit:xs.length≤2^d) :
    let a:=sort (compareBy h) d xs
    a.1.Perm xs ∧ a.1.Pairwise (fun i j=>h i≤h j) ∧ a.2≤xs.length*d := by
  intro a
  obtain ⟨perm,order,cost⟩:=sorted (compareBy h)
    (fun _ _ _ u v=>decide_eq_true (Std.le_trans (of_decide_eq_true u) (of_decide_eq_true v)))
    (by intro i j;simp [compareBy];exact Std.le_total) d xs fit
  exact ⟨perm,order.imp (fun v=>_root_.of_decide_eq_true v),cost⟩

#print axioms orderBy
end WordAudit
