import PortLaneMergeAssoc

/-! Strict order-exact alignment of the reference and physical lane
trees. A different complete-tree padding does not change which
candidate is first, even when deadlines are tied. -/
namespace PortLaneOrder
open Lean.Grind PortLaneHeads PortDeadlineTree
set_option linter.unusedSectionVars false
set_option linter.listVariables false

variable {A S : Type} (le : A → A → Bool)

def mergeRows : List (List A) → List A
  | [] => []
  | a::rows => a.merge (mergeRows rows) le

theorem append (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b ∨ le b a)
    (a b : List (List A)) :
    mergeRows le (a++b)=(mergeRows le a).merge (mergeRows le b) le := by
  induction a with
  | nil => simp [mergeRows]
  | cons x xs ih =>
    simp only [List.cons_append,mergeRows,ih]
    exact (PortLaneMergeAssoc.assoc le trans total x (mergeRows le xs) (mergeRows le b)).symm

theorem built (next : S → Option (A×S)) (seq : S → List A)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b ∨ le b a)
    (good : FiveScanTree.Cursor next seq) (h : Nat) (xs : List S) (bound : xs.length≤2^h) :
    FiveScanTree.model le seq (FiveScanTree.build le next h xs)=mergeRows le (xs.map seq) := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have all : xs=[] := List.length_eq_zero_iff.mp
        (by simp only [List.length_cons,Nat.pow_zero] at bound;omega)
      subst xs
      have e := good x
      simpa [FiveScanTree.model,FiveScanTree.build,mergeRows] using e
  | succ h ih =>
    rw [Nat.pow_succ] at bound
    let n := xs.length/2
    have left : (xs.take n).length≤2^h := by simp [n]; omega
    have right : (xs.drop n).length≤2^h := by simp [n]; omega
    have same : ((xs.take n).map seq++(xs.drop n).map seq)=xs.map seq := by
      rw [←List.map_append,List.take_append_drop]
    rw [←same,append le trans total]
    simpa only [FiveScanTree.build,FiveScanTree.join,FiveScanTree.model,n] using
      (show (FiveScanTree.model le seq (FiveScanTree.build le next h (xs.take n))).merge
        (FiveScanTree.model le seq (FiveScanTree.build le next h (xs.drop n))) le=_ from by rw [ih _ left,ih _ right])

variable {K : Type} [LE K] [DecidableLE K] [Std.IsLinearOrder K]

def compare (a b : Entry K × A) := decide (a.1.1≤b.1.1)
def columns : Lanes K A d → List (List (Entry K × A))
  | .leaf i xs => [xs.map (fun a => ((a.1,i),a.2))]
  | .fork x y => columns x++columns y

def ordered : Lanes K A d → List (Entry K × A)
  | .leaf i xs => xs.map (fun a => ((a.1,i),a.2))
  | .fork x y => (ordered x).merge (ordered y) compare

theorem ordered_eq (x : Lanes K A d) : ordered x=mergeRows compare (columns x) := by
  induction x with
  | leaf i xs => simp [ordered,mergeRows,columns]
  | fork l r ia ib =>
    rw [columns,append compare (fun a b c h g => by simp only [compare,decide_eq_true_eq] at *;grind)
      (fun a b => by simp only [compare,decide_eq_true_eq];grind),ordered,ia,ib]

theorem head (x : Lanes K A d) : (ordered x).head?.map Prod.fst=x.heads.best := by
  induction x with
  | leaf i xs => cases xs <;> rfl
  | fork l r il ir =>
    change ((ordered l).merge (ordered r) compare).head?.map Prod.fst =
      choose l.heads.best r.heads.best
    cases hl : ordered l with
    | nil =>
      have nz : l.heads.best=none := by simpa [hl] using il.symm
      simpa [choose,nz] using ir
    | cons a aa =>
      cases hr : ordered r with
      | nil =>
        have nz : r.heads.best=none := by simpa [hr] using ir.symm
        have eqL : l.heads.best=some a.1 := by simpa [hl] using il.symm
        simp [choose,nz,eqL]
      | cons b bb =>
        have eqL : l.heads.best=some a.1 := by simpa [hl] using il.symm
        have eqR : r.heads.best=some b.1 := by simpa [hr] using ir.symm
        by_cases cmp : a.1.1≤b.1.1 <;>
          simp [choose,eqL,eqR,compare,cmp]

#print axioms built
#print axioms head
end PortLaneOrder
