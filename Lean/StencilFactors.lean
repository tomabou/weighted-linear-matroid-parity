import RollRowFull
import FiveStore

/-!
The chronological factor layout has capacity b, not variable stride.
An augmentation fills slot width(s) and changes no older factor. Empty
slots are zero vectors. Formula follows directly from FiveStore.dot.
-/
namespace StencilFactors
open Lean.Grind TensorBlocks FiveStore
open ParityBridge (lin)

variable {F : Type} [Field F] {w k : Nat}

def atSlot (xs : Factors F) (k : Nat) :=
  xs[k]?.getD (fun _ => 0,fun _ => 0)
def data (xs : Factors F) : Data F
  | (false,i,k) => (atSlot xs k).1 i
  | (true,k,j) => (atSlot xs k).2 j

def arrays (s : Store F) := data s.uv.reverse

theorem tail (xs : Factors F) (k : Nat) : atSlot xs (k+1)=atSlot xs.tail k := by
  cases xs <;> simp [atSlot]

theorem step (xs : Factors F) (w i j : Nat) :
    product (w+1) (data xs) (i,j) =
      (atSlot xs 0).1 i * (atSlot xs 0).2 j + product w (data xs.tail) (i,j) := by
  simp only [product,lin,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,
    Function.comp_def,data,tail]

theorem dot_product (xs : Factors F) (fit : xs.length≤w) (i j : Nat) :
    product w (data xs) (i,j)=dot i j xs := by
  induction w generalizing xs with
  | zero =>
    have : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs;rfl
  | succ w ih =>
    rw [step,ih _ (by simp;omega)]
    cases xs with
    | nil => simp [atSlot,dot,Semiring.zero_mul,Semiring.add_zero]
    | cons u us => rfl

theorem snoc (xs : Factors F) (u v : Vec F) (i j : Nat) :
    dot i j (xs ++ [(u,v)])=dot i j xs + u i * v j := by
  induction xs with
  | nil => simp [dot];grind
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.cons_append,dot,ih]
    grind

theorem reverse (xs : Factors F) (i j : Nat) :
    dot i j xs.reverse = dot i j xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    rw [List.reverse_cons,snoc,ih,dot]
    grind

theorem value (s : Store F) (fit : width s≤w) (i j : Nat) :
    product w (arrays s) (i,j)=dot i j s.uv :=
  (dot_product s.uv.reverse (by rw [List.length_reverse];exact fit) i j).trans (reverse _ _ _)

theorem append (s : Store F) (u v : Vec F) (k : Nat) :
    atSlot (augment s u v).uv.reverse k =
      if k=width s then (u,v) else atSlot s.uv.reverse k := by
  change atSlot ((u,v)::s.uv).reverse k=_
  rw [List.reverse_cons]
  unfold atSlot width
  by_cases lt : k<s.uv.reverse.length
  · rw [List.getElem?_append_left lt,ite_eq_right (by rw [List.length_reverse] at lt;omega)]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : s.uv.reverse.length≤k),
    List.length_reverse]
  by_cases eq : k=s.uv.length
  · subst k;simp
  rw [List.length_reverse] at lt
  have hi : [(u,v)].length≤k-s.uv.length := by simp;omega
  rw [ite_eq_right eq,List.getElem?_eq_none hi]

#print axioms value
#print axioms append
end StencilFactors
