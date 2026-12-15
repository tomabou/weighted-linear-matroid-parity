import WordRelative
import WordForest25

/-! Connect the integer Gram scan to the radix convention in the
published catalogue. Scalar readout is only used on the specification side. -/
namespace WordRadixTrace
open Lean.Grind ParityRoute ParityCode ParityPrice ParityPriceRead ForestTransport
open WordForest25 WordGram WordTags ForestLine.Executable

variable {D : Type}
theorem horner_append_singleton (f : D → Int) (a : Int) (ls : List D) (i : D) :
    horner32 f a (ls ++ [i]) = 32 * horner32 f a ls + f i := by
  induction ls generalizing a with
  | nil => rfl
  | cons j js ih =>
    simp only [List.cons_append,horner32,ih]

theorem horner_reverse (f : D → Int) (ls : List D) :
    horner32 f 0 ls.reverse = code f ls := by
  induction ls with
  | nil => rfl
  | cons i is ih => rw [List.reverse_cons,horner_append_singleton,ih,ParityRoute.code]; omega

theorem pair_code (a b c d : D → Int) (ls : List D) :
    code (fun i => 2*(a i+b i-c i-d i)) ls =
      2*(code a ls + code b ls - code c ls - code d ls) := by
  induction ls with
  | nil => rfl
  | cons i is ih => simp only [ParityRoute.code,ih]; omega

variable {B P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P} {s : Book P}

theorem pairScan_trace (h : s.Catalogue sc) (o : Nat → Int)
    (cells : B → List Nat) (bs : List B) (ordered : bs.flatMap cells = s.ls.reverse)
    (G : B → s.Sender → s.Sender → Int)
    (valid : ∀ b ∈ bs, G b = gram (fun x : s.Sender => WordRelative.height sc s o x.val) (cells b))
    (x y u w : s.Sender) :
    (scan (fun x : s.Sender => WordRelative.height sc s o x.val)
      cells G [(x,1),(y,1),(u,-1),(w,-1)] bs).1 =
        sign32 (2 * (read sc (s.g.h x.val - s.origin) +
          read sc (s.g.h y.val - s.origin) -
          read sc (s.g.h u.val - s.origin) -
          read sc (s.g.h w.val - s.origin))) := by
  have rep : Rep h.tree (fun x : s.Sender => WordRelative.height sc s o x.val) o :=
    fun x i => by unfold WordRelative.height; dsimp only; rw [WordRelative.exact h x]
  rw [rep.pairScanRadix cells bs G valid x y u w, ordered, horner_reverse]
  have eq : pairDifference (fun x : s.Sender => WordRelative.height sc s o x.val) x y u w =
      (fun i => 2*(h.tree.digit x i+h.tree.digit y i-h.tree.digit u i-h.tree.digit w i)) :=
    funext (rep.pairDifference_eq x y u w)
  rw [eq,pair_code,WordRelative.radix h x,WordRelative.radix h y,
    WordRelative.radix h u,WordRelative.radix h w]

theorem sign32_ne_gt (z : Int) : sign32 z ≠ .gt ↔ z ≤ 0 := by
  unfold sign32
  split
  · simp_all
  · split <;> simp <;> omega

theorem aux_nonpos {p : Lex P} {z : Int} (h : Enc sc p z) :
    p.aux ≤ 0 ↔ z ≤ 0 := by
  change p.aux+p.aux = z • sc.unitW at h
  constructor
  · intro hp
    by_cases hz : z ≤ 0
    · exact hz
    exfalso
    have po := ParityPriceDigits.monotone sc 0 z (by omega)
    rw [IntModule.zero_zsmul] at po
    grind
  · intro hz
    by_cases r : z = 0
    · subst z
      rw [IntModule.zero_zsmul] at h
      grind
    · have n : z < 0 := by omega
      have ne := ParityPriceDigits.monotone sc z 0 n
      rw [IntModule.zero_zsmul] at ne
      grind

theorem pairScan_le (h : s.Catalogue sc) (o : Nat → Int)
    (cells : B → List Nat) (bs : List B) (ordered : bs.flatMap cells = s.ls.reverse)
    (G : B → s.Sender → s.Sender → Int)
    (valid : ∀ b ∈ bs, G b = gram (fun x : s.Sender => WordRelative.height sc s o x.val) (cells b))
    (x y u w : s.Sender) :
    s.g.h x.val + s.g.h y.val ≤ s.g.h u.val + s.g.h w.val ↔
       (s.g.h x.val + s.g.h y.val).main ≤ (s.g.h u.val + s.g.h w.val).main ∧
       ((s.g.h u.val + s.g.h w.val).main ≤ (s.g.h x.val + s.g.h y.val).main →
       (scan (fun x : s.Sender => WordRelative.height sc s o x.val)
         cells G [(x,1),(y,1),(u,-1),(w,-1)] bs).1 ≠ .gt) := by
  let a : s.Sender → Lex P := fun i => s.g.h i.val - s.origin
  let z : s.Sender → Int := fun i => read sc (a i)
  have encoded (i : s.Sender) : Enc sc (a i) (z i) := by
    unfold z a
    rw [WordRelative.radix h i]
    exact h.tree.encode h.equation i
  have diff := add sc (add sc (encoded x) (encoded y))
    (add sc (neg sc (encoded u)) (neg sc (encoded w)))
  have nonpos := aux_nonpos diff
  have aux : (a x + a y + (-a u + -a w)).aux ≤ 0 ↔
      (s.g.h x.val+s.g.h y.val).aux ≤ (s.g.h u.val+s.g.h w.val).aux := by
    change _ - _ + (_ - _) + (-(_ - _) + -(_ - _)) ≤ 0 ↔ _ + _ ≤ _ + _
    grind
  rw [ParityPrice.compare,pairScan_trace h o cells bs ordered G valid,sign32_ne_gt]
  change _ ∧ (_ → _) ↔ _ ∧ (_ → 2*(z x + z y - z u - z w) ≤ 0)
  rw [←aux,nonpos]
  have eq : z x + z y + (-z u + -z w) ≤ 0 ↔
      2 * (z x + z y - z u - z w) ≤ 0 := by omega
  rw [eq]

#print axioms pairScan_le
#print axioms pairScan_trace
end WordRadixTrace
