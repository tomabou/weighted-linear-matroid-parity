import PortTrace
import PhaseMachine
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
From an adaptive execution to an explicit four-coordinate bill. Store
width and reset count are outputs of the buffered execution. N = 64n
is the physical dimension, whereas b = ceil(sqrt n) depends on n only.
-/
namespace PortBill
open Lean.Grind PhaseMachine FiveAdaptive FiveStoreBudget FiveBound
open FiveScanCost (total)
open FiveIndexCost (paths counters depth)
open PortTrace

def physical (n : Nat) := 64*n
def lines (m n : Nat) := (n + 3*m)/2

theorem dimensions {m n : Nat} (hm : 0 < m) (le : m ≤ n) :
    0 < lines m n ∧ 32*lines m n ≤ physical n := by
  unfold lines physical
  omega

/-- The sparse base part is rebuilt on every reset. The rectangular
kernel is charged separately, once per reset. -/
def rent (n R : Nat) : Bill :=
  ⟨width n,physical n*width n,(physical n)^2 + R,1⟩

def resetLimit (n : Nat) := (4*physical n) / width n + 3

def ceiling (n : Nat) : Bill :=
  let N := physical n
  ⟨60*N^2, 4*N, resetLimit n, 14*N^2*depth N⟩

def cost (p r : Bill) := p.price r.scan r.factors r.rebuilds r.index

variable {F Q O : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q]
  [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {l : Log F Q O} {N n k : Nat}

def visits (N : Nat) (l : Log F Q O) :=
  N^2 + l.queries.length + FiveBill.touches l.edits + l.edits.length +
    total l.outer + total l.inner + N*(l.outer.length + l.inner.length)

def invoice (N k : Nat) (l : Log F Q O) : Bill :=
  ⟨visits N l, adds l.edits, k, paths l.outer + paths l.inner⟩

theorem visits_le (hN : 0 < N) (h : Counts N l) : visits N l ≤ 60*N^2 := by
  have outer := FiveScanCost.bound h.outer
  have inner := FiveScanCost.bound h.inner
  rw [List.length_range,Nat.mul_assoc] at outer
  rw [List.length_range,Nat.one_mul] at inner
  have edges := Nat.mul_le_mul_left N h.scans
  have ops := FiveBill.partition l.edits
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) N
  have lim := h.factors
  have manual := h.forcedResets
  have queries := h.queries
  have cells := h.grafts
  have steps := h.scans
  simp only [visits,Nat.pow_two] at *
  omega

theorem paths_le (h : Counts N l) :
    counters l.outer + counters l.inner ≤ paths l.outer + paths l.inner ∧
    paths l.outer + paths l.inner ≤ 14*N^2*depth N := by
  obtain ⟨a,b⟩ := FiveIndexCost.trace h.outer
  obtain ⟨c,d⟩ := FiveIndexCost.trace h.inner
  have both := Nat.add_le_add b d
  rw [←Nat.add_mul] at both
  refine ⟨Nat.add_le_add a c,Nat.le_trans both (Nat.mul_le_mul_right _ ?_)⟩
  have count := h.scans
  have extra := Nat.mul_le_mul_right N count
  rw [Nat.add_mul] at extra
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) N
  simp only [Nat.mul_left_comm l.outer.length 6,Nat.mul_left_comm l.inner.length 6,
    Nat.mul_assoc 2,Nat.one_mul,Nat.pow_two] at sq ⊢
  omega

omit [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem flushes (hn : 0 < n) (h : Counts (physical n) l)
    (budget : k * width n ≤ adds l.edits + forced l.edits * width n) :
    k ≤ resetLimit n := by
  have force := Nat.mul_le_mul_right (width n) h.forcedResets
  have rate := h.factors
  have quotient : k - 3 ≤ (4*physical n) / width n := by
    apply (Nat.le_div_iff_mul_le (width_pos hn)).mpr
    rw [Nat.sub_mul]
    omega
  unfold resetLimit
  omega

theorem bill (hn : 0 < n) (h : Counts (physical n) l)
    (budget : k * width n ≤ adds l.edits + forced l.edits * width n) :
    (invoice (physical n) k l).LE (ceiling n) :=
  ⟨visits_le (Nat.mul_pos (by decide : 0 < 64) hn) h,h.factors,flushes hn h budget,
   (paths_le h).2⟩

theorem levels (hn : 0 < n) : depth (physical n) ≤ 10*width n := by
  have cover : 128*n < 2^(7+width n*2) := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt (width_cover n)
      (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide))) (by decide)
  have short := (Nat.log2_lt (by omega : 128*n ≠ 0)).mpr cover
  have pos := width_pos hn
  unfold depth physical
  rw [←Nat.mul_assoc,show 2*64 = 128 by decide]
  omega

theorem reset_square (hn : 0 < n) : resetLimit n ≤ 259*width n := by
  have pos := width_pos hn
  have paid := Nat.div_mul_le_self (4*physical n) (width n)
  have cap := width_cover n
  rw [Nat.pow_two] at cap
  unfold physical at paid
  have bound : (4*physical n) / width n ≤ 256*width n := by
    apply Nat.le_of_mul_le_mul_right _ pos
    unfold physical
    rw [Nat.mul_assoc 256]
    omega
  unfold resetLimit
  omega

theorem reset_rect (hn : 0 < n) : resetLimit n ≤ 259*(1+n/width n) := by
  have pos := width_pos hn
  have paid := Nat.div_mul_le_self (4*physical n) (width n)
  have split := Nat.div_add_mod n (width n)
  rw [Nat.mul_comm (width n)] at split
  have rem := Nat.mod_lt n pos
  apply Nat.le_of_mul_le_mul_right _ pos
  unfold resetLimit physical at *
  rw [Nat.add_mul,Nat.mul_assoc 259,Nat.add_mul,Nat.one_mul]
  omega

theorem scale (n : Nat) : (physical n)^2 = 4096*n^2 := by
  rw [physical,Nat.mul_pow]

theorem price_limit (hn : 0 < n) (R : Nat) :
    cost (ceiling n) (rent n R) ≤ 2000000*phase n (width n) R 0 := by
  have index := Nat.mul_le_mul_left (14*(physical n)^2) (levels hn)
  have sparse := Nat.mul_le_mul_right ((physical n)^2) (reset_square hn)
  have rect := Nat.mul_le_mul_right R (reset_rect hn)
  have rank : 4*physical n * (physical n * width n) = 4*((physical n)^2*width n) := by
    rw [Nat.pow_two]; ac_rfl
  rw [Nat.mul_assoc 259,
    Nat.mul_comm (width n) ((physical n)^2)] at sparse
  rw [Nat.mul_assoc 259] at rect
  rw [Nat.mul_assoc 14 _ (10 * width n),Nat.mul_left_comm ((physical n)^2) 10] at index
  simp only [cost,ceiling,rent,Bill.price,Nat.mul_one,phase,Nat.add_zero,
    Nat.mul_add (resetLimit n),rank]
  rw [Nat.mul_assoc 60]
  rw [scale] at index sparse ⊢
  rw [Nat.mul_assoc 4096 _ (width n)] at index sparse ⊢
  omega

theorem charge {p : Bill} (hn : 0 < n) (h : p.LE (ceiling n)) (R : Nat) :
    cost p (rent n R) ≤ 2000000*phase n (width n) R 0 :=
  Nat.le_trans (Bill.mono h _ _ _ _) (price_limit hn R)

variable [DecidableEq Q]

theorem execute {m : Nat} (hm : 0 < m) (le : m ≤ n)
    (A : FiveStore.Mat F) (p : Plan F Q O)
    (h : Schedule (lines m n) (physical n) (model A p))
    (piv : FiveStoreLayout.Pivots A (model A p).edits) :
    ∃ t k, play (width n) (FiveStore.initial A) p = some ((model A p).value,t,k) ∧
      FiveStore.eval t = (model A p).edits.foldl FiveStore.dense A ∧
      FiveStore.width t < width n ∧
      (invoice (physical n) k (model A p)).LE (ceiling n) := by
  have hn := Nat.lt_of_lt_of_le hm le
  obtain ⟨hg,space⟩ := dimensions hm le
  obtain ⟨t,k,w,eq,size,rate⟩ := FiveAdaptive.execute (width_pos hn) A p h.layout piv
  exact ⟨t,k,w,eq,size,bill hn (counts h hg space) rate⟩

#print axioms dimensions
#print axioms price_limit
#print axioms execute
end PortBill
