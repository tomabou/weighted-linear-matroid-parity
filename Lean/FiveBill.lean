import FiveAdaptive
import FiveScanInner
import FiveBound

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Exact inequalities for one period. The constants use the normalization
N = 16n for reserved names. Increasing that constant changes the
coefficients, not the exponents. All hypotheses concern the dense
client trace. In particular the reset count is an output.
-/
namespace FiveBill
open Lean.Grind FiveAdaptive FiveStoreBudget FiveBound

variable {F Q O : Type} {n R S b k : Nat}

def cells : FiveStore.Op F → Nat
  | .row _ _ H | .col _ _ H => H.length + 1
  | _ => 0

def touches (es : List (FiveStore.Op F)) := (es.map cells).sum

theorem partition (es : List (FiveStore.Op F)) :
    es.length ≤ adds es + forced es + touches es := by
  induction es with
  | nil => simp [adds,forced,touches]
  | cons e es ih =>
    cases e <;> simp only [adds,forced,touches,List.length_cons,List.map_cons,
      List.sum_cons,cells,credit,force] at * <;> omega

/- Scalar queries, edits and update streams. A rank insertion or
retirement draws a full row or column. -/
variable [Field F] [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q]

def work (n : Nat) (l : Log F Q O) :=
  n^2 + l.queries.length + touches l.edits + l.edits.length + n*adds l.edits +
    FiveScanCost.total l.outer + FiveScanCost.total l.inner +
    n*(l.outer.length + l.inner.length)

def fee (n b R S k : Nat) (l : Log F Q O) :=
  work n l * b + k * (n^2 + R) + S

/-- This is a local resource certificate. The structural bounds on the
four counters are derived separately from a search period. -/
structure Volume (n : Nat) (l : Log F Q O) : Prop where
  reads : l.queries.length ≤ (160*(16*n)+4)*(16*n) + (adds l.edits + 16*n)*(16*n)
  graft : touches l.edits ≤ (64*(16*n)+2)*(16*n)
  rank : adds l.edits ≤ 32*(16*n + 64*(16*n))
  force : forced l.edits ≤ 8
  steps : l.outer.length + l.inner.length ≤ 64*(16*n)+2
  outside : FiveScanCost.Trace (List.range (16*n)) 2 l.outer
  inside : FiveScanCost.Trace (List.range (16*n)) 1 l.inner
  separate : FiveStoreLayout.Separate FiveStoreLayout.empty l.edits

variable [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {l : Log F Q O}

theorem small (h : Volume n l) (hn : 0 < n) : work n l ≤ 800000*n^2 := by
  have out := FiveScanCost.bound h.outside
  have ins := FiveScanCost.bound h.inside
  have ops := partition l.edits
  have rank := Nat.mul_le_mul_right n h.rank
  have len := Nat.mul_le_mul_right n h.steps
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have read := h.reads
  rw [Nat.add_mul (adds _),Nat.mul_left_comm (adds _) 16 n] at read
  have graft := h.graft
  have addition := h.rank
  have limit := h.force
  have count := h.steps
  rw [work,Nat.mul_comm n (adds _),Nat.mul_comm n (_ + _)]
  simp only [List.length_range,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm n 16] at *
  omega

theorem resets (hb : 0 < b) (le : b ≤ n)
    (rate : k*b ≤ 32*(16*n + 64*(16*n)) + 8*b) :
    k ≤ 33288 * (1+n/b) := by
  have d := Nat.div_add_mod n b
  have r := Nat.mod_lt n hb
  rw [Nat.mul_comm b] at d
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [Nat.mul_assoc 33288,Nat.add_mul,Nat.one_mul]
  omega

theorem price (hn : 0 < n) (h : Volume n l)
    (rate : k*width n ≤ adds l.edits + forced l.edits*width n) :
    fee n (width n) R S k l ≤ 900000 * phase n (width n) R S := by
  have hb := width_pos hn
  have r := resets hb (width_le hn) (Nat.le_trans rate
    (Nat.add_le_add h.rank (Nat.mul_le_mul_right _ h.force)))
  have flat := Nat.mul_le_mul_right (width n) (small h hn)
  have heavy := Nat.mul_le_mul_right R r
  have count := Nat.le_trans r (Nat.mul_le_mul_left 33288 (batches hn))
  have extra := Nat.mul_le_mul_right (n^2) count
  rw [fee,Nat.mul_add k,Nat.mul_comm k (n^2),phase]
  rw [Nat.mul_comm k (n^2),Nat.mul_assoc 33288,Nat.mul_assoc 2,
    Nat.mul_comm (width n) (n^2)] at extra
  rw [Nat.mul_assoc 800000] at flat
  rw [Nat.mul_assoc 33288] at heavy
  omega

theorem bounded (hn : 0 < n) (A : FiveStore.Mat F) (p : Plan F Q O)
    (h : Volume n (model A p)) (piv : FiveStoreLayout.Pivots A (model A p).edits)
    (R S : Nat) :
    ∃ t k, play (width n) (FiveStore.initial A) p = some ((model A p).value,t,k) ∧
      FiveStore.eval t = (model A p).edits.foldl FiveStore.dense A ∧
      FiveStore.width t < width n ∧
      fee n (width n) R S k (model A p) ≤ 900000 * phase n (width n) R S := by
  obtain ⟨t,k,e,a,b,r⟩ := FiveAdaptive.execute (width_pos hn) A p h.separate piv
  exact ⟨t,k,e,a,b,price hn h r⟩

#print axioms partition
#print axioms small
#print axioms resets
#print axioms price
#print axioms bounded
end FiveBill
