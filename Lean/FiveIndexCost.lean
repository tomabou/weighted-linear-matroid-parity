import FiveSchedule
import FiveScanVisits

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Total path visits for all dual-event scans of a schedule. The direct
counter is the number of tournament nodes updated. The path allowance
also pays for two cuts and an initial probe per lane, then one probe per
miss, using the depth bounds of FiveScanVisits.lane and .probe.
Sorting, index construction, allocation and sharing are separate costs.
-/
namespace FiveIndexCost
open Lean.Grind FiveAdaptive FiveSchedule FiveScanCost

theorem monotone {x y : Nat} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases z : x = 0
  · simp [z]
  · exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self))

variable {F Q O : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q]
  [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] {n N k : Nat}

def counter (a : Job F Q) := (FiveScanFast.run a).2

def allowance (a : Job F Q) :=
  let z := FiveScanFast.run a
  z.2 + (6*a.xs.length + z.1.misses.length) * FiveScanFast.height a

def counters (ts : List (Job F Q)) := (ts.map counter).sum
def paths (ts : List (Job F Q)) := (ts.map allowance).sum
def depth (N : Nat) := (2*N).log2 + 2

theorem one (a : Job F Q) (h : a.xs.length ≤ N) :
    counter a ≤ allowance a ∧
    allowance a ≤ (6*N + 2*FiveScan.reads a)*depth N := by
  obtain ⟨agree,work⟩ := FiveScanFast.agree a
  have d : FiveScan.levels a + 1 ≤ depth N := by
    have := monotone (Nat.mul_le_mul_left 2 h)
    unfold FiveScan.levels depth
    omega
  have u : FiveScanFast.height a ≤ depth N := by
    have := monotone (show a.xs.length ≤ 2*N by omega)
    unfold FiveScanFast.height depth
    omega
  have m : (FiveScan.run a).misses.length ≤ FiveScan.reads a := Nat.le_add_right _ _
  refine ⟨Nat.le_add_right _ _,?_⟩
  unfold allowance
  dsimp only
  rw [agree,show 6*N + 2*FiveScan.reads a =
    FiveScan.reads a + (6*N + FiveScan.reads a) by omega,Nat.add_mul (FiveScan.reads a)]
  apply Nat.add_le_add
  · rw [Nat.mul_comm]
    exact Nat.le_trans work (Nat.mul_le_mul d m)
  · exact Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ h) m) u

theorem collect {ts : List (Job F Q)} (h : ∀ a ∈ ts, a.xs.length ≤ N) :
    counters ts ≤ paths ts ∧ paths ts ≤ (ts.length*(6*N) + 2*total ts)*depth N := by
  induction ts with
  | nil => simp [counters,paths]
  | cons a ts ih =>
    obtain ⟨e,f⟩ := one a (h a List.mem_cons_self)
    obtain ⟨l,r⟩ := ih (fun b mb => h b (List.mem_cons_of_mem _ mb))
    have x := Nat.add_le_add f r
    rw [←Nat.add_mul] at x
    have t : total (a::ts) = FiveScan.reads a + total ts := by simp [total]
    have v : (a::ts).length*(6*N) + 2*total (a::ts) =
        (6*N + 2*FiveScan.reads a) + (ts.length*(6*N) + 2*total ts) := by
      rw [List.length_cons,Nat.succ_mul,t,Nat.mul_add]
      omega
    rw [v]
    exact ⟨Nat.add_le_add e l,x⟩

theorem trace {ts : List (Job F Q)} (h : Trace (List.range N) k ts) :
    counters ts ≤ paths ts ∧
    paths ts ≤ (ts.length*(6*N) + 2*(k*N*N + ts.length))*depth N := by
  have sizes : ∀ a ∈ ts, a.xs.length ≤ N := by
    obtain ⟨rs,rfl,fits,_⟩ := h
    intro a ma
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp ma
    have f := fits e me
    simpa using capacity f.nd f.sub
  obtain ⟨left,right⟩ := collect sizes
  have b := FiveScanCost.bound h
  rw [List.length_range] at b
  exact ⟨left,Nat.le_trans right (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 b) _))⟩

variable [DecidableEq Q] {l : Log F Q O}

theorem schedule (hn : 0 < n) (s : Schedule n l) :
    counters l.outer + counters l.inner ≤ paths l.outer + paths l.inner ∧
    paths l.outer + paths l.inner ≤ 110000*n^2*((32*n).log2+2) := by
  have vol := FiveSchedule.count s
  obtain ⟨a,b⟩ := trace vol.outside
  obtain ⟨c,d⟩ := trace vol.inside
  have sum := Nat.add_le_add b d
  rw [←Nat.add_mul] at sum
  have dep : depth (16*n) = (32*n).log2+2 := by
    unfold depth; rw [←Nat.mul_assoc]
  rw [dep] at sum
  refine ⟨Nat.add_le_add a c,Nat.le_trans sum (Nat.mul_le_mul_right _ ?_)⟩
  have len := vol.steps
  have ext := Nat.mul_le_mul_right n len
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) n
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm n 16,Nat.mul_left_comm l.outer.length 6,
    Nat.mul_left_comm l.inner.length 6,Nat.mul_left_comm l.outer.length 16,
    Nat.mul_left_comm l.inner.length 16] at ext sq ⊢
  omega

#print axioms monotone
#print axioms one
#print axioms collect
#print axioms trace
#print axioms schedule
end FiveIndexCost
