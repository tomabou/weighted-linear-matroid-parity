import PortScanArena
import PortScanLane

/-! Peak footprint for one *whole* scan. Prefix charged once per
physical arena, all lanes and popped records included. Shared bank
capacity is independent of the number of successful clock steps. -/
namespace PortScanArena
open Lean.Grind
open PortBill (physical)
open PortScanGrow (capacity)
open PortScanSort (levels padded)
open PortScanTariff (pops actual packet)
open FiveScan (Task)
open FiveBound (width)
open TensorBlocks (Table)
open ParityPrice (Lex)

variable {n N L Q d k : Nat}
set_option maxHeartbeats 1000000

/-- 4 bank slabs of 6N. Heap slab allows up to 48 words per padded
leaf, 16 per active lane and a further N-word metadata band. -/
def static (N L : Nat) := 24*N+48*(2^levels (2*N))+16*L+N

/-- Remaining budget: both cuts and one first extract per lane, one
new extract for each pop (even on a final winner), four words/level
temporary path stack. -/
def footprint (N L Q : Nat) :=
  static N L + L*(8*levels N+4*levels N) + Q*(4*levels N) + 4*levels N

theorem fixed (hn : 0<N) (hl : L≤2*N) : static N L≤249*N := by
  have p := (padded (Nat.mul_pos (by decide : 0<2) hn)).2.1
  unfold static
  omega

theorem fit (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    512*physical n+L*(8*levels (physical n)+4*levels (physical n))+
      Q*(4*levels (physical n))+4*levels (physical n)≤capacity (physical n) (width n) := by
  let M := physical n
  have m : 0<M := Nat.mul_pos (by decide : 0<64) hn
  have b := FiveBound.width_pos hn
  have d := Nat.le_trans (PortScanLane.height (Nat.le_refl M)) (PortBill.levels hn)
  have s : M≤M*M := Nat.le_mul_of_pos_right _ m
  have t : M*M≤M*(M*width n) := by
    rw [←Nat.mul_assoc];exact Nat.le_mul_of_pos_right _ b
  have v : width n≤M*(M*width n) := by
    rw [←Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.mul_pos m m)
  have w : M*width n≤M*(M*width n) := Nat.le_mul_of_pos_left _ m
  change L≤2*M at hl
  change Q≤M*M at hq
  have lanes := Nat.mul_le_mul hl (show 8*levels M+4*levels M≤120*width n by omega)
  have work := Nat.mul_le_mul hq (show 4*levels M≤40*width n by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_assoc 2 120] at lanes
  rw [Nat.mul_left_comm (M*M) 40, Nat.mul_assoc M M] at work
  change 512*M+L*(8*levels M+4*levels M)+Q*(4*levels M)+4*levels M≤capacity M _
  rw [capacity,PortScanGrow.factor,Nat.mul_comm (width n) 1024,
    Nat.mul_left_comm M 1024,Nat.mul_left_comm M 1024]
  omega

theorem allocation (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    footprint (physical n) L Q ≤ capacity (physical n) (width n) := by
  have h := fit hn hl hq
  have e := fixed (N:=physical n) (Nat.mul_pos (by decide : 0<64) hn) hl
  unfold footprint
  omega

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {z : Task Nat Nat (Lex P) F}

def lanes (z : Task Nat Nat (Lex P) F) := (FiveScanFast.starts z).length

omit [Field F] [DecidableEq F] in
theorem count (z : Task Nat Nat (Lex P) F) : lanes z=2*z.xs.length := by
  have h := congrArg List.length (FiveScanFast.sameLists z)
  simp only [List.length_map,FiveScan.lanes,FiveScan.two] at h
  exact h

omit [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem inspected (z : Task Nat Nat (Lex P) F) (es : List (Nat×Nat)) :
    (FiveScan.inspect z es).misses.length+(FiveScan.inspect z es).winner.toList.length≤es.length := by
  induction es with
  | nil => simp [FiveScan.inspect]
  | cons e es ih =>
    rw [FiveScan.inspect]
    split
    · simp only [List.length_cons];omega
    · change 0+1≤es.length+1;omega

theorem visits (z : Task Nat Nat (Lex P) F) : pops z≤z.xs.length*z.xs.length := by
  rw [actual,FiveScan.reads,(FiveScan.verified z).1]
  apply Nat.le_trans (inspected _ _)
  rw [(FiveScan.order_perm z).length_eq,←FiveScan.extent z.xs z.xs]
  exact List.length_filter_le _ _

theorem price (t : Table) (hn : 0<n) (hz : z.xs.length≤physical n) :
    footprint (physical n) (lanes z) (pops z)≤capacity (physical n) (width n) ∧
    PortScanLane.bill t n (lanes z) (pops z)≤80*(physical n+pops z)*packet t n := by
  have l : lanes z≤2*physical n := by rw [count];omega
  exact ⟨allocation hn l (Nat.le_trans (visits z) (Nat.mul_le_mul hz hz)),
    PortScanLane.billPaid t hn l _⟩

#print axioms allocation
#print axioms price
end PortScanArena

