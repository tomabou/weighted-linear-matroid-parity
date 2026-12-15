import PortBill
import BoardWeakScan
import PortPrice
import WordBudget

/-! Actual clock-job counters. A task invokes the published FiveScanFast.run,
not a stand-in charged independently of its answer. Only the price-side
path counter is used; in particular we never multiply field-buffer work
by the cost of a Gram comparison. -/
namespace WordAudit
open Lean.Grind ParityCode ParityPrice FiveScanOuter BoardCalendar
open FiveIndexCost (depth paths counters)
open PortController (grand)
open PortBill (physical visits)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P} {u : Input F P} {xs:List (Sample F P)} {N:Nat}

theorem sizes (legal:u.Legal) :
    0<grand u ∧ 32*grand u≤physical u.n ∧ physical u.n≤128*grand u := by
  have hm:=legal.1
  have le:=legal.2.1
  unfold physical grand ParityPriceDigits.count Input.n at *
  omega

def jobs (xs:List (Sample F P)) := (xs.map Sample.shot).map Snapshot.task

theorem calendar (axis:Sample.Within N xs)
    (chain:Chain (Sample.NextWeak sc) xs) (few:xs.length≤N) :
    FiveScanCost.total (jobs xs)≤2*N*N+xs.length ∧
    counters (jobs xs)≤paths (jobs xs) ∧ paths (jobs xs)≤12*N*N*depth N := by
  obtain ⟨_,trace,total⟩:=Sample.weakTrack axis chain
  obtain ⟨small,path⟩:=FiveIndexCost.trace trace
  refine ⟨total,small,Nat.le_trans path (Nat.mul_le_mul_right _ ?_)⟩
  rw [List.length_map,List.length_map]
  have a:=Nat.mul_le_mul_right N few
  have b:=Nat.le_self_pow (by decide:2≠0) N
  rw [Nat.pow_two] at b
  simp only [Nat.mul_left_comm xs.length 6,Nat.mul_assoc]
  omega

section
variable {Q O:Type} [IntModule Q] [LE Q] [DecidableLE Q]
    [Std.IsLinearOrder Q] [OrderedAdd Q] [LT Q] [Std.LawfulOrderLT Q]
    {l:FiveAdaptive.Log F Q O}

def spine (N:Nat) (l:FiveAdaptive.Log F Q O) :=
  visits N l + paths l.outer + paths l.inner

theorem audit (pos:0<N) (counts:PortTrace.Counts N l) :
    visits N l + counters l.outer + counters l.inner ≤ spine N l ∧
    spine N l ≤ 74*(N*N)*depth N := by
  obtain ⟨c,r⟩:=PortBill.paths_le counts
  have v:=PortBill.visits_le pos counts
  have d:1≤depth N:=by unfold depth;omega
  have ext:=Nat.mul_le_mul_left (N*N) d
  rw [Nat.mul_one] at ext
  simp only [spine,Nat.pow_two,Nat.mul_assoc] at *
  omega

theorem scheduled [DecidableEq Q] {g:Nat} (sched:PortTrace.Schedule g N l) (hg:0<g) (room:32*g≤N) :
    visits N l + counters l.outer + counters l.inner ≤ spine N l ∧
    spine N l ≤ 74*(N*N)*depth N :=
  audit (by omega) (PortTrace.counts sched hg room)
end

#print axioms calendar
#print axioms scheduled
end WordAudit
