import WordClockSchedule
namespace WordClockMin
open WordOrbit WordOrbit.Raw WordOrbit.Address
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open ParityGuard (advance)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}
  {g : Nat × Nat} {ls : List (Invoice F P)} {ts : List (WordAudit.Tick F P)}
  {c₀ : Cursor sc u}



def reserve (u : Input F P) (x : Sheet F P) :=
  (live x).length + 36*(grand u)^2 - (plus x).length*(6*grand u)

theorem unlocked (a : Ready sc u x) (t : Tracked u x D) :
    reserve u x + (plus x).length*(6*grand u) = (live x).length + 36*(grand u)^2 := by
  have grow := Nat.mul_le_mul_right (6*grand u) (length a t).2
  rw [show 6*grand u*(6*grand u)=36*(grand u)^2 by
    simp only [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm (grand u)];omega] at grow
  unfold reserve;omega

theorem available (a : Ready sc u x) (t : Tracked u x D) :
    reserve u x ≤ 36*(grand u)^2 := by
  have := room a t;unfold reserve;omega

theorem credit (p : Debit a D y E b) (t : Tracked u x D) :
    (misses x b).length + reserve u y ≤ reserve u x + 18*grand u := by
  have := unlocked a t;have := unlocked p.after p.next;have := consume p
  omega

theorem cost (p : Debit a D y E b) (t : Tracked u x D) (on : b.ticks=1) :
    FiveScan.reads (task x.pre) + reserve u y ≤ reserve u x + (18*grand u+1) := by
  have h := credit p t
  rw [misses,ite_eq_left on] at h
  have w : (FiveScan.run (task x.pre)).winner.toList.length≤1 := by
    cases (FiveScan.run (task x.pre)).winner <;> simp
  unfold FiveScan.reads;omega

#print axioms credit
#print axioms available
#print axioms cost
end WordClockMin
