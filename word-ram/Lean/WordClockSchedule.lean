import WordClockConsume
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



open FiveIndexCost (paths depth counters)
open FiveScanCost (total)
open WordRelative.Source

def jobs (ls : List (Invoice F P)) :=
  ls.filterMap fun r => if r.patch.tick=1 then some (task r.tick.base.pre) else none

theorem jobs_cons {m : Slip} {r : WordAudit.Tick F P}
    (act : Actual sc u x y b m) (issued : WordAudit.Issued u x b D E r) :
    jobs (⟨m,r,δ⟩::ls) = if b.ticks=1 then task x.pre :: jobs ls else jobs ls := by
  simp only [jobs,List.filterMap_cons,act.1,issued.whereAt]
  by_cases e : b.ticks=1 <;> simp only [e,↓reduceIte] <;> rfl

theorem paidVisits (p : Chain a D y E bs ts ls) (track : Tracked u x D) :
    (∀ q∈jobs ls,q.xs.length ≤ 6*grand u) ∧
    total (jobs ls) + (live y).length + (plus x).length*(6*grand u) ≤
       (live x).length + (plus y).length*(6*grand u) + ls.length*(3*(6*grand u)+1) := by
  induction p with
  | stop => simp [jobs,total]
  | @cons x a D y z E G b bs r ts m ls δ step pay issued act fee price rest ih =>
    obtain ⟨size,past⟩ := ih pay.next
    have c := consume pay
    rw [jobs_cons act issued,List.length_cons,Nat.succ_mul ls.length]
    by_cases on : b.ticks=1
    · rw [ite_eq_left on]
      constructor
      · intro q mq
        rcases List.mem_cons.mp mq with rfl|later
        · rw [(law pay).size on];exact (length a track).1
        exact size _ later
      have h : total (task x.pre::jobs ls)=
          (misses x b).length+(FiveScan.run (task x.pre)).winner.toList.length+total (jobs ls) := by
        simp only [total,List.map_cons,List.sum_cons,FiveScan.reads,misses,ite_eq_left on]
      rw [h]
      have one : (FiveScan.run (task x.pre)).winner.toList.length≤1 := by
        cases (FiveScan.run (task x.pre)).winner <;> simp
      omega
    rw [ite_eq_right on]
    exact ⟨size,by omega⟩

theorem schedule (h : Phase c₀ ls) :
    (jobs ls).length ≤ 32*grand u ∧
    (∀ q∈jobs ls,q.xs.length≤6*grand u) ∧
    total (jobs ls) ≤ 644*(grand u)^2 ∧
    counters (jobs ls) ≤ paths (jobs ls) ∧
    paths (jobs ls) ≤ 2440*(grand u)^2*depth (6*grand u) := by
  obtain ⟨D,E,bs,ts,t,p⟩ := h.trace
  obtain ⟨ok,track,_⟩ := p.accounts.2.1.path.last t
  obtain ⟨size,reads⟩ := paidVisits p t
  have tr := room c₀.ok t
  have post := Nat.mul_le_mul_right (6*grand u) (length ok track).2
  have count := h.bound.1
  have fee := Nat.mul_le_mul_right (3*(6*grand u)+1) count
  rw [Nat.mul_add _ _ 1] at reads
  have le' : (jobs ls).length≤32*grand u := Nat.le_trans (List.length_filterMap_le _ ls) count
  have num : total (jobs ls) ≤ 644*(grand u)^2 := by
    have hi : grand u ≤ (grand u)^2 := Nat.le_self_pow (by decide : 2≠0) _
    simp only [Nat.pow_two,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm (grand u)] at hi fee post ⊢
    omega
  obtain ⟨lo,up⟩ := FiveIndexCost.collect size
  refine ⟨le',size,num,lo,Nat.le_trans up (Nat.mul_le_mul_right _ ?_)⟩
  have m := Nat.mul_le_mul_right (6*(6*grand u)) le'
  simp only [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm (grand u)] at m num ⊢
  omega

#print axioms paidVisits
#print axioms schedule
end WordClockMin
