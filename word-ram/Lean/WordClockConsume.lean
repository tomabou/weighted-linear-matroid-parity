import WordClockLaw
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



theorem length (a : Ready sc u x) (t : Tracked u x D) :
    (axes x).length ≤ 6*grand u ∧ (plus x).length ≤ 6*grand u := by
  obtain ⟨_,v⟩ := t
  have q := (a.state.bounded v).2
  exact ⟨q,Nat.le_trans (List.length_filter_le _ _) q⟩

theorem room (a : Ready sc u x) (t : Tracked u x D) :
    (live x).length ≤ (plus x).length*(6*grand u) := by
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [FiveScan.extent]
  exact Nat.mul_le_mul_left _ (length a t).1

theorem distinct (a : Ready sc u x) : (live x).Nodup := by
  have h := a.state.mounted.st.armed.ready.live.sparse.1
  exact (FiveScan.distinct (h.filter _) h).filter _

theorem consume (p : Debit a D y E b) :
    (misses x b).length + (live y).length + (plus x).length*(6*grand u) ≤
      (live x).length + (plus y).length*(6*grand u) + 3*(6*grand u) := by
  let keep := (live y).filter (fun g => decide (g.1∈plus x ∧ g.2∈axes x))
  have carry {g : Nat × Nat} (m : g∈keep) : g∈live x ∧ g∉misses x b := by
    obtain ⟨m,con⟩ := List.mem_filter.mp m
    obtain ⟨l,r⟩ := _root_.of_decide_eq_true con
    exact (law p).after g m l r
  have nd : (misses x b ++ keep).Nodup :=
    List.nodup_append.mpr ⟨(law p).nd,(distinct p.after).filter _,
      fun _ m _ k e => (carry k).2 (e ▸ m)⟩
  have old : misses x b ++ keep ⊆ live x := by
    intro g m
    rcases List.mem_append.mp m with u|u
    · exact (law p).live u
    exact (carry u).1
  have spent := FiveScanCost.capacity nd old
  rw [List.length_append] at spent
  obtain ⟨i,j,sub⟩ := stepAxes p
  have total : live y ⊆ keep ++ FiveScan.grid (birth x y) (axes y) ++
      FiveScan.grid (plus y) [i,j] := by
    intro g m
    obtain ⟨l,r,_⟩ := member.mp m
    by_cases hl : g.1∈plus x
    · by_cases hr : g.2∈axes x
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_filter.mpr ⟨m,decide_eq_true ⟨hl,hr⟩⟩))
      have e := sub r
      simp only [List.mem_cons] at e
      exact List.mem_append_right _ (FiveScan.inside.mpr ⟨l,by simp;grind only⟩)
    exact List.mem_append_left _ (List.mem_append_right _
      (FiveScan.inside.mpr ⟨List.mem_filter.mpr ⟨l,decide_eq_true hl⟩,r⟩))
  have freshFee := FiveScanCost.capacity (distinct p.after) total
  rw [List.length_append,List.length_append,FiveScan.extent,FiveScan.extent] at freshFee
  have pay := debitKey p
  simp only [keys,newKeys,List.length_map] at pay
  have size := length p.after p.next
  have mult := Nat.mul_le_mul_right (6*grand u) pay
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at mult
  have add := Nat.mul_le_mul_left (birth x y).length size.1
  simp only [List.length_cons,List.length_nil] at freshFee
  omega

#print axioms consume
end WordClockMin
