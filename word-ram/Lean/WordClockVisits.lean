import WordClockTrace
import FiveIndexCost

namespace WordClockTrace
open Lean.Grind FiveScanTree FiveScan FiveScanFast
variable {F Q S : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q]
    [Std.IsLinearOrder Q] [OrderedAdd Q] [LT Q] [Std.LawfulOrderLT Q]
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
abbrev Job (F Q : Type) := Task Nat Nat Q F
abbrev Key := Nat × Nat
variable (a : Job F Q) (step : S → Option (Key × S)) (seq : S → List Key)

def path : Nat → Tree Key S → List (Key × Key)
  | 0,_ => []
  | n+1,t =>
    match top t with
    | none => []
    | some e =>
      if lookup a e = 0 then
        repair (earlier a) step t ++ path n (pop (earlier a) step t).1
      else []

theorem visit (cursor : Cursor step seq) (n : Nat) (t : Tree Key S)
    (g : Good (earlier a) seq t)
    (cover : ∀ e∈model (earlier a) seq t, Listed a e) :
    Valid (Listed a) (path a step n t) ∧
      (path a step n t).length≤2*(walk a step n t).2 := by
  induction n generalizing t with
  | zero => exact ⟨fun _ m => by contradiction,Nat.zero_le _⟩
  | succ n ih =>
    rw [path,walk]
    cases eq : top t with
    | none => exact ⟨fun _ m => by contradiction,Nat.zero_le _⟩
    | some e =>
      by_cases nz : lookup a e=0
      · simp only [ite_eq_left nz,List.length_append]
        obtain ⟨ok,c⟩ := cost (earlier a) step seq cursor g cover
        obtain ⟨r,s,_⟩ := serving (earlier a) step seq cursor g
        obtain ⟨ok',c'⟩ := ih _ r (by rw [s];exact fun _ m => cover _ (List.mem_of_mem_tail m))
        exact ⟨ok.append ok',by omega⟩
      simp only [ite_eq_right nz]
      exact ⟨fun _ m => by contradiction,Nat.zero_le _⟩

def contests :=
  WordClockTrace.start (eventTree a) ++ path a (FiveScanFast.step a) (a.xs.length*a.xs.length) (eventTree a)

theorem actual :
    Valid (Listed a) (contests a) ∧ (contests a).length ≤ 4*a.xs.length+2*FiveIndexCost.counter a := by
  obtain ⟨g,d⟩ := built (earlier a) (FiveScanFast.step a) (series a) (levels a) (starts a)
  have cover : ∀ e∈model (earlier a) (series a) (eventTree a), Listed a e := by
    rw [sameOrder];exact fun e m => (listed a).mp m
  obtain ⟨v,s⟩ := init _ _ g cover
  obtain ⟨v',s'⟩ := visit a _ _ (FiveScanFast.cursor a) (a.xs.length*a.xs.length) _ g cover
  refine ⟨v.append v',?_⟩
  rw [contests,List.length_append]
  apply Nat.add_le_add _ s'
  rw [d,levels,Nat.pow_succ] at s
  unfold eventTree levels
  by_cases pos : 2*a.xs.length=0
  · have e : a.xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,starts,build,start,join,duel,top]
  have := Nat.log2_self_le pos
  omega

#print axioms visit
#print axioms actual
end WordClockTrace
