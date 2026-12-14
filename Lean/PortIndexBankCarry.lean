import PortIndexBankJoin
/-! Keep the separator between adjacent joined pairs and compact it left.
The source is always at or above the output cursor; a separated copy
works even when source and destination coincide. -/
namespace PortIndexBankCarry
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def copy : List Atom := [.get 85 80,.save 81 85,.inc 80,.inc 81]
def mark : List Atom := [.dec 82,.lit 83 1]
def carry : Cmd := block copy ;;ₚ block mark
def shrink : List Atom := [.dec 82,.lit 83 0]
def body : Cmd :=
  PortIndexBankJoin.program ;;ₚ block shrink ;;ₚ fork (.le 82 84) skip carry

def loop : Cmd := PortChart.loop (.le 82 84) body
def flush : Cmd := fork (.le 83 84) skip (block copy)
def pass : Cmd := loop ;;ₚ flush

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Copied (x y : Ctrl F P) : Prop where
  i : y.index 80=x.index 80+1
  o : y.index 81=x.index 81+1
  word : y.index (x.index 81)=x.index (x.index 80)
  low : ∀ i, i∉[80,81,85] → i≠x.index 81 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem copied (inLo : 100≤x.index 80) (outLo : 100≤x.index 81) : Copied x (after sc x copy) := by
  have a (j : Nat) (lo : j<100) : j≠x.index 81 := by omega
  have b (j : Nat) (lo : j<100) : x.index 81≠j := by omega
  have c : x.index 80≠85 := by omega
  refine ⟨?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i h k
  all_goals simp [copy,after,act,setI,put,c,a 80 (by decide),a 81 (by decide),b 80 (by decide),b 81 (by decide)]
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at h
  all_goals simp [*]

structure Carried (x y : Ctrl F P) : Prop where
  i : y.index 80=x.index 80+1
  o : y.index 81=x.index 81+1
  left : y.index 82=x.index 82-1
  trail : y.index 83=1
  word : y.index (x.index 81)=x.index (x.index 80)
  keep : ∀ i, i∉[80,81,82,83,85] → i≠x.index 81 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem carried (inLo : 100≤x.index 80) (outLo : 100≤x.index 81) :
    ∃ y, Runs sc u carry x y 6 ∧ Carried x y := by
  let a := after sc x copy
  let y := after sc a mark
  have data : Copied x a := copied inLo outLo
  have fr (i : Nat) (ib : i≠82) (it : i≠83) : y.index i=a.index i := by
    simp [y,mark,after,act,setI,put,ib,it]
  have left : y.index 82=a.index 82-1 := by simp [y,mark,after,act,setI,put]
  have trail : y.index 83=1 := by simp [y,mark,after,act,setI,put]
  refine ⟨y,(straight _ _ _ _).seq (straight _ _ _ _),
    ⟨(fr _ (by decide) (by decide)).trans data.i,(fr _ (by decide) (by decide)).trans data.o,
      ?_,trail,(fr _ (by omega) (by omega)).trans data.word,?_,data.val,data.field,data.res⟩⟩
  · rw [left,data.low _ (by decide) (by omega)]
  · intro i skip apart
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at skip
    exact (fr _ (by grind only) (by grind only)).trans (data.low _ (by simp;grind only) apart)

#print axioms copied
#print axioms carried
end PortIndexBankCarry
