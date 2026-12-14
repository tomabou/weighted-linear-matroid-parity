import PortLaneSelect

/-! The next winner is always loaded from the physical tournament
root. The chosen lane and sender are copied only in the nonempty branch. -/
namespace PortLaneRoot
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def load (root : Nat) : List Atom := [.lit 83 root,.get 83 83,.get 83 83,.lit 65 0]
def program (root sender lane : Nat) : Cmd :=
  block (load root) ;;ₚ fork (.le 83 65) skip (block (PortLaneSelect.select sender lane))

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem loaded {root : Nat} (high : 100≤root) (atRoot : 100≤x.index root) :
    let z := after sc x (load root)
    z.index 83=x.index (x.index root) ∧ z.index 65=0 ∧
    (∀ i, i≠83 → i≠65 → z.index i=x.index i) ∧
    z.value=x.value ∧ z.field=x.field ∧ z.result=x.result := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · simp [load,after,act,setI,put,show root≠83 by omega,show x.index root≠83 by omega]
  · simp [load,after,act,setI,put]
  · intro i a b; simp [load,after,act,setI,put,a,b]

theorem runWithZero {root sender lane : Nat} (high : 100≤root) (atRoot : 100≤x.index root)
    (left : 100≤sender) (right : 100≤lane) (sep : sender≠lane)
    (candidate : x.index (x.index root)=0 ∨ 100≤x.index (x.index root)) :
    ∃ z, Runs sc u (program root sender lane) x z 14 ∧
      z.index 83=x.index (x.index root) ∧
      (z.index 83≠0 → z.index lane=z.index 83 ∧ z.index sender=x.index (z.index 83+2)) ∧
      (∀ i, i∉[50,65,83,94,sender,lane] → z.index i=x.index i) ∧
      z.value=x.value ∧ z.field=x.field ∧ z.result=x.result ∧ z.index 65=0 := by
  let a := after sc x (load root)
  obtain ⟨winner,zero,keep,value,field,result⟩ := loaded (sc:=sc) high atRoot
  change a.index 83=x.index (x.index root) at winner
  change a.index 65=0 at zero
  have ha : Runs sc u (block (load root)) x a 4 := straight sc u x (load root)
  obtain e | e := candidate
  · have quit : test a (.le 83 65) := by simp [test,winner,zero,e]
    refine ⟨a,(ha.seq (Runs.yes quit (Runs.skip _ _ _) _)).mono (by decide),winner,?_,?_,value,field,result,zero⟩
    · intro bad; exact False.elim (bad (winner.trans e))
    · intro i good
      simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at good
      exact keep _ good.2.2.1 good.2.1
  · have choose : ¬test a (.le 83 65) := by simp [test,winner,zero]; omega
    obtain ⟨z,r,save⟩ := PortLaneSelect.run (sc:=sc) (u:=u) (x:=a) left right sep (by rw [winner];exact e)
    have same83 : z.index 83=a.index 83 := save.frame _ (by simp <;> omega)
    refine ⟨z,ha.seq (Runs.no choose r skip),same83.trans winner,?_,?_,
      save.values.trans value,save.field.trans field,save.result.trans result,?_⟩
    · intro _
      rw [same83]
      exact ⟨save.current,save.left.trans (keep _ (by omega) (by omega))⟩
    · intro i good
      simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at good
      exact (save.frame i (by simp [good.1,good.2.2.2.1,good.2.2.2.2.1,good.2.2.2.2.2])).trans
        (keep i good.2.2.1 good.2.1)

    · exact (save.frame 65 (by simp;omega)).trans zero

theorem run {root sender lane : Nat} (high : 100≤root) (atRoot : 100≤x.index root)
    (left : 100≤sender) (right : 100≤lane) (sep : sender≠lane)
    (candidate : x.index (x.index root)=0 ∨ 100≤x.index (x.index root)) :
    ∃ z, Runs sc u (program root sender lane) x z 14 ∧
      z.index 83=x.index (x.index root) ∧
      (z.index 83≠0 → z.index lane=z.index 83 ∧ z.index sender=x.index (z.index 83+2)) ∧
      (∀ i, i∉[50,65,83,94,sender,lane] → z.index i=x.index i) ∧
      z.value=x.value ∧ z.field=x.field ∧ z.result=x.result := by
  obtain ⟨z,r,a,b,c,d,e,f,_⟩ := runWithZero (sc:=sc) (u:=u) high atRoot left right sep candidate
  exact ⟨z,r,a,b,c,d,e,f⟩

#print axioms runWithZero
#print axioms run
end PortLaneRoot
