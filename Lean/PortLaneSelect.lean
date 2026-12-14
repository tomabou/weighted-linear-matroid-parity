import PortLaneRead

/-! Preserve the selected lane in two dedicated tape words outside the
scratch registers. Extracting the next cursor can freely use all of
its scratch state, including the register that held the old winner. -/
namespace PortLaneSelect
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def select (sender lane : Nat) : List Atom :=
  [.mov 94 83,.inc 94,.inc 94,.get 50 94,
   .lit 94 sender,.save 94 50,.lit 94 lane,.save 94 83]

def resume (lane : Nat) : List Atom := [.lit 70 lane,.get 70 70]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Saved (x y : Ctrl F P) (sender lane : Nat) : Prop where
  left : y.index sender=x.index (x.index 83+2)
  current : y.index lane=x.index 83
  frame : ∀ i, i∉[50,94,sender,lane] → y.index i=x.index i
  values : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem saved {sender lane : Nat} (conf : 100≤sender) (_ml : 100≤lane)
    (sep : sender≠lane) (root : 100≤x.index 83) :
    Saved x (after sc x (select sender lane)) sender lane := by
  have ne (i j : Nat) (il : i≥100) (h : j<100) : i≠j := by omega
  have ne₂ (j : Nat) (h : j<100) : x.index 83+2≠j := by omega
  have sh : x.index 83+1+1=x.index 83+2 := by omega
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i keep
  all_goals try simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at keep
  all_goals try obtain ⟨a,b,c,d⟩ := keep
  all_goals simp [select,after,act,setI,put,sh,conf,sep,Ne.symm sep,
    ne₂ 94 (by decide),ne₂ 50 (by decide),ne sender 50 conf (by decide),
    ne sender 83 conf (by decide),Ne.symm (ne sender 83 conf (by decide)),ne sender 94 conf (by decide),
     *]

theorem run {sender lane : Nat} (conf : 100≤sender) (_ml : 100≤lane)
    (sep : sender≠lane) (root : 100≤x.index 83) :
    ∃ y, Runs sc u (block (select sender lane)) x y 8 ∧ Saved x y sender lane :=
  ⟨_,straight _ _ _ _,saved conf _ml sep root⟩

theorem resume_index {lane : Nat} (ge : 100≤lane) :
    (after sc x (resume lane)).index 70=x.index lane ∧
    ∀ i, i≠70 → (after sc x (resume lane)).index i=x.index i := by
  refine ⟨?_,?_⟩
  · simp [resume,after,act,setI,put,show lane≠70 by omega]
  · intro i hi; simp [resume,after,act,setI,put,hi]

#print axioms run
#print axioms resume_index
end PortLaneSelect
