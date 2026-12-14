import PortLaneEnter

/-! The deadline multiplier is stored in the lane. A both-positive
lane has rate two, so reads the unscaled sum; a plus/idle lane uses
twice the sum. The controller branches on the physical word. -/
namespace PortLaneMode
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def load (lane : Nat) : List Atom :=
  [.lit 94 lane,.get 94 94,.inc 94,.inc 94,.inc 94,.inc 94,.inc 94,.get 85 94]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem static {lane : Nat} (slot : 100≤lane) (loc : 100≤x.index lane) :
    let z := after sc x (load lane)
    z.index 85=x.index (x.index lane+5) ∧
    (∀ i, i≠85 → i≠94 → z.index i=x.index i) ∧
    z.value=x.value ∧ z.field=x.field ∧ z.result=x.result := by
  have sh : x.index lane+1+1+1+1+1=x.index lane+5 := by omega
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · simp [load,after,act,setI,put,sh,show lane≠94 by omega,show x.index lane+5≠94 by omega]
  · intro i hi hj; simp [load,after,act,setI,put,hi,hj]

theorem branch {lane : Nat} {a b : Cmd} {y : Ctrl F P} {n : Nat} {mode : Bool}
    (lo : 100≤lane) (loc : 100≤x.index lane) (zero : x.index 65=0)
    (word : x.index (x.index lane+5)=if mode then 1 else 0)
    (run : Runs sc u (if mode then a else b) (after sc x (load lane)) y n) :
    Runs sc u (block (load lane) ;;ₚ fork (.le 85 65) b a) x y (n+10) := by
  let z := after sc x (load lane)
  obtain ⟨q,frame,_,_,_⟩ := static (sc:=sc) lo loc
  have v : z.index 65=0 := (frame 65 (by decide) (by decide)).trans zero
  have lead : Runs sc u (block (load lane)) x z 8 := straight sc u x _
  change z.index 85=x.index (x.index lane+5) at q
  cases mode
  · have yes : test z (.le 85 65) := by simp [test,q,v,word]
    exact (lead.seq (Runs.yes yes run a)).mono (by omega)
  · have no : ¬test z (.le 85 65) := by simp [test,q,v,word]
    exact (lead.seq (Runs.no no run b)).mono (by omega)

#print axioms branch
end PortLaneMode
