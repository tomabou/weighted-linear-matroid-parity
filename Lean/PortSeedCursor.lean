import PortScanBand
import PortScanStage
import PortSeedStart

/-! Place the first persistent cursor beyond both the fixed banks and the
owner-marker bands. This uses one linear unary stride, with no dynamic
offset hidden in the program. Scratch 11 is saved across the stride. -/
namespace PortSeedCursor
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortScanRecovered (Ready)
open TensorBlocks (Table)
open StencilPort (header)
open PortBill (physical)
open PortScanArena (dynamic)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u : Input F P} {R : Nat}

open PortChart.Replay (hop jumped hopRun)

def goto := block [.mov 61 11,.mov 60 97] ;;ₚ hop 60 1 488 ;;ₚ block [.mov 11 61]

theorem stride (sc : Scalars P) (dim : y.index 1=physical u.n)
    (high : y.index 97=R+24*physical u.n) :
    ∃ z, Runs sc u goto y z (491*physical u.n+5) ∧ z.index 60=dynamic u.n R ∧
      (∀ i, i≠60 → i≠61 → z.index i=y.index i) ∧ z.value=y.value ∧
      z.field=y.field ∧ z.result=y.result := by
  let v := after sc y [.mov 61 11,.mov 60 97]
  have base : v.index 1=physical u.n := dim
  have mid := hopRun sc u v 60 1 488 (by decide) (by decide) (by decide)
  rw [base] at mid
  let w := jumped v 60 488 (physical u.n)
  refine ⟨after sc w [.mov 11 61],?_,?_,?_,rfl,rfl,rfl⟩
  · have start := straight sc u y [.mov 61 11,.mov 60 97]
    have close := straight sc u w [.mov 11 61]
    exact ((start.seq mid).seq close).mono (by simp only [List.length_cons,List.length_nil];omega)
  · change y.index 97+physical u.n*488=_
    rw [high]
    unfold dynamic
    omega
  · intro i b c
    by_cases a : i=11
    · subst i;rfl
    simp only [after,act,setI,put,v,w,jumped,a,b,c,↓reduceIte]

#print axioms stride
end PortSeedCursor

