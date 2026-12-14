import PortArmRetag
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Initialize the parallel cursors and select the sole new tag
from the observed predecessor (source vs normal) and fresh bud. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open PortChart.Exit.Sweeper.Evict (roster pick pairs)
open PortRoster.Stem (encode)
namespace Donor
variable {tag : Nat→Option Nat} {keys ds : List Nat} {seat : Option Nat} {a d : Nat}

def issue := fork (.le 24 11) (block [.lit 19 0]) (block [.mov 19 23,.inc 19])
def seed : List Atom := [.mov 13 12,.mov 20 12]
def settle : List Atom := [.mov 14 20,.inc 14,.lit 11 0,.lit 15 0]
def prepare := block seed ;;ₚ hop 12 1 2 ;;ₚ hop 13 1 8 ;;ₚ hop 20 1 9 ;;ₚ block settle
def place := issue ;;ₚ prepare

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem role (sc : Scalars P) (u : Input F P) (prev : x.index 24=encode seat)
    (bud : x.index 23=b) (zero : x.index 11=0) :
    ∃ y, Runs sc u issue x y 4 ∧ Untouched x y 19 19 ∧
      y.index 19=encode (seat.map (fun _=>b)) := by
  cases seat with
  | none =>
    have e : test x (.le 24 11) := by rw [test,prev,zero];decide
    exact ⟨_,(Runs.yes e (straight sc u x [.lit 19 0]) _).mono (by decide),
      ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,rfl⟩
  | some p =>
    have e : ¬test x (.le 24 11) := by rw [test,prev,encode,zero];omega
    exact ⟨_,(Runs.no e (straight sc u x [.mov 19 23,.inc 19]) _).mono (by decide),
      ⟨fun _ l=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩,
      congrArg Nat.succ bud⟩

theorem prepareRun (sc : Scalars P) (u : Input F P) (ptr : x.index 12=T) (dim : x.index 1=N)
    (val : x.index 19=encode seat) (top : x.index 26=owner T N k) :
    ∃ y, Runs sc u prepare x y (28*N+12) ∧ Untouched x y 10 21 ∧
      Ptr T N k 0 seat y ∧ y.index 14=head T N+1 := by
  let a := after sc x seed
  let v := jumped a 12 2 N
  let w := jumped v 13 8 N
  let r := jumped w 20 9 N
  let y := after sc r settle
  have i := hopRun sc u a 12 1 2 (by decide) (by decide) (by decide)
  have j := hopRun sc u v 13 1 8 (by decide) (by decide) (by decide)
  have m := hopRun sc u w 20 1 9 (by decide) (by decide) (by decide)
  rw [show a.index 1=N from dim] at i
  rw [show v.index 1=N from dim] at j
  rw [show w.index 1=N from dim] at m
  have ini : Runs sc u (block seed) x a 2 := straight sc u x seed
  have fin : Runs sc u (block settle) r y 4 := straight sc u r settle
  have cursor : y.index 20=head T N := by
    change x.index 12+N*9=_
    unfold head;omega
  refine ⟨y,(ini.seq (i.seq (j.seq (m.seq fin)))).mono (by omega),
    ⟨?_,rfl,rfl,rfl⟩,⟨?_,?_,rfl,dim,rfl,val,top,cursor⟩,congrArg Nat.succ cursor⟩
  · intro l hi
    simp [y,r,w,v,a,jumped,after,act,settle,seed,setI,put,
      show l≠11 by omega,show l≠12 by omega,show l≠13 by omega,show l≠14 by omega,
      show l≠15 by omega,show l≠20 by omega]
  · change x.index 12+N*2=_
    unfold owner;omega
  change x.index 12+N*8=_
  unfold bank;omega

#print axioms role
#print axioms prepareRun
end Donor
end PortArm
