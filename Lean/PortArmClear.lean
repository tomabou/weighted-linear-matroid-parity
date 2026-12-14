import PortArmScratch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Sweep the N mark words with an ordinary stride-four cursor. -/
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

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}

def wipe : List Atom := [.save 19 20,.inc 19,.inc 19,.inc 19,.inc 19,.inc 21]
def erase := loop (.le 1 21) (block wipe)
def clear := block [.mov 19 12] ;;ₚ hop 19 1 2 ;;ₚ block [.lit 20 0,.lit 21 0] ;;ₚ erase


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem eraseRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (n : Nat) (len : k+n=N) (p : x.index 19=owner T N k)
    (i : x.index 21=k) (z : x.index 20=0) (dim : x.index 1=N) :
    ∃ y, Runs sc u erase x y (8*n+1) ∧ Scratch T N x y ∧
      ∀ j,j<N→y.index (owner T N j)=if k≤j then 0 else x.index (owner T N j) := by
  induction n generalizing x k with
  | zero =>
    have h : test x (.le 1 21) := by rw [test,dim,i];omega
    exact ⟨x,Runs.stop sc u h _,Scratch.refl _ _ _,fun j h=>by rw [if_neg (by omega)]⟩
  | succ n ih =>
    have h : ¬test x (.le 1 21) := by rw [test,dim,i];omega
    let b := setI x (owner T N k) 0
    let x' := after sc b [.inc 19,.inc 19,.inc 19,.inc 19,.inc 21]
    have old : act sc x (.save 19 20)=b := by rw [act,p,z]
    have e := straight sc u x wipe
    rw [wipe,after,old] at e
    have run : Runs sc u (block wipe) x x' 6 := e
    have l : 36<owner T N k := by unfold owner;omega
    have m : Scratch T N x b := Scratch.store _ _ _ _ (by omega)
    have f : Untouched b x' 18 23 := by
      refine ⟨?_,rfl,rfl,rfl⟩
      intro j o;simp only [x',after,act];repeat rw [set_ne _ _ (by omega)]
    have f' : Scratch T N x x' := m.trans (Scratch.fresh _ _ f)
    have at' : x'.index 19=owner T N (k+1) := by
      have step : owner T N (k+1)=owner T N k+4 := by unfold owner;omega
      simp [step,x',after,act,b,setI,put,show 19≠owner T N k by omega,p]
    have ix : x'.index 21=k+1 := by
      simp [x',after,act,b,setI,put,show 21≠owner T N k by omega,i]
    have curr : x'.index 20=0 := by
      simp [x',after,act,b,setI,put,show 20≠owner T N k by omega,z]
    have dim' := (f'.same _ (by decide) (by intro j h; unfold owner;omega)).trans dim
    obtain ⟨y,q,w,res⟩ := ih (k:=k+1) (by omega) at' ix curr dim'
    refine ⟨y,(Runs.again h run q).mono (by omega),f'.trans w,?_⟩
    intro j m
    rw [res _ m,f.same _ (by unfold owner;omega)]
    by_cases a : j=k
    · subst j;rw [if_neg (by omega),if_pos (by omega),show b.index _=_ from set_eq _ _ _]
    · unfold b
      rw [set_ne _ _ (by unfold owner;omega)]
      split <;> split <;> first | rfl | omega

theorem clearRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (base : x.index 12=T) (dim : x.index 1=N) :
    ∃ y, Runs sc u clear x y (13*N+6) ∧ Scratch T N x y ∧ Painted T N y [] := by
  let b := setI x 19 (x.index 12)
  have start : Runs sc u (block [.mov 19 12]) x b 1 := straight sc u _ _
  have e := hopRun sc u b 19 1 2 (by decide) (by decide) (by decide)
  rw [show b.index 1=N from (set_ne _ _ (by decide)).trans dim] at e
  let c := jumped b 19 2 N
  let v := setI (setI c 20 0) 21 0
  have setup : Runs sc u (block [.lit 20 0,.lit 21 0]) c v 2 := straight sc u _ _
  have m : Scratch T N x v := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j lo _
    simp only [v,c,b,jumped];repeat rw [set_ne _ _ (by omega)]
  have ptr : v.index 19=owner T N 0 := by
    simp [v,c,b,jumped,setI,put,base,owner,Nat.mul_comm]
  have dim' := (m.same _ (by decide) (by intro j h; unfold owner;omega)).trans dim
  obtain ⟨y,q,w,res⟩ := eraseRun sc u low N (by omega) ptr (set_eq _ _ _)
    ((set_ne _ _ (by decide)).trans (set_eq _ _ _)) dim'
  exact ⟨y,(start.seq (e.seq (setup.seq q))).mono (by omega),m.trans w,
    fun j h=>by simp [res _ h]⟩

#print axioms clearRun
end Stack
end PortArm
