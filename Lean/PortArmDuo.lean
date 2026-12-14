import PortArmPour
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Pair of complete walks, exposing their two root slots separately
from the unconsumed packed suffixes. -/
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

structure Cursor (T N : Nat) (x : Ctrl F P) (w : Cutout) : Prop where
  left : View T N x 12 13 w.xs
  right : View T N x 14 15 w.ys
  i : x.index 16=slot T w.i
  j : x.index 17=slot T w.j
  fitI : w.i<N
  fitJ : w.j<N
  zero : x.index 11=0

def advance : List Atom :=
  [.get 16 12,.get 17 14,.inc 12,.inc 14,.lit 11 0,.lit 18 1]

def duo := block [.mov 27 12] ;;ₚ pour 30 7 12 13 ;;ₚ pour 31 8 14 15 ;;ₚ block advance


theorem View.tail (v : View T N x a b (i::xs)) (l : y.index a=x.index a+1)
    (r' : y.index b=x.index b) (same : ∀ i,x.index a≤i→i<x.index b→y.index i=x.index i) :
    View T N y a b xs := by
  exact ⟨by rw [l,r']; exact v.pile.pop.2.2.move (fun j h=>same _ (by omega)),
    by rw [l];exact Nat.le_succ_of_le v.lo,by rw [r'];exact v.hi,
    fun j m=>v.fit _ (List.mem_cons_of_mem _ m)⟩


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem advanceRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (v : View T N x 12 13 (i::xs)) (w : View T N x 14 15 (j::ys)) :
    ∃ y, Runs sc u (block advance) x y 6 ∧ Untouched x y 11 18 ∧
      Cursor T N y ⟨i,j,xs,ys⟩ ∧ y.index 18=1 := by
  let y := after sc x advance
  have frame : Untouched x y 11 18 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j h;simp only [y,advance,after,act]; repeat rw [set_ne _ _ (by omega)]
  have lo := v.lo
  have lo' := w.lo
  unfold limit at lo lo'
  refine ⟨y,straight sc u x _,frame,⟨v.tail ?_ ?_ (fun i hi _ => frame.same _ (by omega)),
    w.tail ?_ ?_ (fun i hi _=>frame.same _ (by omega)),?_,?_,v.fit _ (by simp),
    w.fit _ (by simp),?_⟩,set_eq _ _ _⟩
  all_goals simp [y,advance,after,act,setI,put,show x.index 14≠16 by omega,v.pile.pop.1,w.pile.pop.1]

theorem duoRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (base : x.index 12=T) (dim : x.index 1=N)
    (dir : Directory T N x s) (i₀ : x.index 30=a) (j₀ : x.index 31=b)
    (sm : a<N) (sn : b<N) (one : Journey s N a (i::xs)) (two : Journey s N b (j::ys)) :
    ∃ y, Runs sc u duo x y (46*N+27) ∧ Keep x y 10 36 (limit T N) (T+8*N) ∧
      Cursor T N y ⟨i,j,xs,ys⟩ ∧ y.index 18=1 := by
  let m := setI x 27 (x.index 12)
  have start : Runs sc u (block [.mov 27 12]) x m 1 := straight sc u _ _
  have ctx : Directory T N m s := dir.copy (fun j l _=>set_ne _ _ (by omega))
  obtain ⟨z,e,f,F₁,V₁,R₁,v,edge⟩ := pourRun sc u low ((set_eq _ _ _).trans base)
    ((set_ne _ _ (by decide)).trans dim) ctx (a:=30) ((set_ne _ _ (by decide)).trans i₀)
    (by decide) sm one 7 12 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have l : Keep m z 11 21 (limit T N) (T+7*N) :=
    ⟨fun _ h k=>f _ (by omega) (by omega) (by omega) (by omega) (by omega) k,F₁,V₁,R₁⟩
  have dir' := l.directory (by omega) (Nat.le_refl _) ctx
  have base' : z.index 27=T :=
    (l.same 27 (by decide) (by unfold limit;omega)).trans ((set_eq _ _ _).trans base)
  have small (j : Nat) (a : j≠27) (b : j<11 ∨ 21<j) (c : j<36) :
      z.index j=x.index j :=
    (l.same _ b (by unfold limit;omega)).trans (set_ne _ _ a)
  obtain ⟨w,e',g,F₂,V₂,R₂,w',_⟩ := pourRun sc u low base'
    ((small _ (by decide) (by decide) (by decide)).trans dim) dir'
    (a:=31) ((small _ (by decide) (by decide) (by decide)).trans j₀)
    (by decide) sn two 8 14 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have r : Keep z w 11 21 (T+7*N) (T+8*N) :=
    ⟨fun _ h k=>g _ (by omega) (by omega) (by omega) (by omega) (by omega) k,F₂,V₂,R₂⟩
  have ho := v.lo
  unfold limit at ho
  have v' := v.move (y:=w) (g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
    (g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
    (fun i h h'=>r.same _ (by omega) (by omega))
  obtain ⟨y,last,k,res,flag⟩ := advanceRun sc u low v' w'
  refine ⟨y,(start.seq (e.seq (e'.seq last))).mono (by omega),⟨?_,
    k.field.trans (F₂.trans F₁),k.val.trans (V₂.trans V₁),k.res.trans (R₂.trans R₁)⟩,res,flag⟩
  intro i a b
  unfold limit at b
  exact (k.same _ (by omega)).trans ((r.same _ (by omega) (by omega)).trans
     ((l.same _ (by omega) (by unfold limit;omega)).trans (set_ne _ _ (by omega))))

#print axioms duoRun
end Stack
end PortArm
