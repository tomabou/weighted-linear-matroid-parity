import PortDoorRaster
import PortSwingPass
namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem mux {a b : Cmd} (d : Check)
    (h : Runs sc u a x (setI x r i) m) (g : Runs sc u b x (setI x r j) n) :
    Runs sc u (fork d a b) x (setI x r (if test x d then i else j)) (max m n + 2) := by
  by_cases e:test x d
  · rw [ite_eq_left e]
    exact (Runs.yes e h b).mono (by omega)
  rw [ite_eq_right e]
  exact (Runs.no e g a).mono (by omega)

structure Cycle (x : Ctrl F P) (B C U L N i : Nat) : Prop where
  dim : x.index 1=N
  top : x.index 35=L
  zero : x.index 10=0
  pos : x.index 11=i
  mask : x.index 12=B+i
  hi : x.index 13=14
  lo : x.index 14=13
  tick : x.index 15=13+i%2
  floor : x.index 16=C+i
  dst : x.index 17=U+i

theorem Cycle.toggle (a : Cycle x B C U L N i) :
    x.index (x.index 15)=13+(i+1)%2 := by
  rw [a.tick]
  rcases show i%2=0 ∨ i%2=1 by omega with h|h
  · rw [h,show 13+0=13 by decide,a.hi];omega
  rw [h,show 13+1=14 by decide,a.lo];omega

theorem Cycle.move (a : Cycle x B C U L N i)
    (eq:∀j,j≤17∨j=35→y.index j=x.index j) : Cycle y B C U L N i :=
  ⟨(eq _ (by decide)).trans a.dim,(eq _ (by decide)).trans a.top,
    (eq _ (by decide)).trans a.zero,(eq _ (by decide)).trans a.pos,
    (eq _ (by decide)).trans a.mask,(eq _ (by decide)).trans a.hi,(eq _ (by decide)).trans a.lo,
    (eq _ (by decide)).trans a.tick,(eq _ (by decide)).trans a.floor,(eq _ (by decide)).trans a.dst⟩

def firstOps : List Atom := [.get 18 12,.get 19 16,.mov 20 11,.inc 20,.inc 20]
def bareChoice := fork (.le 35 11) (block [.lit 21 0])
  (fork (.le 18 10) (block [.lit 21 0])
    (fork (.le 19 10)
      (fork (.le 15 14) (block [.mov 21 20]) (block [.mov 21 11]))
      (block [.lit 21 0])))
def bareRead := block firstOps ;;ₚ bareChoice

theorem bareCut (sc : Scalars P) (u : Input F P)
    (a : Cycle x B C U L N i)
    (left:x.index 18=l) (right:x.index 19=r) (jump:x.index 20=i+2) :
    Runs sc u bareChoice x (setI x 21
      (if i<L ∧ l≠0 ∧ r=0 then ForestLine.mate i+1 else 0)) 9 := by
  have g:=mux (.le 35 11) (straight sc u x [.lit 21 0])
   (mux (.le 18 10) (straight sc u x [.lit 21 0])
     (mux (.le 19 10)
       (mux (.le 15 14) (straight sc u x [.mov 21 20]) (straight sc u x [.mov 21 11]))
         (straight sc u x [.lit 21 0])))
  simp only [test,a.top,a.pos,a.zero,left,right,a.tick,a.lo,jump] at g
  have e : (if L≤i then 0 else if l≤0 then 0 else
     if r≤0 then (if 13+i%2≤13 then i+2 else i) else 0) =
     (if i<L ∧ l≠0 ∧ r=0 then ForestLine.mate i+1 else 0) := by
    unfold ForestLine.mate
    repeat' first | split | omega
  rw [e] at g
  exact g

theorem bareReadRun (sc : Scalars P) (u : Input F P)
    (a : Cycle x B C U L N i) (high:49≤C) :
    ∃y,Runs sc u bareRead x y 14 ∧ Untouched x y 18 21 ∧
      Cycle y B C U L N i ∧ y.index 21=flatWord L x.index B C i := by
  let v:=after sc x firstOps
  have b : Cycle v B C U L N i:=a.move (by
    intro j h;unfold v;simp only [firstOps,after,act];repeat rw [set_ne _ _ (by omega)])
  have l : v.index 18=x.index (B+i):=by change x.index (x.index 12)=_;rw [a.mask]
  have r : v.index 19=x.index (C+i):=by
    change (setI x 18 (x.index (x.index 12))).index (x.index 16)=_
    rw [a.floor,set_ne _ _ (by omega)]
  have e : v.index 20=i+2:=by change x.index 11+1+1=_;rw [a.pos]
  have h:=bareCut sc u b l r e
  exact ⟨_,(straight sc u x firstOps).seq h,
    ⟨by intro j p;unfold v;simp only [firstOps,after,act];repeat rw [set_ne _ _ (by omega)],
    rfl,rfl,rfl⟩,
    b.move (fun j p=>set_ne _ _ (by omega)),set_eq _ _ _⟩

#print axioms mux
#print axioms Cycle.toggle
#print axioms Cycle.move
#print axioms bareCut
#print axioms bareReadRun
end PortDoorExec
