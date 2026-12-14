import PortChartRelabel

/-! Reconstruct both array bases, pair count and consumed-stream boundaries using executable unary address arithmetic. Only registers 10 through 15 are written. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotQueue (Pairs words)
variable {t : Table} {d : Bid} {L : Labels} {xs : Pairs}

namespace Replay

def endAddr (t : Table) (n : Nat) := StencilPivotCursor.key (directory t n) (64*n)+1

def bases (t : Table) :=
  block [.lit 10 (header t+16),.lit 12 (header t+16)] ;;ₚ
  hop 10 (header t) 12 ;;ₚ hop 12 (header t) 14

theorem basesRun (sc : Scalars P) (t : Table) (u : Input F P) (dim : x.index (header t)=64*u.n) :
    ∃ y, Runs sc u (bases t) x y (32*(64*u.n)+6) ∧ Untouched x y 10 15 ∧
      y.index 10=flags t u.n ∧ y.index 12=flags t u.n+2*(64*u.n) := by
  let w := after sc x [.lit 10 (header t+16),.lit 12 (header t+16)]
  have m := StencilPivotWindow.ceiling t
  have b : w.index (header t)=64*u.n := by
    simp only [w,after,act,key,ite_eq_right (show header t≠10 by omega),ite_eq_right (show header t≠12 by omega),dim]
  have p := hopRun sc u w 10 (header t) 12 (by omega) (by decide) (by omega)
  rw [b] at p
  let z := jumped w 10 12 (64*u.n)
  have c : z.index (header t)=64*u.n := by
    rw [show z=jumped w 10 12 (64*u.n) from rfl,jumped,set_ne _ _ (by omega),set_ne _ _ (by omega),b]
  have q := hopRun sc u z 12 (header t) 14 (by omega) (by decide) (by omega)
  rw [c] at q
  refine ⟨_,((straight sc u x [.lit 10 (header t+16),.lit 12 (header t+16)]).seq (p.seq q)).mono ?_,
    ⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · change 2+(64*u.n*15+2+(64*u.n*17+2))≤_;omega
  · intro i hi
    simp only [z,w,jumped,after,act,key,ite_eq_right (show i≠10 by omega),ite_eq_right (show i≠11 by omega),
      ite_eq_right (show i≠12 by omega)]
  · change header t+16+64*u.n*12=flags t u.n
    unfold flags archive;omega
  · change header t+16+64*u.n*14=flags t u.n+2*(64*u.n)
    unfold flags archive;omega


def retreat (d k : Nat) := block (List.replicate k (.dec d))

theorem retreatRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d k : Nat) :
    Runs sc u (retreat d k) x (setI x d (x.index d-k)) k := by
  have eq (y : Ctrl F P) (n : Nat) :
      after sc y (List.replicate n (.dec d))=setI y d (y.index d-n) := by
    induction n generalizing y with
    | zero =>
      refine ctrlEq ?_ rfl rfl rfl rfl
      intro i; simp only [List.replicate_zero,after,Nat.sub_zero,setI,put];split <;> grind
    | succ n ih =>
      rw [List.replicate_succ,after,act,ih,set_eq]
      refine ctrlEq ?_ rfl rfl rfl rfl
      intro i; simp only [setI,put];split <;> omega
  have q := straight sc u x (List.replicate k (.dec d))
  rw [List.length_replicate,eq] at q
  exact q

def loads :=
  block [.mov 13 10,.mov 15 10] ;;ₚ retreat 13 5 ;;ₚ retreat 15 7 ;;ₚ
    block [.get 13 13,.get 15 15,.get 14 15]

theorem reads (sc : Scalars P) (h : x.index 10=flags t u.n) (m : x.index (archive t u.n+1)=count u)
    (e : x.index (endAddr t u.n)=b) (s : x.index b=a) (lo : 49<b) :
    ∃ y, Runs sc u loads x y 17 ∧ Untouched x y 13 15 ∧ y.index 13=count u ∧ y.index 14=a ∧ y.index 15=b := by
  have high := StencilPivotWindow.ceiling t
  have first : x.index 10-5=archive t u.n+1 := by
    rw [h];unfold flags;omega
  have last : x.index 10-7=endAddr t u.n := by
    rw [h];unfold flags endAddr StencilPivotCursor.key
    rw [archiveDir];omega
  have lo1 : 49<archive t u.n+1 := by unfold archive;omega
  have lo2 : 49<endAddr t u.n := by unfold endAddr StencilPivotCursor.key directory;omega
  let v := after sc x [.mov 13 10,.mov 15 10]
  let w := setI (setI v 13 (x.index 10-5)) 15 (x.index 10-7)
  have keep (i : Nat) (hi : i<13 ∨ 15<i) : w.index i=x.index i := by
    simp only [w,v,after,act,key,ite_eq_right (show i≠13 by omega),ite_eq_right (show i≠15 by omega)]
  have get13 : w.index (w.index 13)=count u := by
    change w.index (x.index 10-5)=_
    rw [first,keep _ (by omega),m]
  have get15 : w.index (w.index 15)=b := by
    change w.index (x.index 10-7)=_
    rw [last,keep _ (by omega),e]
  have d15 : w.index 15≠13 := by
    change x.index 10-7≠13
    rw [last];omega
  let z := after sc w [.get 13 13,.get 15 15,.get 14 15]
  have stop : (setI w 13 (w.index (w.index 13))).index (w.index 15)=b := by
    rw [set_ne _ _ d15,get15]
  have g : Runs sc u loads x z 17 :=
    (straight sc u x [.mov 13 10,.mov 15 10]).seq ((retreatRun sc u v 13 5).seq
      ((retreatRun sc u (setI v 13 (x.index 10-5)) 15 7).seq (straight sc u w [.get 13 13,.get 15 15,.get 14 15])))
  refine ⟨z,g,⟨?_,rfl,rfl,rfl⟩,get13,?_,stop⟩
  · intro i hi
    simp only [z,after,act,key,ite_eq_right (show i≠13 by omega),ite_eq_right (show i≠14 by omega),
      ite_eq_right (show i≠15 by omega),keep _ hi]
  · change (setI (setI w 13 (w.index (w.index 13))) 15
      ((setI w 13 (w.index (w.index 13))).index (w.index 15))).index
      ((setI w 13 (w.index (w.index 13))).index (w.index 15))=a
    rw [stop,set_ne _ _ (by omega),set_ne _ _ (by omega),keep _ (by omega),s]

end Replay
end PortChart
