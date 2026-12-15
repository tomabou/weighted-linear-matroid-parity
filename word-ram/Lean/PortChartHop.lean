import PortChartPositions

/-! Low scratch unary-multiply-add for index arithmetic after startup. In particular this does not overwrite index 98 or 99, which could now be a directory entry. -/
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

def many (d k : Nat) := block (List.replicate k (.inc d))

theorem manyRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d k : Nat) :
    Runs sc u (many d k) x (setI x d (x.index d+k)) k := by
  have eq (y : Ctrl F P) (n : Nat) :
      after sc y (List.replicate n (.inc d))=setI y d (y.index d+n) := by
    induction n generalizing y with
    | zero =>
      refine ctrlEq ?_ rfl rfl rfl rfl
      intro i; simp only [List.replicate_zero,after,Nat.add_zero,setI,put];split <;> grind
    | succ n ih =>
      rw [List.replicate_succ,after,act,ih,set_eq]
      refine ctrlEq ?_ rfl rfl rfl rfl
      intro i; simp only [setI,put];split <;> omega
  have q := straight sc u x (List.replicate k (.inc d))
  rw [List.length_replicate,eq] at q
  exact q

def hop (d s k : Nat) :=
  block [.lit 11 0] ;;ₚ loop (.le s 11) (many d k ;;ₚ block [.inc 11])

def jumped (x : Ctrl F P) (d k n : Nat) :=
  setI (setI x d (x.index d+n*k)) 11 n

theorem hopRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (d s k : Nat) (ds : d≠s) (a : d≠11) (b : s≠11) :
    Runs sc u (hop d s k) x (jumped x d k (x.index s)) (x.index s*(k+3)+2) := by
  have e : after sc x [.lit 11 0] = jumped x d k 0 := by
    refine ctrlEq ?_ rfl rfl rfl rfl
    intro i
    simp only [after,act,setI,jumped,put,Nat.zero_mul,Nat.add_zero]
    split <;> grind
  have p := straight sc u x [.lit 11 0]
  rw [e] at p
  let I (n : Nat) (y : Ctrl F P) := y=jumped x d k n
  have same (n : Nat) : (jumped x d k n).index s=x.index s := by
    rw [jumped,set_ne _ _ b,set_ne _ _ (Ne.symm ds)]
  have cur (n : Nat) : (jumped x d k n).index 11=n := set_eq _ _ _
  have step (n : Nat) (hn : n<x.index s) (y : Ctrl F P) (h : I n y) :
      ¬test y (.le s 11) ∧ ∃ z, Runs sc u (many d k ;;ₚ block [.inc 11]) y z (k+1) ∧ I (n+1) z := by
    change y=jumped x d k n at h
    subst y
    refine ⟨by rw [test,same,cur];omega,_,(manyRun sc u _ d k).seq (straight sc u _ [.inc 11]),?_⟩
    refine ctrlEq ?_ rfl rfl rfl rfl
    intro i
    simp only [after,act,setI,jumped,put,Nat.succ_mul,ite_eq_right a,ite_eq_right (Ne.symm a),ite_true]
    split <;> (first | omega | split <;> omega)
  have stop (y : Ctrl F P) (h : I (x.index s) y) : test y (.le s 11) := by
    change y=jumped x d k _ at h
    rw [h,test,same,cur];omega
  obtain ⟨z,q,f⟩ := iterate I (show I 0 (jumped x d k 0) from rfl) step stop
  change z = jumped x d k _ at f
  rw [f] at q
  exact (p.seq q).mono (by change 1+(x.index s*(k+3)+1)≤_;omega)

end Replay
end PortChart
