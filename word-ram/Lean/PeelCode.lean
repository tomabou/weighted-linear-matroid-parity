import StencilPivotWindow
import StencilShearScalar
import PortForcedMatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A tiny two-bank peeling program. Its fixed 27 scratch names stand for
physical indices 22..48, and every access to the second bank must lie
inside the declared payload. A tested support bit is *not* an oracle:
PeelMachine compiles it to an actual raw cell read and a zero test.
No machine operations on lists occur in the instruction language.
-/
namespace PeelCode
open Lean.Grind ParityMachine

structure Scope where
  N : Nat
  lo : Nat
  hi : Nat
  lit : Nat → Nat → Bool

def Scope.valid (e : Scope) (p : Nat) := e.lo≤p ∧ p<e.hi
structure State where
  r : Nat → Nat
  a : Nat → Nat
def State.set (x : State) (i n : Nat) : State := {x with r := put x.r i n}
def State.store (x : State) (i n : Nat) : State := {x with a := put x.a i n}
@[simp] theorem set_r (x : State) (i n k : Nat) :
    (x.set i n).r k = if k=i then n else x.r k := rfl
@[simp] theorem set_a (x : State) (i n : Nat) : (x.set i n).a = x.a := rfl
@[simp] theorem store_r (x : State) (i n : Nat) : (x.store i n).r = x.r := rfl
@[simp] theorem store_a (x : State) (i n k : Nat) :
    (x.store i n).a k = if k=i then n else x.a k := rfl

inductive Op where
  | set (d v : Nat)
  | mov (d a : Nat)
  | inc (d : Nat)
  | dec (d : Nat)
  | get (d a : Nat)
  | save (d a : Nat)

def Op.ok : Op → Bool
  | .set d _ | .inc d | .dec d => d<27
  | .mov d a | .get d a | .save d a => d<27 && a<27
def Op.safe (e : Scope) (x : State) : Op → Prop
  | .get _ a => e.valid (x.r a)
  | .save d _ => e.valid (x.r d)
  | _ => True

def exec (x : State) : Op → State
  | .set d v => x.set d v
  | .mov d a => x.set d (x.r a)
  | .inc d => x.set d (x.r d+1)
  | .dec d => x.set d (x.r d-1)
  | .get d a => x.set d (x.a (x.r a))
  | .save d a => x.store (x.r d) (x.r a)

inductive Cmd where
  | atom (a : Op)
  | probe (up : Bool) (d : Nat)
  | seq (l r : Cmd)
  | loop (i j : Nat) (c : Cmd)

infixr:62 " ;;ₘ " => Cmd.seq

def ok : Cmd → Bool
  | .atom a => a.ok
  | .probe _ d => d<27
  | .seq l r => ok l && ok r
  | .loop i j c => i<27 && j<27 && ok c

def adjust (up : Bool) (d : Nat) : Op := if up then .inc d else .dec d
def tested (e : Scope) (x : State) (up : Bool) (d : Nat) :=
  if e.lit (x.r 0) (x.r 1) then exec x (adjust up d) else x

inductive Run (e : Scope) : Cmd → State → State → Nat → Prop where
  | atom (x : State) (a : Op) (h : a.safe e x) : Run e (.atom a) x (exec x a) 1
  | probe (x : State) (up : Bool) (d : Nat) (l : x.r 0<e.N) (r : x.r 1<e.N) :
    Run e (.probe up d) x (tested e x up d) 1
  | seq {x y z : State} {l r : Cmd} {m n : Nat} :
    Run e l x y m → Run e r y z n → Run e (l ;;ₘ r) x z (m+n)
  | stop {x : State} {i j : Nat} {c : Cmd} (h : x.r j≤x.r i) :
    Run e (.loop i j c) x x 1
  | again {x y z : State} {i j m n : Nat} {c : Cmd}
      (h : x.r i<x.r j) (body : Run e c x y m) (tail : Run e (.loop i j c) y z n) :
    Run e (.loop i j c) x z (m+2+n)
  | mono {x y : State} {c : Cmd} {m n : Nat} (run : Run e c x y m) (le : m≤n) :
    Run e c x y n

variable {e : Scope} {x y : State} {d i j : Nat}
theorem Run.set (e : Scope) (x : State) (d v : Nat) :
    Run e (.atom (.set d v)) x (x.set d v) 1 := .atom _ _ trivial
theorem Run.mov (e : Scope) (x : State) (d a : Nat) :
    Run e (.atom (.mov d a)) x (x.set d (x.r a)) 1 := .atom _ _ trivial
theorem Run.inc (e : Scope) (x : State) (d : Nat) :
    Run e (.atom (.inc d)) x (x.set d (x.r d+1)) 1 := .atom _ _ trivial
theorem Run.dec (e : Scope) (x : State) (d : Nat) :
    Run e (.atom (.dec d)) x (x.set d (x.r d-1)) 1 := .atom _ _ trivial
theorem Run.get (x : State) (d a : Nat) (h : e.valid (x.r a)) :
    Run e (.atom (.get d a)) x (x.set d (x.a (x.r a))) 1 := .atom _ _ h
theorem Run.save (x : State) (d a : Nat) (h : e.valid (x.r d)) :
    Run e (.atom (.save d a)) x (x.store (x.r d) (x.r a)) 1 := .atom _ _ h

theorem changed (e : Scope) (x : State) (up : Bool) (d k : Nat) :
    (tested e x up d).r k = if k=d then
        (if up then x.r d + (e.lit (x.r 0) (x.r 1)).toNat else
          x.r d - (e.lit (x.r 0) (x.r 1)).toNat) else x.r k := by
  cases h : e.lit (x.r 0) (x.r 1) <;> cases up <;>
    simp [tested,h,adjust,exec] <;> intro hk <;> rw [hk]

@[simp] theorem tested_a (e : Scope) (x : State) (up : Bool) (d : Nat) :
    (tested e x up d).a=x.a := by
  cases h : e.lit (x.r 0) (x.r 1) <;> cases up <;> simp [tested,h,adjust,exec]

#print axioms changed
#print axioms tested_a
end PeelCode
