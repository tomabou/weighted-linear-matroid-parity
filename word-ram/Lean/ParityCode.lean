import ParityEnumerate

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ParityMachine
inductive Op (σ F O : Type) where
  | finish (o : O)
  | abort
  | step (next : σ)

def put {K X : Type} [DecidableEq K] (m : K → X) (k : K) (x : X) (j : K) :=
  if j = k then x else m j
end ParityMachine

/-!
Finite, input-independent instruction set. The controller has no primitive
for an arbitrary Lean function or answers, no matrix multiplication primitive,
no access to an unbounded advice tape, no free determinant or validation.
All program addresses except indirect data accesses are literal constants.
-/
namespace ParityCode
open Lean.Grind ParityLayout ParityBud ParityMachine
abbrev Answer := Option (Pairs Nat)

structure Input (F P : Type) where
  m : Nat
  g : Nat
  a : Nat → Nat → F
  weight : Nat → P

def pair (i : Nat) := (2*i,2*i+1)
variable {P F : Type}
def Input.n (u : Input F P) := 2*u.g
def Input.rows (u : Input F P) := List.range u.m
def Input.G (u : Input F P) := (List.range u.g).map pair
def Input.w (u : Input F P) (e : Nat × Nat) := u.weight (e.1/2)

inductive Adr where
  | reg (i : Nat)
  | ptr (i : Nat)
  deriving DecidableEq

inductive Inst where
  | lit (dst : Adr) (value : Nat)
  | mov (dst a : Adr)
  | inc (dst a : Adr)
  | dec (dst a : Adr)
  | le (a b : Adr) (target : Nat)
  | jump (target : Nat)
  | entry (dst i j : Adr)
  | one (dst : Adr)
  | plus (dst a b : Adr)
  | minus (dst a b : Adr)
  | prod (dst a b : Adr)
  | inv (dst a : Adr)
  | iszero (a : Adr) (target : Nat)
  | weight (dst i : Adr)
  | unitW (dst : Adr)
  | addW (dst a b : Adr)
  | subW (dst a b : Adr)
  | half (dst a : Adr)
  | leW (a b : Adr) (target : Nat)
  | emit (i : Adr)
  | yes | no | abort
  deriving DecidableEq

abbrev Program := List Inst
structure Ctrl (F P : Type) where
  pc : Nat
  index : Nat → Nat
  field : Nat → F
  value : Nat → P
  result : Pairs Nat

def Adr.atReg (ix : Nat → Nat) : Adr → Nat
  | .reg i => i
  | .ptr i => ix i

variable [Field F] [IntModule P] [LE P]
def Input.start (u : Input F P) : Ctrl F P :=
  ⟨0, fun i => if i=0 then u.m else if i=1 then u.g else 0, fun _ => 0, fun _ => 0, []⟩
def Input.Legal (u : Input F P) :=
  0 < u.m ∧ u.m ≤ u.n ∧
    ∃ B : List Nat, B ⊆ ends u.G ∧ ParityBridge.Basis u.a u.rows B

def Input.right (u : Input F P) := ParityEnumerate.Correct u.a u.rows u.G u.w

structure Scalars (P : Type) [IntModule P] [LE P] where
  unitW : P
  half : P → P
  positive : ¬unitW ≤ 0
  halves : ∀ v, half v + half v = v

variable [DecidableEq F] [DecidableLE P]

def decode (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (op : Inst) :
    Op (Ctrl F P) F Answer :=
  let atD := Adr.atReg x.index
  let i := fun a => x.index (atD a)
  let f := fun a => x.field (atD a)
  let v := fun a => x.value (atD a)
  let go := fun pc => { x with pc := pc }
  let y := go (x.pc+1)
  let si := fun d z => Op.step { y with index := ParityMachine.put x.index (atD d) z }
  let sf := fun d z => Op.step { y with field := ParityMachine.put x.field (atD d) z }
  let sv := fun d z => Op.step { y with value := ParityMachine.put x.value (atD d) z }
  match op with
  | .lit d z => si d z
  | .mov d a => si d (i a)
  | .inc d a => si d (i a+1)
  | .dec d a => si d (i a-1)
  | .le a b t => .step (if i a ≤ i b then go t else y)
  | .jump t => .step (go t)
  | .entry d a b => if i a < u.m ∧ i b < u.n then sf d (u.a (i a) (i b)) else .abort
  | .one d => sf d 1
  | .plus d a b => sf d (f a + f b)
  | .minus d a b => sf d (f a - f b)
  | .prod d a b => sf d (f a * f b)
  | .inv d a => if f a = 0 then .abort else sf d (f a)⁻¹
  | .iszero a t => .step (if f a = 0 then go t else y)
  | .weight d a => if i a < u.g then sv d (u.weight (i a)) else .abort
  | .unitW d => sv d sc.unitW
  | .addW d a b => sv d (v a + v b)
  | .subW d a b => sv d (v a - v b)
  | .half d a => sv d (sc.half (v a))
  | .leW a b t => .step (if v a ≤ v b then go t else y)
  | .emit a => if i a < u.g then .step { y with result := pair (i a) :: y.result } else .abort
  | .yes => .finish (some x.result)
  | .no => .finish none
  | .abort => .abort

def code (p : Program) (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :=
  decode sc u x (p.getD x.pc .abort)
end ParityCode
