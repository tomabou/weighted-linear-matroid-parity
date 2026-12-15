import Std

/-!
A finite structured word-RAM. Its straight-line instructions, register names,
array-bank names and loop bodies are syntax, *not* arbitrary Lean functions.
All word operations below are partial (including division); a certified run
rules out overflow, division by zero and division with remainder. Loop indices
live in the same word size. Proof indices and step counts need not fit in a
word. Registers saved under a loop binding require two words per *static*
nesting level. An address comprises a fixed bank tag and three unsigned
b-bit fields. Tuples can be packed by concatenating those fields.
-/
namespace WordRAM

def Fits (b : Nat) (x : Int) := x.natAbs < 2^b
def Small (b i : Nat) := i < 2^b

abbrev Word (b : Nat) := {x : Int // Fits b x}
abbrev Ix (b : Nat) := Fin (2^b)

variable {b : Nat}

theorem fits_zero : Fits b 0 := Nat.two_pow_pos _
theorem small_zero : Small b 0 := Nat.two_pow_pos _
theorem nat_fits {x : Nat} (h : Small b x) : Fits b (x : Int) := h

def Word.bits (x : Word b) : Bool × Ix b := (decide (x.val < 0), ⟨_,x.property⟩)

theorem Word.bits_inj (x y : Word b) (e : bits x = bits y) : x = y := by
  simp only [bits, Prod.mk.injEq, decide_eq_decide] at e
  have ha : x.val.natAbs = y.val.natAbs := congrArg Fin.val e.2
  apply Subtype.ext
  omega

def word (b : Nat) (z : Int) : Word b :=
  if h : z.natAbs < 2^b then ⟨z, h⟩ else ⟨0, fits_zero⟩

theorem decode {x : Int} (h : Fits b x) : (word b x).val = x := by
  simp only [word, dite_eq_left (show x.natAbs < 2^b from h)]

def idx (b i : Nat) : Ix b := ⟨i % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem idx_eq {i : Nat} (h : Small b i) : (idx b i).val = i :=
  Nat.mod_eq_of_lt h

inductive Bank where
  | label | coeff | digit | gram
  deriving DecidableEq

inductive Reg where
  | terms | blocks | width | labels | scale
  | blk | seen | dig | hit | tj | outer | ti | inner | old
  deriving DecidableEq

abbrev Mem (b : Nat) := Bank → Ix b → Ix b → Ix b → Word b
abbrev Env (b : Nat) := Reg → Word b

def get (h : Mem b) (bank : Bank) (i j k : Nat) :=
  (h bank (idx b i) (idx b j) (idx b k)).val

def put (h : Mem b) (bank : Bank) (i j k : Nat) (z : Int) : Mem b :=
  fun a x y t => if a = bank ∧ x.val = i ∧ y.val = j ∧ t.val = k
    then word b z else h a x y t

theorem read_put (h : Mem b) (a bank : Bank) {x y t : Nat}
    (hx : Small b x) (hy : Small b y) (ht : Small b t)
    (i j k : Nat) {z : Int} (hz : Fits b z) :
    get (put h bank i j k z) a x y t =
      if a = bank ∧ x = i ∧ y = j ∧ t = k then z else get h a x y t := by
  simp only [get, put, idx_eq hx, idx_eq hy, idx_eq ht]
  split <;> simp only [decode hz]

def bind (ρ : Env b) (x : Reg) (z : Int) : Env b :=
  fun y => if y = x then word b z else ρ y

def bind2 (ρ : Env b) (x a : Reg) (i : Nat) (z : Int) :=
  bind (bind ρ x i) a z

inductive Expr where
  | zero
  | reg (r : Reg)
  | load (a : Bank) (x y t : Expr)
  | add (x y : Expr)
  | mul (x y : Expr)
  | quot (x y : Expr)
  | test (x z nz : Expr)
  | fold (i a : Reg) (count body : Expr)


/- Exact instruction charges including three-field indirect accesses, branch
tests, loop initialization, increment and loopback. Costs are measured in
fixed-size instructions, not solely in accesses to table entries. -/
mutual
inductive Eval : Mem b → Env b → Expr → Int → Nat → Prop where
  | zero {h : Mem b} {ρ : Env b} : Eval h ρ .zero 0 1
  | reg {h : Mem b} {ρ : Env b} (r : Reg) : Eval h ρ (.reg r) (ρ r).val 1
  | load {h : Mem b} {ρ : Env b} {a : Bank} {x y t : Expr} {i j k p q r : Nat}
      (ex : Eval h ρ x i p) (ey : Eval h ρ y j q) (et : Eval h ρ t k r) :
      Eval h ρ (.load a x y t) (get h a i j k) (p+q+r+1)
  | add {h : Mem b} {ρ : Env b} {x y : Expr} {i j : Int} {p q : Nat}
      (ex : Eval h ρ x i p) (ey : Eval h ρ y j q) (ok : Fits b (i+j)) :
      Eval h ρ (.add x y) (i+j) (p+q+1)
  | mul {h : Mem b} {ρ : Env b} {x y : Expr} {i j : Int} {p q : Nat}
      (ex : Eval h ρ x i p) (ey : Eval h ρ y j q) (ok : Fits b (i*j)) :
      Eval h ρ (.mul x y) (i*j) (p+q+1)
  | quot {h : Mem b} {ρ : Env b} {x y : Expr} {i j z : Int} {p q : Nat}
      (ex : Eval h ρ x i p) (ey : Eval h ρ y j q) (nz : j ≠ 0)
      (eq : i = j*z) (ok : Fits b z) :
      Eval h ρ (.quot x y) z (p+q+1)
  | yes {h : Mem b} {ρ : Env b} {x y z : Expr} {v : Int} {p q : Nat}
      (ex : Eval h ρ x 0 p) (ey : Eval h ρ y v q) :
      Eval h ρ (.test x y z) v (p+q+1)
  | no {h : Mem b} {ρ : Env b} {x y z : Expr} {i v : Int} {p q : Nat}
      (ex : Eval h ρ x i p) (nz : i ≠ 0) (ez : Eval h ρ z v q) :
      Eval h ρ (.test x y z) v (p+q+1)
  | fold {h : Mem b} {ρ : Env b} {n body : Expr} {i a : Reg} {k p q : Nat} {v : Int}
      (en : Eval h ρ n k p) (run : Iter h ρ i a body k v q) :
      Eval h ρ (.fold i a n body) v (p+q+2)

inductive Iter : Mem b → Env b → Reg → Reg → Expr → Nat → Int → Nat → Prop where
  | start {h : Mem b} {ρ : Env b} {i a : Reg} {body : Expr} : Iter h ρ i a body 0 0 1
  | step {h : Mem b} {ρ : Env b} {i a : Reg} {body : Expr} {k p q : Nat} {z v : Int}
      (prev : Iter h ρ i a body k z p) (hk : Small b k) (hz : Fits b z)
      (run : Eval h (bind2 ρ i a k z) body v q) :
      Iter h ρ i a body (k+1) v (p+q+3)
end

inductive Cmd where
  | store (a : Bank) (x y t z : Expr)
  | both (c d : Cmd)
  | loop (i : Reg) (count : Expr) (body : Cmd)

mutual
inductive Exec : Mem b → Env b → Cmd → Mem b → Nat → Prop where
  | store {h : Mem b} {ρ : Env b} {a : Bank} {x y t z : Expr} {i j k p q r s : Nat} {v : Int}
      (ex : Eval h ρ x i p) (ey : Eval h ρ y j q)
      (et : Eval h ρ t k r) (ez : Eval h ρ z v s) :
      Exec h ρ (.store a x y t z) (put h a i j k v) (p+q+r+s+1)
  | both {h : Mem b} {ρ : Env b} {c d : Cmd} {h' h'' : Mem b} {p q : Nat}
      (ec : Exec h ρ c h' p) (ed : Exec h' ρ d h'' q) :
      Exec h ρ (.both c d) h'' (p+q)
  | loop {h : Mem b} {ρ : Env b} {n : Expr} {body : Cmd} {i : Reg} {k p q : Nat} {h' : Mem b}
      (en : Eval h ρ n k p) (run : Steps h ρ i body k h' q) :
      Exec h ρ (.loop i n body) h' (p+q+2)

inductive Steps : Mem b → Env b → Reg → Cmd → Nat → Mem b → Nat → Prop where
  | start {h : Mem b} {ρ : Env b} {i : Reg} {body : Cmd} : Steps h ρ i body 0 h 1
  | step {h : Mem b} {ρ : Env b} {i : Reg} {body : Cmd} {k p q : Nat} {u v : Mem b}
      (prev : Steps h ρ i body k u p) (hk : Small b k)
      (run : Exec u (bind ρ i k) body v q) :
      Steps h ρ i body (k+1) v (p+q+3)
end

end WordRAM

