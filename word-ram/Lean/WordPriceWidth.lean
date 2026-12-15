import WordPriceReach
import WordRAM
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


variable {W b : Nat} {table : TensorBlocks.Table}
open WordRelative.Source

def bits (u : Input F P) (W : Nat) := (2*u.n+W+32).log2 + 1

def width (u : Input F P) (W : Nat) := 32 * bits u W

def Bound (b i d : Nat) := i < (2^b)^d

theorem Bound.raise (h : Bound b i n) (le : n≤t) : Bound b i t :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (Nat.two_pow_pos _) le)

theorem Bound.add (h : Bound b i n) (p : Bound b j t) (pos : 0 < b) :
    Bound b (i+j) (max n t + 1) := by
  have h₁ := h.raise (Nat.le_max_left n t)
  have h₂ := p.raise (Nat.le_max_right n t)
  unfold Bound at *
  have le : 2 ≤ 2^b := Nat.pow_le_pow_right (n:=2) (by decide) pos
  rw [Nat.pow_succ]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ le)
  omega

theorem Bound.mul (h : Bound b i n) (p : Bound b j t) : Bound b (i*j) (n+t) := by
  unfold Bound at *
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt h p

theorem room (u : Input F P) (W : Nat) (legal : u.Legal) :
    WordRAM.Small (width u W) (32*maxPrice u W) := by
  have p : 0<bits u W := Nat.succ_pos _
  have l : 2*u.n+W+32 < 2^bits u W := (Nat.log2_lt (by omega)).mp (by unfold bits;omega)
  have small (i : Nat) (le : i≤2*u.n+W+32) : Bound (bits u W) i 1 := by
    unfold Bound;rw [Nat.pow_one];omega
  have oo := small 1 (by omega)
  have tw := small 2 (by omega)
  have th := small 3 (by omega)
  have sx := small 6 (by omega)
  have hg := small 32 (by omega)
  have gm : u.m≤u.n := legal.2.1
  have gg := small u.g (by unfold Input.n;omega)
  have g := small (grand u) (by unfold grand count;unfold Input.n at gm ⊢;omega)
  have m := small u.m (by omega)
  have w := small W (by omega)
  have quote := (gg.mul w).add oo p
  have s : Bound (bits u W) (Axis.limit u.g W) 5 := (w.add quote p).add quote p
  have o : Bound (bits u W) (limit u (Axis.limit u.g W)) 7 := (g.mul s).add (th.mul s) p
  have da := o.add o p
  have c : Bound (bits u W) (steps u) 5 := (m.mul ((hg.mul g).add oo p)).add oo p
  have q := c.mul (tw.mul da)
  have z := (tw.mul g).mul q
  have a := ((da.add z p).add z p).add (tw.mul (g.mul s)) p
  have mass := (sx.mul s).add (c.mul a) p
  have total := hg.mul (((mass.add z p).add q p).add da p)
  unfold WordRAM.Small width
  rw [Nat.mul_comm 32 (bits u W),Nat.pow_mul]
  exact total.raise (by decide)

#print axioms room
end WordSize


