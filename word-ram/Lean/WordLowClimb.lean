import WordLowFlat
import WordTreeContact
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

open WordTree (Tree names leaves chain)
open Reopen Reopen.Gauge
variable {w : Books P} {t₀ : Tree} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

open WordOrbit.Raw (probe difference localDigit prior)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}

namespace Flat
variable {x : Sheet F P} {xs : List Nat} {T : TensorBlocks.Table}
open ParityShieldPort (depth)

variable {a : Expr} {c D : Nat}

def two : Expr := .add (.reg .labels) (.reg .labels)
def three : Expr := .add two (.reg .labels)
def four : Expr := .add two two
def base (i : Reg) : Expr := .add (.reg .outer) (.mul two (.reg i))
def baseNext (i : Reg) : Expr := .add (base i) (.reg .labels)
def fromLink (p : Expr) : Expr := .load .gram two (.reg .old) p
def fromLeaf : Expr := .load .gram three (.reg .old) .zero
def rootAt : Expr := .add (base .tj) (.reg .old)
def step (a : Expr) : Expr :=
  .test (.load .gram four (.reg .seen) a) (.reg .hit) (baseNext .seen)
def climb (a bound : Expr) := Expr.fold .seen .hit bound (step a)
def triple (dst left right sg : Expr) : Cmd :=
  .both (.store .gram (.reg .labels) dst .zero left)
    (.both (.store .gram (.reg .labels) dst (.reg .labels) right)
      (.store .gram (.reg .labels) dst two sg))
def writeCut : Cmd :=
  .both (triple (base .old) (fromLink .zero) (fromLink (.reg .labels)) (.reg .labels))
    (triple (baseNext .old) (climb (fromLink two) (.reg .old)) (base .old) (.reg .labels))
def writeAxis : Cmd :=
  triple rootAt fromLeaf (climb fromLeaf (.reg .tj)) (.reg .scale)
def schedule : Cmd := .both (.loop .old (.reg .tj) writeCut) (.loop .old (.reg .terms) writeAxis)

structure At (ρ : Env b) (r c t : Nat) : Prop extends Const ρ where
  start : atReg ρ .outer r
  cuts : atReg ρ .tj c
  idx : atReg ρ .old t

theorem At.pass (p : At ρ r c t) (i : Nat) (z : Int) : At (bind2 ρ .seen .hit i z) r c t :=
  ⟨⟨saved p.one (by decide) (by decide),saved p.neg (by decide) (by decide),p.space⟩,
    saved p.start (by decide) (by decide),saved p.cuts (by decide) (by decide),
    saved p.idx (by decide) (by decide)⟩

theorem At.two (p : At ρ r c t) : Eval h ρ Flat.two 2 3 :=
  .add (var_read p.one) (var_read p.one) (p.fits (by decide))
theorem At.three (p : At ρ r c t) : Eval h ρ Flat.three 3 5 :=
  .add p.two (var_read p.one) (p.fits (by decide))
theorem At.four (p : At ρ r c t) : Eval h ρ Flat.four 4 7 :=
  .add p.two p.two (p.fits (by decide))
theorem At.base (p : At ρ r c t) {ix : Reg} (e : atReg ρ ix i)
    (space : Small b (r+2*i)) : Eval h ρ (Flat.base ix) (r+2*i : Nat) 7 := by
  have sm : Small b (2*i) := space.down (by omega)
  have v := Eval.mul (h:=h) p.two (var_read e) (by simpa using nat_fits sm)
  simpa [Flat.rootAt,baseNext,Flat.base] using Eval.add (var_read p.start) v (by simpa using nat_fits space)

theorem At.next (p : At ρ r c t) {ix : Reg} (e : atReg ρ ix i)
    (space : Small b (r+2*i+1)) : Eval h ρ (baseNext ix) (r+2*i+1 : Nat) 9 := by
  have q := p.base (h:=h) e (space.down (by omega))
  simpa [Flat.rootAt,baseNext,Flat.base] using Eval.add q (var_read p.one) (by simpa using nat_fits space)

theorem At.rootAt (p : At ρ r c t)
    (space : Small b (r+2*c+t)) : Eval h ρ Flat.rootAt (r+2*c+t : Nat) 9 := by
  have q := p.base (h:=h) p.cuts (space.down (by omega))
  simpa [Flat.rootAt,baseNext,Flat.base] using Eval.add q (var_read p.idx) (by simpa using nat_fits space)

theorem bounded (pos : 0<r) (i t : Nat) : top r w i t < r+2*t := by
  induction t with
  | zero => exact pos
  | succ t ih => rw [top];split <;>omega

def Source (ρ : Env b) (h : Mem b) (a : Expr) (k D : Nat) :=
  ∀j z, Eval h (bind2 ρ .seen .hit j z) a k D

theorem walk (p : At ρ r w.cs.length t) (data : Index h w xs dir r)
    (pos : 0<r) (space : Small b (r+2*w.cs.length)) (mi : i∈xs)
    (src : Source ρ h a (dir i) D) (k : Nat) (le : k≤w.cs.length) :
    ∃ q, Iter h ρ .seen .hit (step a) k (top r w i k) q ∧ q≤1+(D+22)*k := by
  induction k with
  | zero => exact ⟨_,.start,by omega⟩
  | succ k ih =>
    obtain ⟨_,prev,cost⟩ := ih (by omega)
    have sk : Small b k := p.cuts.small.down (by omega)
    have unit := p.pass k (top r w i k)
    have idx : atReg (bind2 ρ .seen .hit k (top r w i k)) .seen k := counter sk (by decide)
    have fit : Fits b (top r w i k) := nat_fits (space.down (by have := bounded (w:=w) pos i k;omega))
    have yes := unit.next (h:=h) idx (space.down (by omega))
    have bit := Eval.load (a:=.gram) unit.four (var_read idx) (src k (top r w i k))
    rw [data.mask k le i mi] at bit
    rw [top,Nat.mul_succ]
    split
    next y =>
      rw [ite_eq_left y] at bit
      exact ⟨_,.step prev sk fit (.no bit (by decide) yes),by omega⟩
    next no =>
      rw [ite_eq_right no] at bit
      exact ⟨_,.step prev sk fit (.yes bit (var_read (accumulator fit))),by omega⟩

theorem climb_ok {bound : Expr} (p : At ρ r w.cs.length t) (data : Index h w xs dir r)
    (pos : 0<r) (space : Small b (r+2*w.cs.length)) (mi : i∈xs)
    (src : Source ρ h a (dir i) D) (read : Eval h ρ bound k 1) (le : k≤w.cs.length) :
    ∃ q, Eval h ρ (climb a bound) (top r w i k) q ∧ q≤4+(D+22)*k := by
  obtain ⟨_,loop,le⟩ := walk p data pos space mi src k le
  exact ⟨_,.fold read loop,by omega⟩

#print axioms walk
end Flat
end WordRAM.Native.Low32
