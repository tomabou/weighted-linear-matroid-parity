import WordGaugeColor
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

/-- Maximum straight-line cost; both branches deliberately overcounted. -/
def load : Expr→Nat
  | .zero | .reg _=>1
  | .test x y z | .load _ x y z=>load x+load y+load z+1
  | .add x y | .mul x y | .quot x y=>load x+load y+1
  | .fold .. => 0

def Reads (h : Mem b) (ρ : Env b) (e : Expr) (x : Int) :=
  ∃k,Eval h ρ e x k ∧ k≤load e

theorem Reads.reg (u : atReg ρ R x₁) : Reads h ρ (.reg R) x₁:=⟨_,var_read u,Nat.le_refl _⟩
theorem Reads.zero : Reads h ρ .zero 0:=⟨_,.zero,Nat.le_refl _⟩
theorem Reads.raw (u : Eval h ρ e x₁ k) (a : k≤load e) : Reads h ρ e x₁:=⟨_,u,a⟩

theorem read8 (c : Const ρ) (si : atReg ρ .inner i) (le : p≤33) :
    Reads h ρ (readAt p) (get h .gram 8 p i) := by
  refine .raw (.load (c.literal _ (by decide)) (c.literal _ (by omega)) (var_read si)) ?_
  revert p;decide

theorem Reads.times (u : Reads h ρ e₁ x₁) (v : Reads h ρ e₂ x₂) (sm : Fits b (x₁*x₂)) :
    Reads h ρ (.mul e₁ e₂) (x₁*x₂) := by
  obtain ⟨_,a,l⟩:=u
  obtain ⟨_,d,r⟩:=v
  exact ⟨_,.mul a d sm,by rw [load];omega⟩

theorem Reads.added (u : Reads h ρ e₁ x₁) (v : Reads h ρ e₂ x₂) (sm : Fits b (x₁+x₂)) :
    Reads h ρ (.add e₁ e₂) (x₁+x₂) := by
  obtain ⟨_,a,l⟩:=u
  obtain ⟨_,d,r⟩:=v
  exact ⟨_,.add a d sm,by rw [load];omega⟩

theorem Reads.yes (u : Reads h ρ e 0) (v : Reads h ρ e₁ x₁) :
    Reads h ρ (.test e e₁ e₂) x₁ := by
  obtain ⟨_,a,l⟩:=u
  obtain ⟨_,d,r⟩:=v
  exact ⟨_,.yes a d,by rw [load];omega⟩

theorem Reads.no (u : Reads h ρ e x₂) (ne : x₂≠0) (v : Reads h ρ e₂ x₁) :
    Reads h ρ (.test e e₁ e₂) x₁ := by
  obtain ⟨_,a,l⟩:=u
  obtain ⟨_,d,r⟩:=v
  exact ⟨_,.no a ne d,by rw [load];omega⟩

theorem Reads.diff (c : Const ρ) (u : Reads h ρ e₁ i) (v : Reads h ρ e₂ j)
    (si : Small b i) (sj : Small b j) :
    Reads h ρ (.add e₁ (.mul (.reg .scale) e₂)) ((i:Int)-j) := by
  rw [show (i:Int)-j=i+ -1*(j:Int) by omega]
  unfold Small at si sj
  exact u.added ((Reads.reg c.neg).times v (by unfold Fits;omega)) (by unfold Fits;omega)

def eq (a d : Expr) := Expr.test (.add a (.mul (.reg .scale) d)) (.reg .labels) .zero

theorem Reads.equal (c : Const ρ) (u : Reads h ρ e₁ i) (v : Reads h ρ e₂ j)
    (si : Small b i) (sj : Small b j) : Reads h ρ (eq e₁ e₂) (bit (decide (i=j))) := by
  have u₀:=Reads.diff c u v si sj
  by_cases x:i=j
  · rw [x,Int.sub_self] at u₀
    rw [x];simp only [bit,decide_true,ite_true];exact u₀.yes (.reg c.one)
  simp only [bit,decide_eq_true_eq,ite_eq_right x]
  exact u₀.no (by omega) .zero

def iteE (test a b : Expr) := Expr.test test b a
def andE (a b : Expr) := iteE a b .zero
def notE (a : Expr) := iteE a .zero (.reg .labels)

theorem Reads.ite (u : Reads h ρ e (bit B)) (v : B=true→Reads h ρ e₁ x₁)
    (w : B=false→Reads h ρ e₂ x₁) : Reads h ρ (iteE e e₁ e₂) x₁ := by
  cases B
  · exact u.yes (w rfl)
  exact u.no (by decide) (v rfl)

theorem Reads.neg (c : Const ρ) (u : Reads h ρ e (bit B)) :
    Reads h ρ (notE e) (bit (!B)) := by
  cases B
  · exact u.yes (.reg c.one)
  exact u.no (by decide) .zero

theorem Reads.conj (u : Reads h ρ e₁ (bit A)) (v : Reads h ρ e₂ (bit B)) :
    Reads h ρ (andE e₁ e₂) (bit (A && B)) := by
  cases A
  · exact u.yes .zero
  simpa only [Bool.true_and] using (show Reads h ρ (andE e₁ e₂) (bit B) from u.no (by decide) v)

#print axioms Reads.ite
end Tint
end WordRAM.Native.Low32.Chrono
