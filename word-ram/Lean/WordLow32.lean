import WordGaugeProbe
import WordGaugeSupply
import WordWideTable
import WordCPUOrigin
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

structure Const (ρ : Env b) : Prop where
  one : atReg ρ .labels 1
  neg : atReg ρ .scale (-1)
  space : Small b 66

theorem Const.fits {z : Int} (a : Const ρ) (bound : -66≤z ∧ z≤66) :
    Fits b z := a.space.down (by omega)

theorem Const.mult {i : Reg} (a : Const ρ) (k : Nat) (lim : k≤33)
    (unit : atReg ρ i v) (sign : v=1 ∨ v= -1) :
    Eval h ρ (multiple i k) (k*v) (1+2*k) := by
  induction k with
  | zero => simp [multiple];exact .zero
  | succ k ih =>
    rw [multiple,show 1+2*(k+1)=1+2*k+1+1 by omega,
        show ((k+1:Nat):Int)*v=k*v+v by simp [Int.add_mul]]
    exact .add (ih (by omega)) (var_read unit) (a.fits (by rcases sign with rfl|rfl <;> simp <;> omega))

theorem Const.literal (a : Const ρ) (z : Int) (lim : -33≤z ∧ z≤33) :
    Eval h ρ (lit z) z (1+2*z.natAbs) := by
  unfold lit
  split
  · have g := a.mult (h:=h) z.natAbs (by omega) a.neg (.inr rfl)
    rw [show (z.natAbs:Int)*(-1)=z by omega] at g
    exact g
  have g := a.mult (h:=h) z.natAbs (by omega) a.one (.inl rfl)
  rw [show (z.natAbs:Int)*1=z by omega] at g
  exact g

theorem Const.lookup {x : Expr} (s : Const ρ) (e : Eval h ρ x v t)
    (f : Int→Int) (size : ∀ z,-16≤f z ∧ f z≤16) (a : Int)
    (room : -33≤a ∧ a≤v ∧ v≤33 ∧ v<a+n) :
    ∃ q, Eval h ρ (table f x a n) (f v) q ∧ q≤n*(t+69)+33 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [table,Nat.succ_mul]
    have l := s.literal (h:=h) (-a) (by omega)
    have d := Eval.add e l (s.fits (by omega))
    by_cases eq : v=a
    · subst a
      rw [show v+ -v=0 by omega] at d
      have val := s.literal (h:=h) (f v) (by have := size v;omega)
      exact ⟨_,.yes d val,by have := size v;omega⟩
    obtain ⟨_,r,le⟩ := ih (a+1) (by omega)
    exact ⟨_,.no d (by omega) r,by omega⟩

def out (z : Int) := if -33≤z ∧ z≤33 then (z+16)/32 else 0

def carry (γ : Nat→Int) : Nat→Int
  | 0 => 0
  | k+1 => out (γ k+carry γ k)
def raw (γ : Nat→Int) (k : Nat) := γ k+carry γ k
def canonical (γ : Nat→Int) (k : Nat) := balanced (raw γ k)
def combine (α β : Nat→Int) (s : Int) (k : Nat) := α k+s*β k
def price (X Y : Lex P) (s : Int) := if s=1 then X+Y else X-Y

theorem limited (γ : Nat→Int) (k : Nat) :
    -1≤carry γ k ∧ carry γ k≤1 := by
  cases k with
  | zero => simp [carry]
  | succ k => rw [carry,out];split <;>omega

theorem small (a : Within (n+1) α 16) (c : Within (n+1) β 16)
    (sign : s=1 ∨ s= -1) (lt : k<n+1) :
    -33 ≤ raw (combine α β s) k ∧ raw (combine α β s) k ≤ 33 := by
  have := a k lt;have := c k lt
  have l := limited (combine α β s) k
  unfold raw combine at *
  rcases sign with rfl|rfl <;> omega

theorem size (γ : Nat→Int) (n : Nat) : Within (n+1) (canonical γ) 16 := by
  intro k _
  unfold canonical balanced
  omega

theorem normalize (left : Shadow sc n X α) (right : Shadow sc n Y β)
    (a : Within (n+1) α 16) (c : Within (n+1) β 16) (sign : s=1 ∨ s= -1) :
    Shadow sc n (price X Y s) (canonical (combine α β s)) := by
  have sum : Shadow sc n (price X Y s) (combine α β s) := by
    rcases sign with rfl|rfl
    · rw [show combine α β 1=(fun k=>α k+β k) by funext;unfold combine;omega]
      exact left.add right
    rw [show combine α β (-1)=(fun k=>α k-β k) by funext;unfold combine;omega]
    exact left.minus right
  obtain ⟨z,enc,t,t₀,rec₁⟩ := sum
  let g := combine α β s
  refine ⟨z,enc,fun k => t k+carry g k,by simp [carry,t₀],?_⟩
  intro k lt
  have q := small a c sign (show k<n+1 by omega)
  change t k+carry g k=balanced (raw g k)+32*(t (k+1)+carry g (k+1))
  rw [carry,show out (g k+carry g k)=(raw g k+16)/32 from ite_eq_left q]
  have h : t k=g k+32*t (k+1) := rec₁ k lt
  unfold balanced raw;omega

/-- The first index of the primary gram bank partitions low limbs
(plane 0) from the instruction tape (plane 1). No auxiliary data touched. -/
def slot : Expr := .add (.reg .outer) (.reg .old)
def readOp (key : Expr) : Expr := .load .gram (.reg .labels) slot key
def first := readOp .zero
def second := readOp (.reg .labels)
def sign := readOp (.add (.reg .labels) (.reg .labels))
def limb (x : Expr) : Expr := .load .gram .zero x (.reg .dig)
def prev : Expr := .load .coeff .zero .zero .zero
def sum : Expr := .add (.add (limb first) (.mul sign (limb second))) prev
def digit := table balanced sum (-33) 67
def shift := table out sum (-33) 67
def cycle : Cmd := .both (.store .gram .zero slot (.reg .dig) digit)
  (.store .coeff .zero .zero .zero shift)
def row : Cmd := .both (.store .coeff .zero .zero .zero .zero) (.loop .dig (.reg .inner) cycle)
def batch : Cmd := .loop .old (.reg .ti) row

structure WordAt (h : Mem b) (n i : Nat) (α : Nat→Int) : Prop where
  addr : Small b i
  read : ∀ k<n+1,get h .gram 0 i k=α k
  bound : Within (n+1) α 16

structure Op (h : Mem b) (m i j : Nat) (s : Int) : Prop where
  base : Small b m
  left : get h .gram 1 m 0=i
  right : get h .gram 1 m 1=j
  op : get h .gram 1 m 2=s
  pm : s=1 ∨ s= -1

structure Args (ρ : Env b) (n r t : Nat) : Prop extends Const ρ where
  start : atReg ρ .outer r
  index : atReg ρ .old t
  span : atReg ρ .inner (n+1)

theorem Args.set (p : Args ρ n r t) (k : Nat) : Args (bind ρ .dig k) n r t :=
  ⟨⟨one_saved p.one (by decide),one_saved p.neg (by decide),p.space⟩,
   one_saved p.start (by decide),one_saved p.index (by decide),one_saved p.span (by decide)⟩

theorem Args.slot (p : Args ρ n r t) (op : Op h (r+t) i j s) :
    Eval h ρ Low32.slot (r+t : Nat) 3 := by
  rw [Int.natCast_add]
  exact .add (var_read p.start) (var_read p.index) (by simpa using nat_fits op.base)

theorem Args.sum (p : Args ρ n r t) (op : Op h (r+t) i j s) (idx : atReg ρ .dig k)
    (lt : k<n+1) (a : WordAt h n i α) (c : WordAt h n j β)
    (acc : get h .coeff 0 0 0=carry (combine α β s) k) :
    Eval h ρ Low32.sum (raw (combine α β s) k) 33 := by
  have dst := p.slot op
  have ai : Eval h ρ first i 6 := by rw [←op.left];exact .load (var_read p.one) dst zero_read
  have aj : Eval h ρ second j 6 := by rw [←op.right];exact .load (var_read p.one) dst (var_read p.one)
  have sg : Eval h ρ sign s 8 := by
    rw [←op.op]
    exact .load (var_read p.one) dst (.add (var_read p.one) (var_read p.one) (p.fits (by decide)))
  have x : Eval h ρ (limb first) (α k) 9 := by
    rw [←a.read _ lt];exact .load zero_read ai (var_read idx)
  have y : Eval h ρ (limb second) (β k) 9 := by
    rw [←c.read _ lt];exact .load zero_read aj (var_read idx)
  have z : Eval h ρ prev (carry (combine α β s) k) 4 := by
    rw [←acc];exact .load zero_read zero_read zero_read
  have bound : -16 ≤ s*β k ∧ s*β k ≤16 := by
    have := c.bound k lt; rcases op.pm with rfl|rfl <;>omega
  have := a.bound k lt
  have q := small a.bound c.bound op.pm lt
  have := limited (combine α β s) k
  exact .add (.add x (.mul sg y (p.fits (by omega))) (p.fits (by omega))) z (p.fits (by omega))

theorem Args.values (p : Args ρ n r t) (op : Op h (r+t) i j s) (idx : atReg ρ .dig k)
    (lt : k<n+1) (a : WordAt h n i α) (c : WordAt h n j β)
    (acc : get h .coeff 0 0 0=carry (combine α β s) k) :
    ∃ q l, Eval h ρ digit (canonical (combine α β s) k) q ∧
      Eval h ρ shift (carry (combine α β s) (k+1)) l ∧ q≤7100 ∧ l≤7100 := by
  have e := p.sum op idx lt a c acc
  have q := small a.bound c.bound op.pm lt
  obtain ⟨q₁,v₁,b₁⟩ := p.lookup e balanced (fun z=>by unfold balanced;omega) (-33) (n:=67) (by omega)
  obtain ⟨q₂,v₂,b₂⟩ := p.lookup e out (fun z=>by unfold out;split <;> omega) (-33) (n:=67) (by omega)
  exact ⟨q₁,q₂,v₁,v₂,by omega,by omega⟩

#print axioms Args.values
#print axioms normalize
end WordRAM.Native.Low32
