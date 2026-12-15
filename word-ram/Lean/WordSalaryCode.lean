import WordSalaryBatch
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


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)

namespace Codegen
open Flat (Clean writing Kept At triple two base baseNext)
variable {A : Nat→Form} {c : Nat}

structure Plan where
  src : Nat
  left : Int
  right : Int

def Plan.make (p : Plan) (o : Nat) : Form :=
  ⟨if p.left=2 then 0 else p.src, if p.left=2 then p.src else if p.left=0 then 0 else o,
    if p.left=2 then -1 else if p.left= -1 then -1 else 1,
    if p.right=0 then 0 else o, if p.right=1 then -1 else 1⟩

structure Plan.From (z : Plan) (h : Mem b) (t : Nat) : Prop where
  ref : get h .gram 9 t 0=z.src
  lhs : get h .gram 9 t 1=z.left
  rhs : get h .gram 9 t 2=z.right
  lo : -1≤z.left ∧ z.left≤2
  hi : -1≤z.right ∧ z.right≤1

def info (k : Nat) : Expr := .load .gram (lit 9) (.reg .old) (lit k)
def bud : Expr := .add (info 1) (lit (-2))
def first : Expr := .test bud .zero (info 0)
def second : Expr := .test bud (info 0) (.test (info 1) .zero (.reg .hit))
def third : Expr := .test bud (.reg .scale) (.test (.add (info 1) (.reg .labels)) (.reg .scale) (.reg .labels))
def fourth : Expr := .test (info 2) .zero (.reg .hit)
def fifth : Expr := .test (.add (info 2) (.reg .scale)) (.reg .scale) (.reg .labels)
def head : Cmd := Flat.triple (base .old) first second third
def tail : Cmd := Flat.triple (baseNext .old) (base .old) fourth fifth
def write : Cmd := .both head tail
def prep : Cmd := .loop .old (.reg .tj) write

def Billable (h : Mem b) (ρ : Env b) (a : Expr) (x : Int) (pay : Nat) :=
  ∃fee,Eval h ρ a x fee ∧ fee≤pay
variable {a₀ a₁ a₂ : Expr} {z : Plan}
theorem Billable.exact (q : Eval h ρ a₀ s m) : Billable h ρ a₀ s m := ⟨_,q,Nat.le_refl _⟩

theorem Billable.branch {c d : Int}
    (test : Eval h ρ a₀ v t) (yes : Billable h ρ a₁ c n) (no : Billable h ρ a₂ d m) :
    Billable h ρ (.test a₀ a₁ a₂) (if v=0 then c else d) (t+max n m+1) := by
  obtain ⟨_,x,px⟩:=yes
  obtain ⟨_,y,py⟩:=no
  split
  next eq => subst v;exact ⟨_,.yes test x,by omega⟩
  next ne => exact ⟨_,.no test ne y,by omega⟩

theorem info_read (p : At ρ r c t) (q : Clean old h)
    (l : k≤33) (eq : get old .gram 9 t k=v) :
    Eval h ρ (info k) v (22+2*k) := by
  rw [←eq,q.grid 9 (p.space.down (by decide)) (by decide)]
  have digit := p.literal (h:=h) k (by omega)
  rw [Int.natAbs_natCast] at digit
  rw [show 22+2*k=19+1+(1+2*k)+1 by omega]
  exact .load (p.literal 9 (by decide)) (var_read p.idx) digit

theorem lower (p : At ρ r c t) (q : Clean old h) (u : atReg ρ .hit o)
    (y : z.From old t) :
    Billable h ρ first (z.make o).ini 53 ∧
    Billable h ρ second (z.make o).src 57 ∧
    Billable h ρ third (z.make o).sig 59 ∧
    Billable h ρ fourth (z.make o).add 28 ∧
    Billable h ρ fifth (z.make o).op 30 := by
  have src := info_read p q (by decide) y.ref
  have l := info_read p q (by decide) y.lhs
  have r := info_read p q (by decide) y.rhs
  have one := var_read (h:=h) p.one
  have neg := var_read (h:=h) p.neg
  have w := var_read (h:=h) u
  have t := Eval.add l (p.literal (-2) (by decide)) (p.fits (by have := y.lo;omega))
  have a := Eval.add l one (p.fits (by have := y.lo;omega))
  have b := Eval.add r neg (p.fits (by have := y.hi;omega))
  have fst := Billable.branch t (.exact zero_read) (.exact src)
  have snd := Billable.branch t (.exact src) (Billable.branch l (.exact zero_read) (.exact w))
  have thd := Billable.branch t (.exact neg) (Billable.branch a (.exact neg) (.exact one))
  have fth := Billable.branch r (.exact zero_read) (.exact w)
  have fif := Billable.branch b (.exact neg) (.exact one)
  have nat_if (p : Prop) [Decidable p] (a b : Nat) : ((if p then a else b : Nat) : Int) = if p then (a:Int) else (b:Int) := by split <;> rfl
  simp only [first,second,third,fourth,fifth,bud,Plan.make,nat_if]
  simp only [show z.left+ -2=0 ↔ z.left=2 by omega] at fst snd thd
  simp only [show z.left+1=0 ↔ z.left= -1 by omega] at thd
  simp only [show z.right+ -1=0 ↔ z.right=1 by omega] at fif
  exact ⟨fst,snd,thd,fth,fif⟩

theorem put3 {dst l u sg : Expr} {a₁ a₂ a₃ a₄ : Nat} (p : At ρ r c t)
    (a : Flat.Reader ρ h dst k a₁) (x : Billable h ρ l i a₂) (y : ∀g,Clean h g → ∃ q,Eval g ρ u j q ∧ q≤a₃)
    (e : ∀ g : Mem b,Clean h g → Billable g ρ sg s a₄)
    (sk : Small b k) (si : Small b i) (sj : Small b j) (pm : s=1∨s= -1) :
    ∃ h' q,Exec h ρ (Flat.triple dst l u sg) h' q ∧ Clean h h' ∧
      Kept h h' k ∧ Op h' k i j s ∧ q≤3*a₁+a₂+a₃+a₄+12 := by
  let h₁ := put h .gram 1 k 0 i
  let h₂ := put h₁ .gram 1 k 1 j
  let h₃ := put h₂ .gram 1 k 2 s
  have clean : Clean h h₁ := writing _ _ _ _
  have next : Clean h h₂ := clean.trans (writing _ _ _ _)
  have s₁ : Small b 1 := p.space.down (by decide)
  have s₂ : Small b 2 := p.space.down (by decide)
  have ss : Fits b s := p.fits (by omega)
  obtain ⟨cost₁,x,lim₁⟩:=x
  have exec₁ : Exec h ρ (.store .gram (.reg .labels) dst .zero l) h₁ (1+a₁+1+cost₁+1) :=
    .store (var_read p.one) (a h .refl) zero_read x
  obtain ⟨q,ey,fy⟩ := y h₁ clean
  have exec₂ : Exec h₁ ρ (.store .gram (.reg .labels) dst (.reg .labels) u) h₂ (1+a₁+1+q+1) :=
    .store (var_read p.one) (a h₁ clean) (var_read p.one) ey
  obtain ⟨cost₃,last,lim₃⟩:=e h₂ next
  have exec₃ : Exec h₂ ρ (.store .gram (.reg .labels) dst two sg) h₃ (1+a₁+3+cost₃+1) :=
    .store (var_read p.one) (a h₂ next) p.two last
  refine ⟨_,_,.both exec₁ (.both exec₂ exec₃),next.trans (writing _ _ _ _),?_,?_,by omega⟩
  · intro d i' j' s' lt op
    have ne : d≠k := by omega
    have untouched (d' : Nat) : get h₃ .gram 1 d d'=get h .gram 1 d d' := by
      simp [get,h₃,h₂,h₁,put,idx_eq op.base,ne]
    exact ⟨op.base,(untouched _).trans op.left,(untouched _).trans op.right,
      (untouched _).trans op.op,op.pm⟩
  refine ⟨sk,?_,?_,written s₁ sk s₂ ss,pm⟩
  · unfold h₃ h₂
    rw [read_put _ _ _ s₁ sk small_zero _ _ _ ss,ite_eq_right (by simp)]
    rw [read_put _ _ _ s₁ sk small_zero _ _ _ (nat_fits sj),ite_eq_right (by simp)]
    exact written s₁ sk small_zero (nat_fits si)
  unfold h₃
  rw [read_put _ _ _ s₁ sk s₁ _ _ _ ss,ite_eq_right (by simp)]
  exact written s₁ sk s₁ (nat_fits sj)


theorem pair (p : At ρ r c t) (q : Clean old h) (arg : atReg ρ .hit o)
    (y : z.From old t) (space : Small b (r+2*t+1)) :
    ∃ h' cost, Exec h ρ write h' cost ∧ Clean h h' ∧ Kept h h' (r+2*t) ∧
      (z.make o).At h' (r+2*t) ∧ cost≤310 := by
  have si : Small b (z.make o).ini := by
    simp only [Plan.make];split
    exact small_zero
    exact Seed.fits_get y.ref
  have sj : Small b (z.make o).src := by
    simp only [Plan.make];split
    exact Seed.fits_get y.ref
    split
    exact small_zero
    exact arg.small
  have sa : Small b (z.make o).add := by
    simp only [Plan.make];split
    exact small_zero
    exact arg.small
  have sk : Small b (r+2*t) := space.down (by omega)
  obtain ⟨g,fst,a,clean,kept,op,lim⟩:= put3 (dst:=base .old) (u:=second) (sg:=third)
    p (fun _ _=>p.base p.idx sk) (lower p q arg y).1
    (fun _ c=>(lower p (q.trans c) arg y).2.1)
    (fun _ c=>(lower p (q.trans c) arg y).2.2.1)
    sk si sj (by simp only [Plan.make];repeat' first|split|omega)
  obtain ⟨g',snd,a',clean',kept',op',lim'⟩:=put3 (dst:=baseNext .old) (u:=fourth) (sg:=fifth)
    p (fun _ _=>p.next p.idx space) (.exact (p.base p.idx sk))
    (fun _ c=>(lower p ((q.trans clean).trans c) arg y).2.2.2.1)
    (fun _ c=>(lower p ((q.trans clean).trans c) arg y).2.2.2.2)
    space sk sa (by simp only [Plan.make];split <;>omega)
  exact ⟨_,_,.both a a',clean.trans clean',fun lt op=>kept' (by omega) (kept lt op),
    ⟨kept' (by omega) op,op'⟩,by omega⟩

def tag : Role→Int
  | .plus=>1 | .minus=> -1 | .idle=>0

def spin (i : Nat) (a b : Role) : Plan := ⟨i,tag a,tag b⟩
def born (i : Nat) (k : Role) : Plan := ⟨i,if k=.minus then 2 else 1,0⟩

def init (x : Sheet F P) (dir : Nat→Nat) (i : Nat) :=
  spin (dir i) .idle (WordOrbit.raw x.line i)
def stop (x : Sheet F P) (dir : Nat→Nat) (i : Nat) :=
  spin (dir i) (WordOrbit.raw x.line i) .idle
def edit (x y : Sheet F P) (dir send : Nat→Nat) (i : Nat) :=
  if i∈axes x then spin (dir i) (WordOrbit.raw x.line i) (WordOrbit.raw y.line i)
  else born (send (parent y.line i)) (WordOrbit.raw y.line i)

theorem spin_eq (i o : Nat) (a b : Role) : (spin i a b).make o=rotate i o a b := by
  cases a <;> cases b <;> rfl
theorem born_eq (i o : Nat) (a : Role) : (born i a).make o=fresh i o a := by
  cases a <;> rfl
theorem edit_eq (x y : Sheet F P) (dir send : Nat→Nat) (i o : Nat) :
    (edit x y dir send i).make o=applyAt x y dir send o i := by
  unfold edit applyAt;split
  · exact spin_eq _ _ _ _
  exact born_eq _ _ _

def Data (h : Mem b) (L : List Nat) (q : Nat→Plan) :=
  ∀t<L.length,(q (Flat.atAxis L t)).From h t

structure Header (ρ : Env b) (n r m o : Nat) : Prop extends Registers ρ n r (2*m) where
  len : atReg ρ .tj m
  ori : atReg ρ .hit o
  room : Small b (r+2*m)

variable {q : Nat→Plan}
theorem stage (p : Header ρ n r L.length o) (d : Data old L q)
    (eq : ∀i,(q i).make o=A i) (t : Nat) (le : t≤L.length) :
    ∃ h cost, Steps old ρ .old write t h cost ∧ Clean old h ∧
      (∀j<t,(A (Flat.atAxis L j)).At h (r+2*j)) ∧ cost≤1+313*t := by
  induction t with
  | zero => exact ⟨_,_,.start,.refl,by simp,by omega⟩
  | succ t ih =>
    obtain ⟨h,_,e,c,prev,lim⟩:=ih (by omega)
    have small := p.len.small.down (show t≤L.length by omega)
    have now : At (bind ρ .old t) r L.length t :=
      ⟨⟨one_saved p.one (by decide),one_saved p.neg (by decide),p.space⟩,
        one_saved p.start (by decide),one_saved p.len (by decide),one_bound small⟩
    obtain ⟨h',_,a,c',kept,op,bound⟩:=pair now c (one_saved p.ori (by decide)) (d _ le)
      (p.room.down (by omega))
    refine ⟨h',_,.step e small a,c.trans c',?_,by omega⟩
    intro j mj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with earlier|rfl
    · exact ⟨kept (by omega) (prev _ earlier).1,kept (by omega) (prev _ earlier).2⟩
    rw [eq] at op;exact op

theorem prepare (p : Header ρ n r L.length o) (d : Data old L q)
    (eq : ∀i,(q i).make o=A i) :
    ∃ h cost, Exec old ρ prep h cost ∧ Clean old h ∧
      Script h r L A ∧ cost≤4+313*L.length := by
  obtain ⟨h,c,run,f,ok,bnd⟩:=stage p d eq L.length (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read p.len) run,f,ok,by omega⟩

#print axioms prepare
end Codegen
end Salary
end WordRAM.Native.Low32

