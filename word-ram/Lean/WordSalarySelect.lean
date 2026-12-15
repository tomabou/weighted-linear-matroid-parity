import WordSalaryQueue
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



namespace Select
open Codegen (Billable Plan Header)
open Cash (Given Dir)
open Flat (atAxis axis_mem)
variable {p q j d : Nat} {e : Expr} {f : Nat→Plan} {pred : Nat→Bool}

open Codegen (tag spin born)
variable {a₀ a₁ a₂ : Expr} {k₀ k₁ k₂ : Nat} {x₀ x₁ x₂ : Int}

def axis : Expr:=.load .gram (lit 11) (.reg .old) (lit 4)
def cell (k : Nat) : Expr:=.load .gram (lit 11) axis (lit k)
def paid : Expr:=.load .gram (lit 10) axis .zero
def raw0 :=cell 2
def raw1 :=cell 3
def prior : Expr:=.add raw0 (lit (-2))
def test : Expr:=.add raw0 (.mul (.reg .scale) raw1)
def birth : Expr:=.test (.add raw1 (.reg .labels)) (lit 2) (.reg .labels)
def edits : Inputs:=
  ⟨.test prior (cell 5) paid,.test prior birth raw0,.test prior .zero raw1,axis,
    .test test .zero (.reg .labels)⟩
def starts : Inputs:=⟨.add axis (.reg .labels),.zero,raw1,axis,.reg .labels⟩
def stops : Inputs:=⟨paid,raw0,.zero,axis,.reg .labels⟩

structure Roster (h : Mem b) (x : Sheet F P) : Prop where
  axis : ∀t<(axes x).length,get h .gram 11 t 4=atAxis (axes x) t

def slope (x : Sheet F P) (i : Nat) := tag (WordOrbit.raw x.line i)
def priorAt (x : Sheet F P) (i : Nat) : Int:=if i∈axes x then slope x i else 2

structure Posting (h : Mem b) (x y : Sheet F P) (send : Nat→Nat) : Prop extends Roster h y where
  oldSlope : ∀i∈axes y,get h .gram 11 i 2=priorAt x i
  newSlope : ∀i∈axes y,get h .gram 11 i 3=slope y i
  sender : ∀i∈axes y,i∉axes x→get h .gram 11 i 5=send (parent y.line i)

def Firm (old : Mem b) (ρ : Env b) (a : Expr) (v : Int) (n : Nat) :=
  ∀h,Stable old h→Eval h ρ a v n

theorem Firm.literal (a : Const ρ) (n : Int) (sm : n.natAbs≤33) :
    Firm old ρ (lit n) n (1+2*n.natAbs) := fun _ _=>a.literal _ (by omega)

theorem Firm.reg {d : Reg} (a : atReg ρ d v) : Firm old ρ (.reg d) v 1 :=
  fun _ _=>var_read a
theorem Firm.zero : Firm old ρ .zero 0 1:=fun _ _=>zero_read

theorem Firm.add (a : Firm old ρ a₀ x₀ k₀) (c : Firm old ρ a₁ x₁ k₁)
    (fit : Fits b (x₀+x₁)) : Firm old ρ (.add a₀ a₁) (x₀+x₁) (k₀+k₁+1) :=
  fun _ s=>.add (a _ s) (c _ s) fit

theorem Firm.mul (a : Firm old ρ a₀ x₀ k₀) (c : Firm old ρ a₁ x₁ k₁)
    (fit : Fits b (x₀*x₁)) : Firm old ρ (.mul a₀ a₁) (x₀*x₁) (k₀+k₁+1) :=
  fun _ s=>.mul (a _ s) (c _ s) fit

theorem Firm.yes (a : Firm old ρ a₀ x₀ k₀) (eq : x₀=0) (c : Firm old ρ a₁ x₁ k₁) :
    Firm old ρ (.test a₀ a₁ a₂) x₁ (k₀+k₁+1) := by
  subst x₀;exact fun _ s=>.yes (a _ s) (c _ s)
theorem Firm.no (a : Firm old ρ a₀ x₀ k₀) (ne : x₀≠0) (c : Firm old ρ a₂ x₂ k₂) :
    Firm old ρ (.test a₀ a₁ a₂) x₂ (k₀+k₂+1) :=
  fun _ s=>.no (a _ s) ne (c _ s)

theorem Firm.finish (a : Firm old ρ e v n) (le : n≤256) (fit : Fits b v) :
    Produces old ρ e v := ⟨fun _ s=>⟨_,a _ s,le⟩,fit⟩

theorem Firm.getAt (c : Const ρ)
    (a : Firm old ρ a₀ i k₀) (p : Nat) (lp : p≤33) (ne : p≠9) (d : Nat) (ld : d≤33)
    (eq : get old .gram p i d=v) :
    Firm old ρ (.load .gram (lit p) a₀ (lit d)) v (1+2*p+k₀+(1+2*d)+1) := by
  intro h s
  rw [←eq,←s.safe p (c.space.down (by omega)) ne]
  exact .load (c.literal _ (by omega)) (a _ s) (c.literal _ (by omega))

theorem Firm.grab (c : Const ρ)
    (a : Firm old ρ axis i 34) (eq : get old .gram 10 i 0=j) :
    Firm old ρ paid j 57 := by
  intro h s
  rw [←eq,←s.safe 10 (c.space.down (by decide)) (by decide)]
  exact .load (c.literal _ (by decide)) (a _ s) zero_read

theorem Firm.pos (a : Firm old ρ (.load .gram a₀ a₁ a₂) v n) : Fits b v :=
  Ingest.writtenAt (a _ Stable.id)

theorem scan (c : Const ρ) (e : atReg ρ .old t)
    (a : get old .gram 11 t 4=i) : Firm old ρ axis i 34 :=
  Firm.getAt c (.reg e) _ (by decide) (by decide) _ (by decide) a

theorem bounded (a : Role) : -1≤tag a ∧ tag a≤1 := by cases a <;> decide

theorem changed_read (c : Const ρ)
    (l : Firm old ρ raw0 (priorAt x i) 63)
    (r : Firm old ρ raw1 (slope y i) 65) :
    Produces old ρ edits.flag (decide (i∉axes x ∨ WordOrbit.raw y.line i≠WordOrbit.raw x.line i)).toNat := by
  have b₀ : -1≤priorAt x i ∧ priorAt x i≤2 := by
    unfold priorAt slope;split
    · have := bounded (WordOrbit.raw x.line i);omega
    decide
  have b₁ : -1≤slope y i ∧ slope y i≤1:=bounded _
  have t:=l.add ((Firm.reg c.neg).mul r (c.fits (by omega))) (c.fits (by omega))
  have equal : priorAt x i+ -1*slope y i=0 ↔ ¬(i∉axes x ∨ WordOrbit.raw y.line i≠WordOrbit.raw x.line i) := by
    by_cases mi : i∈axes x
    · simp only [priorAt,slope,mi,ite_true,not_true_eq_false,false_or]
      cases WordOrbit.raw x.line i <;> cases WordOrbit.raw y.line i <;> decide
    unfold priorAt;rw [ite_eq_right mi];simp [mi];omega
  by_cases q : i∉axes x ∨ WordOrbit.raw y.line i≠WordOrbit.raw x.line i
  · rw [decide_eq_true q]
    exact (t.no (a₁:=.zero) (fun eq=>equal.mp eq q) (Firm.reg c.one)).finish (by decide) (c.fits (by decide))
  rw [decide_eq_false q]
  exact (t.yes (a₂:=.reg .labels) (equal.mpr q) Firm.zero).finish (by decide) fits_zero

theorem bornRead {a : Role} (c : Const ρ) (l : Firm old ρ prior (2 + -2) 69)
    (r : Firm old ρ raw1 (tag a) 65) :
    Produces old ρ edits.l (if a=.minus then 2 else 1) := by
  have e:=r.add (Firm.reg c.one) (c.fits (by have:=bounded a;omega))
  cases a <;> first
    | exact (l.yes (a₂:=raw0) (a₁:=birth) (by decide) (e.yes (by decide) (Firm.literal c 2 (by decide)))).finish (by decide) (c.fits (by decide))
    | exact (l.yes (a₂:=raw0) (a₁:=birth) (by decide) (e.no (by decide) (Firm.reg c.one))).finish (by decide) (c.fits (by decide))

theorem posted (c : Const ρ) (cnt : atReg ρ .terms (axes y).length)
    (a : Posting old x y send) (b₀ : Dir old (axes x) dir) :
    Spec old ρ (axes y) edits (Codegen.edit x y dir send)
      (fun i=>decide (i∉axes x ∨ WordOrbit.raw y.line i≠WordOrbit.raw x.line i)) := by
  intro t mt
  let i:=atAxis (axes y) t
  have mi : i∈axes y:=axis_mem mt
  let σ:=bind ρ .old t
  have p : Const σ:=⟨c.one,c.neg,c.space⟩
  have f:=scan p (one_bound (cnt.small.down (Nat.le_of_lt mt))) (a.axis _ mt)
  have l : Firm old σ raw0 (priorAt x i) 63 :=Firm.getAt p f 11 (by decide) (by decide) 2 (by decide) (a.oldSlope _ mi)
  have r : Firm old σ raw1 (slope y i) 65 :=Firm.getAt p f 11 (by decide) (by decide) 3 (by decide) (a.newSlope _ mi)
  have flag:=changed_read p l r
  have pos:=f.finish (by decide) f.pos
  have sel : Firm old σ prior (priorAt x i+ -2) 69:=
    l.add (Firm.literal p (-2) (by decide)) (p.fits (by
      unfold priorAt slope;have:=bounded (WordOrbit.raw x.line i);split <;>omega))
  have hy:=bounded (WordOrbit.raw y.line i)
  have hx:=bounded (WordOrbit.raw x.line i)
  unfold Codegen.edit
  by_cases m : i∈axes x
  · rw [ite_eq_left m]
    have e : priorAt x i+ -2≠0:=by unfold priorAt slope;rw [ite_eq_left m];omega
    have ref:=Firm.grab p f (b₀ _ m)
    rw [priorAt,ite_eq_left m] at l
    exact ⟨(sel.no (a₁:=cell 5) e ref).finish (by decide) ref.pos,
      (sel.no (a₁:=birth) e l).finish (by decide) l.pos,
      (sel.no (a₁:=.zero) e r).finish (by decide) r.pos,pos,flag,
      ⟨hx.1,Int.le_trans hx.2 (by decide)⟩,hy⟩
  rw [ite_eq_right m]
  have ref:=Firm.getAt p f 11 (by decide) (by decide) 5 (by decide) (a.sender _ mi m)
  rw [priorAt,ite_eq_right m] at sel
  exact ⟨(sel.yes (a₂:=paid) (by decide) ref).finish (by decide) ref.pos,bornRead p sel r,
    (sel.yes (a₂:=raw1) (by decide) Firm.zero).finish (by decide) fits_zero,
    pos,flag,by dsimp only [Codegen.born];split <;>decide,by dsimp only [Codegen.born];decide⟩

#print axioms posted

theorem start (c : Const ρ) (cnt : atReg ρ .terms (axes x).length)
    (a : Roster old x) (room : ∀i∈axes x,Small b (i+1))
    (ready : ∀i∈axes x,get old .gram 11 i 3=slope x i) :
    Spec old ρ (axes x) starts (Codegen.init x (fun i=>i+1)) (fun _=>true) := by
  intro t mt
  let i:=atAxis (axes x) t
  have mi : i∈axes x:=axis_mem mt
  let σ:=bind ρ .old t
  have p : Const σ:=⟨c.one,c.neg,c.space⟩
  have f:=scan p (one_bound (cnt.small.down (Nat.le_of_lt mt))) (a.axis _ mt)
  have r : Firm old σ raw1 (slope x i) 65 :=Firm.getAt p f 11 (by decide) (by decide) 3 (by decide) (ready _ mi)
  have fit:=nat_fits (room _ mi)
  have src : Firm old σ starts.src (i+1:Nat) 36 := by
    rw [Int.natCast_add,Int.natCast_one] at fit ⊢
    exact f.add (Firm.reg p.one) fit
  exact ⟨src.finish (by decide) fit,Firm.zero.finish (by decide) fits_zero,
    r.finish (by decide) r.pos,f.finish (by decide) f.pos,
    (Firm.reg p.one).finish (by decide) (p.fits (by decide)),
    by change -1≤(0:Int) ∧ (0:Int)≤2;decide,bounded _⟩

theorem stop (c : Const ρ) (cnt : atReg ρ .terms (axes x).length)
    (a : Roster old x) (d : Dir old (axes x) dir)
    (ready : ∀i∈axes x,get old .gram 11 i 2=slope x i) :
    Spec old ρ (axes x) stops (Codegen.stop x dir) (fun _=>true) := by
  intro t mt
  let i:=atAxis (axes x) t
  have mi : i∈axes x:=axis_mem mt
  let σ:=bind ρ .old t
  have p : Const σ:=⟨c.one,c.neg,c.space⟩
  have f:=scan p (one_bound (cnt.small.down (Nat.le_of_lt mt))) (a.axis _ mt)
  have l : Firm old σ raw0 (slope x i) 63 :=Firm.getAt p f 11 (by decide) (by decide) 2 (by decide) (ready _ mi)
  have src:=Firm.grab p f (d _ mi)
  have k:=bounded (WordOrbit.raw x.line i)
  exact ⟨src.finish (by decide) src.pos,l.finish (by decide) l.pos,
    Firm.zero.finish (by decide) fits_zero,f.finish (by decide) f.pos,
    (Firm.reg p.one).finish (by decide) (p.fits (by decide)),
    ⟨k.1,Int.le_trans k.2 (by decide)⟩,bounded .idle⟩

#print axioms start
#print axioms stop

end Select
end Salary
end WordRAM.Native.Low32

