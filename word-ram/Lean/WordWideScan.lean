import WordWideTable
namespace WordWide
open WordRAM
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800

def cell (r : Reg) : Expr := .load .digit (.reg r) (.reg .dig) .zero
def gap : Expr := .add (.add (cell .ti) (cell .tj))
    (.mul (.reg .scale) (.add (cell .outer) (cell .inner)))
def code : Expr := .add (.reg .hit) (.add gap gap)
def update := table rank code (-7) 15
def scan : Expr := .fold .dig .hit (.reg .width) update
def compare : Expr := table (fun z => if z≤0 then 1 else 0) scan (-3) 7

variable {b n m i j k l t : Nat} {h : Mem b} {ρ : Env b}
    {a c d e : Nat→Int} {z : Int}

structure Column (h : Mem b) (n i : Nat) (f : Nat→Int) : Prop where
  addr : Small b i
  value : ∀ k<n, get h .digit i k 0 = f k
  digit : ∀ k<n, Bit (f k)

structure Batch (h : Mem b) (ρ : Env b) (n : Nat) (a c d e : Nat→Int)
    : Prop extends Constants ρ where
  count : atReg ρ .width n
  fst : ∃ i : Nat, atReg ρ .ti i ∧ Column h n i a
  snd : ∃ j : Nat, atReg ρ .tj j ∧ Column h n j c
  third : ∃ k : Nat, atReg ρ .outer k ∧ Column h n k d
  fourth : ∃ l : Nat, atReg ρ .inner l ∧ Column h n l e

theorem Batch.bind (p : Batch h ρ n a c d e) (i : Nat) (z : Int) :
    Batch h (bind2 ρ .dig .hit i z) n a c d e := by
  obtain ⟨⟨o,v,s⟩,ct,⟨i₀,r₀,p₀⟩,⟨i₁,r₁,p₁⟩,⟨i₂,r₂,p₂⟩,⟨i₃,r₃,p₃⟩⟩ := p
  exact ⟨⟨saved o (by decide) (by decide),saved v (by decide) (by decide),s⟩,
    saved ct (by decide) (by decide),⟨_,saved r₀ (by decide) (by decide),p₀⟩,
    ⟨_,saved r₁ (by decide) (by decide),p₁⟩,⟨_,saved r₂ (by decide) (by decide),p₂⟩,
    ⟨_,saved r₃ (by decide) (by decide),p₃⟩⟩

theorem load {r : Reg} (p : ∃ i : Nat, atReg ρ r i ∧ Column h n i a)
    (idx : atReg ρ .dig t) (lt : t<n) : Eval h ρ (cell r) (a t) 4 ∧ 0≤a t ∧ a t≤1 := by
  obtain ⟨i,reg,g⟩ := p
  refine ⟨?_,by rcases g.digit t lt with q|q <;> omega⟩
  rw [←g.value t lt]
  exact .load (var_read reg) (var_read idx) zero_read

theorem Batch.evalCode (p : Batch h ρ n a c d e) (idx : atReg ρ .dig t) (lt : t<n)
    (old : atReg ρ .hit z) (small : -3≤z ∧ z≤3) :
    Eval h ρ code (z + 2*delta a c d e t) 45 ∧ -2≤delta a c d e t ∧ delta a c d e t≤2 := by
  obtain ⟨x,bx⟩ := load p.fst idx lt
  obtain ⟨y,by'⟩ := load p.snd idx lt
  obtain ⟨v,bv⟩ := load p.third idx lt
  obtain ⟨w,bw⟩ := load p.fourth idx lt
  have p₀ := Eval.add x y (p.fits (by omega))
  have p₁ := Eval.mul (var_read p.neg) (Eval.add v w (p.fits (by omega))) (p.fits (by omega))
  have diff : Eval h ρ gap (delta a c d e t) 21 := by
    unfold delta
    rw [show a t+c t-(d t+e t)=a t+c t+ -1*(d t+e t) by omega]
    exact .add p₀ p₁ (p.fits (by omega))
  have v' : -2≤delta a c d e t ∧ delta a c d e t≤2 := by unfold delta;omega
  refine ⟨?_,v'⟩
  rw [show 2*delta a c d e t=delta a c d e t+delta a c d e t by omega]
  exact .add (var_read old) (.add diff diff (p.fits (by omega))) (p.fits (by omega))

theorem Batch.run (p : Batch h ρ n a c d e) (m : Nat) (le : m≤n) :
    ∃ z k,Iter h ρ .dig .hit update m z k ∧ Zone (2^m) (low (delta a c d e) m) z ∧
      k≤1+940*m := by
  induction m with
  | zero => exact ⟨0,1,.start,by unfold Zone; simp [low],by omega⟩
  | succ m ih =>
    obtain ⟨z,k,done,inv,fee⟩ := ih (by omega)
    have bound := inv.small
    have fit := p.fits (z:=z) (by omega)
    have addr := p.count.small.down (show m≤n by omega)
    have cur := p.bind m z
    obtain ⟨val,sz⟩ := cur.evalCode (counter addr (by decide)) le (accumulator fit) bound
    obtain ⟨q,test,cost⟩ := ranked cur.toConstants val (by omega)
    refine ⟨_,_,.step done addr fit test,?_,by omega⟩
    rw [low,Int.pow_succ,Int.mul_comm (2^m) 2]
    exact inv.step (Int.pow_pos (by decide)) sz

#print axioms Batch.run
end WordWide

