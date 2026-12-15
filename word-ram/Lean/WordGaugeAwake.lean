import WordGaugeArmed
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

variable {A : Desk F P} {j d : Nat} {f : Nat→Tags} {form : Figure}

def Model (h : Mem b) (N : Nat) (A : Desk F P) :=
  ∃f, Data h N f ∧ ∀i∈A.shelf.axes,f i=read A.s i

theorem Model.route (m : Model h N x.line.desk) (a : Ready sc u x) (mk : k∈x.book.cs) :
    Record.Plus h N x k := by
  intro i hi on
  obtain ⟨f,v,g⟩:=m
  have h:= (v i hi).1
  rw [g _ (a.state.mounted.st.escrow.loc.scope _ mk _ on)] at h
  exact h

def number (A : Desk F P) (i : Nat) :=
  if i∈A.shelf.axes then A.s.g.block i+1 else 0

def equalBlock := eq (readAt 0) (.reg .blocks)
def same (A : Desk F P) (d i : Nat) := decide (number A i=A.s.g.block d+1)

theorem blockTest (a : Const ρ) (len : atReg ρ .terms N)
    (block : atReg ρ .blocks (A.s.g.block d+1:Nat))
    (tr : tracks h 0 N (number A)) (m : i<N) (y : Mem b)
    (gr : ∀x,Small b x→∀j,Small b j→x≠8 ∨ j<15 ∨ 17<j→∀z,get y .gram x j z=get h .gram x j z) :
    Reads y (bind ρ .inner i) equalBlock (bit (same A d i)) := by
  let σ:=bind ρ .inner i
  have c : Const σ:=⟨a.one,a.neg,a.space⟩
  have si : atReg σ .inner i:=one_bound (len.small.down (by omega))
  have v:=read8 (h:=y) c si (p:=0) (by decide)
  rw [gr _ (c.space.down (by decide)) _ (c.space.down (by decide)) (by decide),tr i m] at v
  have sm : Fits b (number A i):=by rw [←tr i m];exact Subtype.property _
  exact Reads.equal c v (.reg (show atReg σ .blocks (A.s.g.block d+1:Nat) from block)) sm block.small

def flagAt (wake : Bool) := if wake then 16 else 17
def eligible (wake : Bool) (t : Tags) := if wake then t.idle else t.candidate

def turn (wake : Bool) := armed equalBlock (readAt (flagAt wake)) (.reg .ti) (.reg .tj)

theorem turning (a : Const ρ) (len : atReg ρ .terms N)
    (block : atReg ρ .blocks (A.s.g.block d+1:Nat))
    (tr : tracks h 0 N (number A)) (hit : atReg ρ .ti d) (tip : atReg ρ .tj r)
    (prior : Data h N f) (w : Bool) :
    Supplied (turn w) h ρ N (replace f (same A d) (fun i=>eligible w (f i)) d r) := by
  refine armedAt a len hit tip prior ?_ (fun _ m y=>blockTest a len block tr m y)
  intro i m y hy
  refine ⟨blockTest a len block tr m y hy.gr,fun _=>?_⟩
  have c : Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
  have si : atReg (bind ρ .inner i) .inner i:=one_bound (len.small.down (by omega))
  have v:=read8 (h:=y) c si (p:=flagAt w) (by cases w <;> decide)
  rw [hy.old _ (by cases w <;> decide) (by cases w <;> decide)] at v
  cases w
  · unfold flagAt at v;rw [ite_eq_right (by decide),(prior i m).2.1] at v;exact v
  unfold flagAt at v;rw [ite_eq_left rfl,(prior i m).2.2] at v;exact v

def Yields (codec : Codec F f₀) (I : InputROM b f₀) (prog : List Code)
    (σ : State b f₀) (file : File b) (N : Nat) (form : Figure) (A : Desk F P) :=
  ∃out d,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩)
    d ∧ d≤5+N*form.rate ∧ UpTo file.main out N ∧ Model out N A

theorem dispatch (a : Const file.env) (len : atReg file.env .terms N)
    (body : Supplied form file.main file.env N f)
    (live : ∀i∈A.shelf.axes,f i=read A.s i) (code : Native.fetch prog σ=.execute false form.op) :
    Yields codec I prog σ file N form A := by
  obtain ⟨z,⟨d,e,r⟩,fr,data⟩:=change a len body
  refine ⟨_,d+1,.one ?_,by omega,fr,_,data,live⟩
  unfold Tick;rw [code];exact .execute e

theorem rising (a : Const file.env) (len : atReg file.env .terms N)
    (block : atReg file.env .blocks (x.line.desk.s.g.block j+1:Nat))
    (tr : tracks file.main 0 N (number x.line.desk))
    (hit : atReg file.env .ti j) (tip : atReg file.env .tj (head x.line j))
    (prior : Model file.main N x.line.desk)
    (re : Reach T sc u x) (mj : j∈x.line.desk.shelf.axes)
    (idle : x.line.desk.s.g.role j=.idle) (r : Nat)
    (code : Native.fetch prog σ=.execute false (turn true).op) :
    Yields codec I prog σ file N (turn true) (x.line.rising r j).desk := by
  obtain ⟨_,v,g⟩:=prior
  refine dispatch a len (turning a len block tr hit tip v true) ?_ code
  intro i m
  change i∈x.line.desk.shelf.axes at m
  rw [wake re mj idle m]
  simp [replace,same,number,m,g _ m,eligible]

theorem swing (a : Const file.env) (len : atReg file.env .terms N)
    (block : atReg file.env .blocks (A.s.g.block d+1:Nat)) (tr : tracks file.main 0 N (number A))
    (hit : atReg file.env .ti d) (tip : atReg file.env .tj d)
    (prior : Model file.main N A) (r : Nat)
    (code : Native.fetch prog σ=.execute false (turn false).op) :
    Yields codec I prog σ file N (turn false) (A.swing d r) := by
  obtain ⟨_,v,g⟩:=prior
  refine dispatch a len (turning a len block tr hit tip v false) ?_ code
  intro i m
  change i∈A.shelf.axes at m
  change _=read (A.s.reorient d) i
  rw [WordOrbit.Stamp.Color.direct]
  simp [replace,same,number,m,g _ m,eligible]

#print axioms rising
#print axioms swing

end Tint
end WordRAM.Native.Low32.Chrono
