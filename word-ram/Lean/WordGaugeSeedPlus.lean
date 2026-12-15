import WordGaugeCover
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

namespace Start
open PortChart (Job)
open SinglePortStart PortPivot
open ParityPriceDigits (count)
variable {J : Job F P} {Y : Ctrl F P} {program : PortChart.Cmd}

def isNil (a : Expr):Expr:=.test a (.reg .labels) .zero
def metadata (j : Nat) := Expr.load .gram (lit 5) (inc .inner) (lit j)
def index (j : Nat) := Expr.load .gram (lit 6) .zero (lit j)
def fresh := andE (isNil (metadata 3)) (notE (isNil (metadata 4)))
def kept := notE (iteE (eq (metadata 0) (index 1)) (.reg .labels)
    (eq (metadata 0) (index 2)))
def select := andE (readAt 3) (andE fresh kept)
def form : Figure := ⟨select,select,notE select⟩

theorem zeroBit (a : Const ρ) (h₀ : Reads h ρ e x₁) :
    Reads h ρ (isNil e) (bit (decide (x₁=0))) := by
  by_cases yes:x₁=0
  · rw [yes] at h₀ ⊢;exact h₀.yes (.reg a.one)
  rw [decide_eq_false yes];exact h₀.no yes .zero

theorem rawBit (J : Job F P) (i : Nat) :
    (decide (Seed.edge J i=0) && !(decide (Seed.delta J i=0))) =
      decide (ParityPriceDigits.count J.u≤i/2) := by
  unfold Seed.edge Seed.delta Seed.sign
  by_cases t:Seed.raw J i
  · have m:i/2<ParityPriceDigits.count J.u:=t
    simp [t,Nat.not_le_of_lt m]
    split <;> simp <;> omega
  have m:ParityPriceDigits.count J.u≤i/2:=Nat.le_of_not_lt t
  simp [Seed.swung,t,m]
  split <;> split <;> decide

theorem row (a : Const ρ) (idx : atReg ρ .inner i) (hi : Small b (i+1)) (l : j≤4) :
    Reads h ρ (metadata j) (get h .gram 5 (i+1) j) := by
  have ev:=Ingest.Const.incAt (h:=h) a _ idx hi
  refine .raw (.load (a.literal _ (by decide)) ev (a.literal _ (by omega))) ?_
  revert j;decide

theorem element (a : Const ρ) (l : j≤2) :
    Reads h ρ (index j) (get h .gram 6 0 j):=by
  refine .raw (.load (a.literal _ (by decide)) zero_read (a.literal _ (by omega))) ?_
  revert j;decide

theorem readColor (a : Const ρ) (idx : atReg ρ .inner i) (hi : Small b (i+1))
    (md : Seed.Metadata J h) (ps : Present h N (List.range (span J.u))) (mi:i<N) :
    Reads h ρ select (bit (color J i).plus) := by
  have act:=read8 (h:=h) a idx (p:=3) (by decide)
  rw [ps i mi] at act
  have seen : Reads h ρ (readAt 3) (bit (decide (i<span J.u))):=by
    simpa [bit] using act
  apply seen.ite
  · intro on
    have live:=_root_.of_decide_eq_true on
    have q := row (h:=h) a idx hi (j:=0) (by decide)
    have e := row (h:=h) a idx hi (j:=3) (by decide)
    have d := row (h:=h) a idx hi (j:=4) (by decide)
    have up := element (h:=h) a (j:=1) (by decide)
    have down := element (h:=h) a (j:=2) (by decide)
    rw [md.coord i live] at q
    rw [md.indirect i live] at e
    rw [md.swing i live] at d
    rw [md.top] at up
    rw [md.mate] at down
    have valid:Reads h ρ fresh (bit (decide (ParityPriceDigits.count J.u≤i/2))):=by
      rw [←rawBit];exact (zeroBit a e).conj ((zeroBit a d).neg a)
    have sq : Small b (i/2):=hi.down (by omega)
    have su : Fits b (Seed.up J):=by rw [←md.top];exact Subtype.property _
    have sd : Fits b (Seed.down J):=by rw [←md.mate];exact Subtype.property _
    have left:=Reads.equal a q up sq su
    have right:=Reads.equal a q down sq sd
    have either:Reads h ρ (iteE (eq (metadata 0) (index 1)) (.reg .labels)
        (eq (metadata 0) (index 2)))
        (bit (decide (i/2=Seed.up J) || decide (i/2=Seed.down J))) :=by
      apply left.ite
      · intro yes;rw [yes,Bool.true_or];exact .reg a.one
      intro no;rw [no,Bool.false_or];exact right
    simpa [color,live,rootBit,kept] using valid.conj (either.neg a)
  intro off
  simp only [color,off,Bool.false_and]
  exact .zero

#print axioms readColor
end Start
end Tint
end WordRAM.Native.Low32.Chrono
