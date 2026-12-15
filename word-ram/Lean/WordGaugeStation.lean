import WordGaugeEntryInit
import WordGaugeDecode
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

namespace Station
open Reopen
open ParityDefect (single)
open ParityBud (ends)

variable {g₁ : ForestLine.Executable.Shelf F} {routes : Nat→List Nat} {origin : Lex P}

structure Panel (h : Mem b) (N : Nat) (u : Input F P) (g : ForestLine.Executable.Shelf F)
    (w : Books P) (routes : Nat→List Nat) : Prop where
  active : Present h N g.axes
  key : ∀i∈g.axes,get h .gram 8 0 i=(Reopen.block u w i+1:Nat)
  marked : ∀i∈g.axes,get h .gram 8 18 (Reopen.block u w i+1)=
      (((marker u w (Reopen.block u w i)).map dir).getD 0:Nat)
  side : ∀i∈g.axes,get h .gram 8 14 i=if i∈g.rows then 0 else 1
  route : ∀k∈w.cs,∀i<N,get h .gram 15 k (dir i)=bit (decide (i∈routes k))
  room : ∀i∈g.axes,i<N

theorem Panel.shift (p : Panel h N u g₁ w routes) (f : UpTo h out n) (s₀ : Small b 66)
    (cost : ∀k∈w.cs,Small b k) : Panel out N u g₁ w routes :=
  ⟨fun _ mi=>(f.gr _ (s₀.down (by decide)) _ (s₀.down (by decide)) _ (.inr (.inl (by decide)))).trans (p.active _ mi),
   fun _ mi=>(f.gr _ (s₀.down (by decide)) _ small_zero _ (.inr (.inl (by decide)))).trans (p.key _ mi),
   fun _ mi=>(f.gr _ (s₀.down (by decide)) _ (s₀.down (by decide)) _ (.inr (.inr (.inl (by decide))))).trans (p.marked _ mi),
   fun _ mi=>(f.gr _ (s₀.down (by decide)) _ (s₀.down (by decide)) _ (.inr (.inl (by decide)))).trans (p.side _ mi),
   fun _ mk _ mi=>(f.gr _ (s₀.down (by decide)) _ (cost _ mk) _ (.inl (by decide))).trans (p.route _ mk _ mi),
   p.room⟩

def keyE := Expr.add (readAt 0) (.reg .scale)
def baseE := Expr.add keyE keyE
def leftE := Double.read 14 baseE
def rightE := Double.read 14 (.add baseE (.reg .labels))
def markE := Double.read 18 (readAt 0)
def bareE := notE (eq leftE rightE)
def axisE := Expr.add (.reg .inner) (.reg .labels)
def cutE := Expr.add keyE (.mul (.reg .scale) (.reg .tj))
def rawE := Expr.load .gram (lit 15) cutE axisE
def siteE := iteE (eq markE axisE) (.reg .labels) rawE
def senderE := andE (readAt 3) (.test markE bareE .zero)
def idleE := andE (readAt 3) (.test markE (notE bareE) siteE)
def form : Figure := ⟨senderE,senderE,idleE⟩

theorem access (a : Const ρ) (hi : j≤33) (rd : Reads h ρ e i) :
    Reads h ρ (Double.read j e) (get h .gram 8 j i) := by
  obtain ⟨_,d,l⟩:=rd
  refine .raw (.load (a.literal _ (by decide)) (a.literal _ (by omega)) d) ?_
  have : load (lit j)=1+2*j:=by revert j;decide
  unfold Double.read
  rw [load,this,show load (lit 8)=17 by decide]
  omega

theorem keyRead (p : Panel h N u g₁ w routes) (a : Const ρ) (si : atReg ρ .inner i)
    (mi : i∈g₁.axes) :
    Reads h ρ keyE (Reopen.block u w i) ∧ Small b (Reopen.block u w i) ∧
    Reads h ρ markE (((marker u w (Reopen.block u w i)).map dir).getD 0:Nat) := by
  have v:=read8 (h:=h) a si (p:=0) (by decide)
  rw [p.key _ mi] at v
  have m:=access a (j:=18) (by decide) v
  rw [p.marked _ mi] at m
  have fit:Fits b (Reopen.block u w i+1:Nat):=by rw [←p.key _ mi];exact Subtype.property _
  have sm:Small b (Reopen.block u w i):=Small.down fit (Nat.le_succ _)
  have t:=v.added (Reads.reg a.neg) (by unfold Fits at *;omega)
  rw [show ((Reopen.block u w i+1:Nat):Int)+ -1=↑(Reopen.block u w i) by omega] at t
  exact ⟨t,sm,m⟩

def flag (g : ForestLine.Executable.Shelf F) (i : Nat) := if i∈g.B then 0 else 1

theorem bare (p : Panel h N u g₁ w routes) (v : Vault sc u g₁ w) (even : u.m%2=0)
    (a : Const ρ) (len : atReg ρ .terms N) (si : atReg ρ .inner i) (mi : i∈g₁.axes)
    (no : headKey w i=none) :
    Reads h ρ bareE (bit (single g₁.B (ParityCode.pair (i/2)))) := by
  obtain ⟨d,_,_⟩:=keyRead p a si mi
  rw [Reopen.block,no] at d
  have l:=freeBound v even mi no
  have f:2*(i/2)∈ends (graph u):=(indexed even).mpr (by omega)
  have g:2*(i/2)+1∈ends (graph u):=(indexed even).mpr (by omega)
  have m₁:=axisReal v f
  have m₂:=axisReal v g
  have small:=len.small.down (p.room _ m₂)
  have de:=d.added d (by change Fits b (↑(i/2)+↑(i/2));unfold Small at small;unfold Fits;omega)
  rw [show ((i/2:Nat):Int)+↑(i/2)=↑(2*(i/2):Nat) by omega] at de
  have ds:=de.added (Reads.reg a.one) (by rw [←Int.natCast_succ];exact nat_fits (small.down (by omega)))
  rw [←Int.natCast_succ] at ds
  have x:=access a (j:=14) (by decide) de
  have y:=access a (j:=14) (by decide) ds
  have eqx:get h .gram 8 14 (2*(i/2))=↑(flag g₁ (2*(i/2))) := (p.side _ m₁).trans (by simp [flag,v.realRow f]; split <;>rfl)
  rw [eqx] at x
  have eqy:get h .gram 8 14 (2*(i/2)+1)=↑(flag g₁ (2*(i/2)+1)) := (p.side _ m₂).trans (by simp [flag,v.realRow g]; split <;>rfl)
  rw [eqy] at y


  have sm (j : Nat) : Small b (flag g₁ j):=a.space.down (by unfold flag;split <;>decide)
  have e:single g₁.B (ParityCode.pair (i/2))= !decide (flag g₁ (2*(i/2))=flag g₁ (2*(i/2)+1)):=by
    by_cases m:2*(i/2)∈g₁.B <;>by_cases n:2*(i/2)+1∈g₁.B <;>simp [flag,m,n,single,ParityCode.pair]
  rw [e]
  exact (Reads.equal a x y (sm _) (sm _)).neg a

#print axioms bare
end Station

end Tint
end WordRAM.Native.Low32.Chrono
