import WordGaugeTariff
import WordGaugeBootActual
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

open Ordinary
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save ownEnv captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read)
open Pane (Directory key address)
open Probe (index)
namespace Scan
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {v : Frontline F P} {ct : Ctrl F P}


def alive (h : Mem b) (N : Nat) (g : Birth F P) :=
  ∀i<N,get h .gram 8 3 i=if i∈g.desk.shelf.axes then 1 else 0

def fetch : Expr := .load .gram (lit 8) (lit 3) (.reg .outer)
def value : Expr := .test fetch .zero (inc .inner)
def draw : Cmd := .store .gram (lit 8) .zero (.reg .outer) value

theorem valueAt (c : Const ρ) (a : alive h N g) (mi : i<N)
    (oi : atReg ρ .outer i)
    (active : i∈g.desk.shelf.axes →
      atReg ρ .inner (g.desk.s.g.block i) ∧ Small b (g.desk.s.g.block i+1)) :
    ∃q,Exec h ρ draw (put h .gram 8 0 i (block g i)) q ∧ q≤51 ∧ Small b (block g i) := by
  have e:= Eval.load (a:=.gram) (c.literal (h:=h) (8:Nat) (by decide)) (c.literal (3:Nat) (by decide))
    (var_read oi)
  rw [a i mi] at e
  by_cases m : i∈g.desk.shelf.axes
  · obtain ⟨u,sm⟩:=active m
    rw [ite_eq_left m] at e
    rw [block,ite_eq_left m]
    exact ⟨_,.store (c.literal _ (by decide)) zero_read (var_read oi)
      (.no e (by decide) (Ingest.Const.incAt c _ u sm)),by decide,sm⟩
  rw [ite_eq_right m] at e
  rw [block,ite_eq_right m]
  exact ⟨_,.store (c.literal _ (by decide)) zero_read (var_read oi) (.yes e zero_read),by decide,small_zero⟩

def code (pc : Nat) : List Code :=
  [.ordinary (.le (.reg 10) (.reg 11) (pc+8)),
   .ordinary (.mov (.reg 12) (.ptr 13)),
   .capture .inner (.ptr 12),
   .capture .outer (.reg 11),
   .execute false draw,
   .ordinary (.inc (.reg 11) (.reg 11)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.jump pc),
   .ordinary (.lit (.reg 12) 0)]

structure Placed (b pc : Nat) (prog : List Code) : Prop where
  room : Small b (pc+9)
  atCode : ∀i,i<9→prog.getD (pc+i) (.ordinary .abort)=(code pc).getD i (.ordinary .abort)

theorem placed (front back : List Code) (room : Small b (front.length+9)) :
    Placed b front.length (front++code front.length++back) :=
  ⟨room,fun i h=>WordBootCell.embedded front (code front.length) back i h⟩

def load (σ : State b f₀) := WordBootCursor.write σ 12 (labelAt σ (.ptr 13))
def bumpAll (σ : State b f₀) := bump (bump (load σ) 11) 13
def done (σ : State b f₀) := WordBootCursor.write σ 12 0

theorem loadAt {p : Nat} (room : Small b p)
    (entry : prog.getD p (.ordinary .abort) = .ordinary (.mov (.reg 12) (.ptr 13))) :
    Tick C I prog (atPC σ H p) (.step (atPC (load σ) H (p+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket Ordinary.next go load WordBootCursor.write
  simp only [idx_eq room];rfl

theorem exitAt {p : Nat} (room : Small b p)
    (entry : prog.getD p (.ordinary .abort) = .ordinary (.lit (.reg 12) 0)) :
    Tick C I prog (atPC σ H p) (.step (atPC (done σ) H (p+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket Ordinary.next go done WordBootCursor.write
  simp only [idx_eq room]

theorem executeAt {p q : Nat} (room : Small b p)
    (entry : prog.getD p (.ordinary .abort) = .execute false draw) (run : Exec H.main H.env draw out q) :
    Tick C I prog (atPC σ H p) (.step (atPC σ {H with main:=out} (p+1))) (q+1) := by
  unfold Tick Native.fetch atPC
  rw [show (go σ p).pc.val=p from idx_eq room,entry]
  have h : onward (go σ p) (H.save false out)=.step (atPC σ {H with main:=out} (p+1)):=by
    simp [onward,File.save,go,Ordinary.next,atPC,idx_eq room]
  unfold atPC at h
  rw [←h];exact Do.execute (lane:=false) run

#print axioms valueAt
#print axioms executeAt
end Scan
end WordRAM.Native.Low32.Chrono
