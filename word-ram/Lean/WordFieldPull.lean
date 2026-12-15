import WordFieldPulseBits
import WordFieldSealOutput
namespace WordRAM.FieldCPU.Pull
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}


def wordAt : Expr := .load .gram .zero (.reg .outer) (.reg .dig)
def pick : Expr := .mul wordAt (.add wordAt (.reg .hit))

def codeAt (p : Nat) : List Code :=
  [.ordinary (.mov (.reg 6) (.reg 5)), .ordinary (.mov (.reg 7) (.reg 5)),
   .ordinary (.mov (.reg 8) (.reg 4)), .ordinary (.mov (.reg 9) (.reg 3)), .lit .hit 1,
   .ordinary (.le (.reg 8) (.reg 2) (p+14)),
   .ordinary (.dec (.reg 8) (.reg 8)), .ordinary (.dec (.reg 9) (.reg 9)),
   .ordinary (.dec (.reg 9) (.reg 9)), .capture .dig (.reg 8),
   .branch pick .zero (p+13), .ordinary (.mov (.ptr 7) (.reg 9)),
   .ordinary (.inc (.reg 7) (.reg 7)), .ordinary (.jump (p+5))]

def Site (q : List Code) (pc : Nat) :=
  ∀ j<14,q.getD (pc+j) (.ordinary .abort)=(codeAt pc).getD j (.ordinary .abort)

theorem placed (front back : List Code) :
    Site (front++codeAt front.length++back) front.length := by
  intro j lt
  have h : j<(codeAt front.length).length:=lt
  simp [List.getD,List.append_assoc,List.getElem?_append_right,List.getElem?_append_left h]

structure Banked (H : File b) (α : Nat→Int) (d k : Nat) : Prop where
  tag : atReg H.env .outer d
  digits : ∀i<k,get H.main .gram 0 d i=α i
  bound : ∀i<k,-2 ≤ α i ∧ α i ≤ 2

structure Reader (H : File b) (α : Nat→Int) (d k : Nat) : Prop extends Banked H α d k where
  unit : atReg H.env .hit 1

def mark (H : File b) (i : Nat) : File b := {H with env:=bind H.env .dig i}

theorem Reader.next (h : Reader H α d (k+1)) : Reader (mark H k) α d k :=
  ⟨⟨h.tag,fun _ e=>h.digits _ (by omega),fun _ e=>h.bound _ (by omega)⟩,h.unit⟩

theorem choose {v : Int} (bound : -2≤v ∧ v≤2) :
    (v*(v+1)<0 ∨ v*(v+1)=0 ∧ (0:Int)≤0) ↔ Pulse.even v=false := by
  have cases : v= -2 ∨ v= -1 ∨ v=0 ∨ v=1 ∨ v=2 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide

theorem Reader.test (h : Reader H α d (k+1)) (one : Small b 6) (fit : Small b k) :
    Eval (mark H k).main (mark H k).env pick (α k*(α k+1)) 11 := by
  have a : Eval (mark H k).main (mark H k).env wordAt (α k) 4 := by
    rw [←h.digits k (by omega)]
    exact Eval.load (h:=(mark H k).main) (ρ:=(mark H k).env) (a:=.gram) (i:=0) (j:=d) (k:=k) (p:=1) (q:=1) (r:=1) .zero (by rw [←show ((mark H k).env .outer).val=d from h.tag];exact .reg _)
      (by rw [←show ((mark H k).env .dig).val=(k:Int) from decode (nat_fits fit)];exact .reg _)
  have one' : Eval (mark H k).main (mark H k).env (.reg .hit) 1 1 := by
    rw [←show ((mark H k).env .hit).val=1 from h.unit]
    exact .reg _
  have bound:=h.bound k (by omega)
  refine .mul a (.add a one' ?_) ?_
  · unfold Fits;unfold Small at one;omega
  have cases : α k= -2 ∨ α k= -1 ∨ α k=0 ∨ α k=1 ∨ α k=2 := by omega
  unfold Fits;unfold Small at one
  rcases cases with e|e|e|e|e <;> rw [e] <;> omega

#print axioms Reader.test
end WordRAM.FieldCPU.Pull
