import WordGaugeScalarPower
import WordBootWeightInit
import WordBootWeightAbs
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open WordSize (maxPrice)
open WordGlobalWidth (bits reserve)

variable {d W cold : Nat}

open WordBootGate (captureAt ownEnv captured save)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
open Probe (index)
variable {header : Nat}

def base : Expr := .add (.quot (.reg .outer) (.reg .ti)) (.add (.reg .labels) (.reg .labels))
def times : Nat → Expr
  | 0 => .reg .old
  | e+1 => .mul (times e) base

theorem floorSize (d n:Nat) : 256*(n+2) ≤ offset d n := by
  have g:=Nat.pow_le_pow_right (show 0<n+2 by omega) (show 1≤degree d by unfold degree;omega)
  rw [Nat.pow_one] at g
  exact Nat.mul_le_mul (show 256≤factor by decide) g

theorem scaleCost (p:atReg ρ .outer (PortBill.physical n)) (q:atReg ρ .ti 64)
    (one:atReg ρ .labels 1) (old:atReg ρ .old factor)
    (sz:Small b (offset d n)) (le:j≤degree d) :
    Eval h ρ (times j) (factor*(n+2)^j:Nat) (1+8*j) := by
  have limit:=sz.down (floorSize d n)
  have nfit (i:Nat) (hi:i≤n+2) := nat_fits (limit.down (show i≤256*(n+2) by omega))
  have e : Eval h ρ base (n+2:Nat) 7 := by
    have v : Eval h ρ (.quot (.reg .outer) (.reg .ti)) n 3 :=
      .quot (var_read p) (var_read q) (by decide) (by unfold PortBill.physical;omega) (nfit _ (by omega))
    rw [Int.natCast_add,show ((2:Nat):Int)=1+1 by decide]
    exact .add v (.add (var_read one) (var_read one) (nfit 2 (by omega)))
      (by rw [show (n:Int)+(1+1)=((n+2:Nat):Int) by omega];exact nfit (n+2) (by omega))
  induction j with
  | zero => simpa only [times,Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using
      (var_read (h:=h) old)
  | succ j ih =>
    have bound:=nat_fits (sz.down (Nat.mul_le_mul_left factor
      (Nat.pow_le_pow_right (show 0<n+2 by omega) le)))
    have eq : ((factor*(n+2)^(j+1):Nat):Int)=((factor*(n+2)^j:Nat):Int)*((n+2:Nat):Int):=by
      rw [Nat.pow_succ,←Nat.mul_assoc,Int.natCast_mul]
    rw [eq] at bound
    rw [eq,show 1+8*(j+1)=1+8*j+7+1 by omega]
    exact .mul (ih (by omega)) e bound

theorem physSize (re : Reach T sc u x) (legal:u.Legal) (room : Small b (2*offset d u.n)) :
    Small b (PortBill.physical u.n + 1 + count x + grand u + 1) := by
  obtain ⟨ok,_,_,_,_,act⟩:=re.authorized
  have small := act.hist.place.bound act.hist.valid.final ok.state.mounted.st.escrow.unique
  have eq : (axes x).length=2*(grand u+x.book.cs.length) :=
    RoundState.countAxes ok.state.mounted.st ok.state.even
  have gn : grand u≤2*u.n:=by
    have h:=legal.2.1
    unfold grand ParityPriceDigits.count Input.n at *
    omega
  have floor:=floorSize d u.n
  apply room.down
  unfold count steps PortBill.physical;omega

def kickoff (header d : Nat) : List Code :=
  [.compute false .terms (.add (.reg .old) (.reg .scale)),
   .capture .width (.reg 16), .capture .outer (.reg header),
   .lit .ti 64, .lit .old factor, .compute false .old (times (degree d))]

def finish : List Code :=
  [.compute false .outer (.add (.reg .outer) (.reg .labels)),
   .compute false .inner (.add (.reg .width) (.reg .labels)),
   .compute false .tj (.add (.quot (.reg .terms) (.add (.reg .labels) (.reg .labels)))
                        (.mul (.reg .scale) (.reg .width))),
   .compute false .seen (.add (.reg .terms) (.reg .tj)),
   .compute false .blk (.add (.reg .outer) (.add (.reg .seen) (.reg .tj))),
   .compute false .ti (.add (.add (.reg .seen) (.reg .tj)) (.add (.reg .tj) (.reg .tj)))]

def settings (header d : Nat) := kickoff header d ++ finish

structure Primed (ρ:Env b) (n t g K m:Nat) : Prop extends Const ρ where
  axis : atReg ρ .terms t
  width : atReg ρ .width g
  number : atReg ρ .outer (PortBill.physical n)
  height : atReg ρ .old K
  hit : atReg ρ .hit m

#print axioms scaleCost
end WordRAM.Native.Low32.Flat.Main
