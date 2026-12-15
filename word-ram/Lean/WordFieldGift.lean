import WordFieldDebtFork
import WordSalaryGrant
import WordBootWeightInit
namespace WordRAM.FieldCPU.Gift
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

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Native.Low32.Salary.Carry.Switch.Residual (Dues Outside grant sizeGrant)
variable {σ : State b f} {I : InputROM b f}

def spec (n : Nat) := 2000*n+10
def scaler : Expr := .add (.mul (.reg .blk) (.reg .terms)) (.reg .dig)
def args : List Code :=
  [.lit .blk 2000,.lit .dig 10,.capture .terms (.reg 16),.capture .old (.reg 23),
   .lit .labels 1,.lit .scale (-1),.compute false .outer scaler]

theorem set (front tail : List Code) (space : Small b (front.length+6))
    (tab : TripleTable H V M m R w K)
    (origin : labelAt σ (.reg 23)=j) (cnt : labelAt σ (.reg 16)=k)
    (wide : Small b (spec k)) (tiny : Small b 2000) :
    ∃G,Native.Run C I (front++args++tail) (atPC σ H front.length)
        (.step (atPC σ G (front.length+7))) 17 ∧
      Setup G.env j (spec k) R w ∧ atReg G.env .terms k ∧
      TripleTable G V M m R w K ∧ G.main=H.main ∧ G.aux=H.aux ∧
      G.env .hit=H.env .hit := by
  let A:=save H .blk 2000
  let B:=save A .dig 10
  let D:=save B .terms k
  let E:=save D .old j
  let G:=save E .labels 1
  let L:=save G .scale (-1)
  let Y:=save L .outer (spec k)
  have slot (i : Nat) (h : i<7) := WordBootCell.embedded front args tail i h
  have ok (i : Nat) (h : i≤6) := space.down (show front.length+i≤front.length+6 by omega)
  have small (z : Int) (h : z.natAbs≤2000) : Fits b z:=tiny.down h
  have term : Fits b (k:Int):=cnt ▸ captured σ (.reg 16)
  have ori : Fits b (j:Int):=origin ▸ captured σ (.reg 23)
  have one : Fits b 1 := small 1 (by decide)
  have neg : Fits b (-1) := small (-1) (by decide)
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.blk) (ok 0 (by decide))
    (slot 0 (by decide)) (small 2000 (by decide))
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.dig) (ok 1 (by decide))
    (slot 1 (by decide)) (small 10 (by decide))
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg 16)
    (ok 2 (by decide)) (slot 2 (by decide))
  have t₃:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.old) (a:=.reg 23)
    (ok 3 (by decide)) (slot 3 (by decide))
  rw [cnt] at t₂
  rw [origin] at t₃
  have t₄:=litAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dst:=.labels) (ok 4 (by decide))
    (slot 4 (by decide)) one
  have t₅:=litAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dst:=.scale) (ok 5 (by decide))
    (slot 5 (by decide)) neg
  have mul : Fits b (2000*(k:Int)):=wide.down (by unfold spec;omega)
  have eq : (spec k:Int)=2000*(k:Int)+10:=by simp [spec]
  have load : Eval L.main L.env scaler (spec k) 5 := by
    rw [eq]
    refine .add (.mul (var_read ?_) (var_read ?_) mul) (var_read ?_) ?_
    · exact ownEnv H .blk (small 2000 (by decide))
    · exact ownEnv B .terms term
    · exact ownEnv A .dig (small 10 (by decide))
    · rw [←eq];exact nat_fits wide
  have t₆:=compAt (C:=C) (I:=I) (σ:=σ) (H:=L) (r:=.outer) (ok 6 (by decide))
    (slot 6 (by decide)) load (nat_fits wide)
  exact ⟨Y,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ (.more t₅ (.one t₆)))))),
    ⟨⟨ownEnv E .labels one,ownEnv G .scale neg,tiny.down (by decide)⟩,
     ownEnv D .old ori,ownEnv L .outer (nat_fits wide),tab.br,tab.bw⟩,
    ownEnv B .terms term,⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,rfl,rfl,rfl⟩

#print axioms set
end WordRAM.FieldCPU.Gift
