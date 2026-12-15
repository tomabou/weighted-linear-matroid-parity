import WordOriginCharged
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



open Native.Low32
open WordRelative.Source (contactAt after)
open PortController (span)
open WordOrbit.Address (axes)
variable {c : Cursor sc u} {r : Nat} {dir : Nat→Nat}

open WordGram
open Consult.Roster (Slot)
variable {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int} {dec : Coord→Option Nat}

open Roster.Previous (decodeAt addr decodeLen decodeRun)


open WordRoll.Buckets (Job cuts)
open WordSize (maxPrice)
open Carry (remaining)
open Native.Linear (RoomFor)
variable {W : Nat}

open WordRoll.Buckets (rate)

open WordRoll.Buckets (freeBound)

open WordRoll.Buckets (ReadyO shiftStart shiftEnd)
open WordRoll (moved)
variable {A B E : File b}


def lenPrice:=Expr.add (.reg .old) (.reg .scale)
def cutNum:=Expr.quot (.add (.reg .ti) (.mul (.reg .scale) (.add (.reg .tj) (.reg .tj))))
    (.add (.reg .labels) (.reg .labels))
def sizesCode : List Code:=[.capture .tj (.reg 16),.compute false .ti lenPrice,.compute false .tj cutNum]

theorem sizes (front back : List Code) (loc : Small b (front.length+2))
    (z : Charged c H B L₀ R w K) (even : u.m%2=0)
    (here : labelAt σ (.reg 16)=grand u) :
    let l:=remaining (contactAt c).x.harvest u
    let k:=cuts (contactAt c).x.harvest
    ∃G,Run C I (front++sizesCode++back) (atPC σ B front.length)
      (.step (atPC σ G (front.length+3))) 21 ∧
      atReg G.env .ti l ∧ atReg G.env .tj k ∧
      (∀ r : Reg, r ≠ .ti → r ≠ .tj → G.env r=B.env r) ∧ G.main=B.main ∧ G.aux=B.aux :=by
  intro l k
  let Y:=save B .tj (grand u)
  let Z:=save Y .ti l
  have size : l=grand u+grand u+2*k:=by
    unfold l k remaining cuts;rw [←PortController.totalColumns u even];omega
  have sl : Small b (l+1):=z.reg.src.small
  have sk:=sl.down (show k≤l+1 by omega)
  have e (j : Nat) (hj : j<3) := WordBootCell.embedded front sizesCode back j hj
  have a:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.tj) (a:=.reg 16)
    (loc.down (show front.length≤front.length+2 by omega)) (e 0 (by decide))
  rw [here] at a
  have len : Eval Y.main Y.env lenPrice l 3:=by
    have q:=Eval.add (var_read (show atReg Y.env .old (l+1:Nat) from z.reg.src))
      (var_read (show atReg Y.env .scale (-1) from z.reg.fixed.neg)) (h:=Y.main)
      (by unfold Fits;unfold Small at sl;omega)
    rw [show ↑(l+1:Nat)+(-1:Int)=(l:Int) by omega] at q
    exact q
  have tl:=nat_fits (sl.down (show l≤l+1 by omega))
  have t:=compAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (r:=.ti)
    (loc.down (show front.length+1≤front.length+2 by omega)) (e 1 (by decide)) len tl
  have gt : atReg Z.env .tj (grand u):=ownEnv B .tj (nat_fits (sl.down (by omega)))
  have label : atReg Z.env .labels 1:=z.reg.fixed.one
  have neg : atReg Z.env .scale (-1):=z.reg.fixed.neg
  have a0:=z.reg.fixed.space
  have recd : Eval Z.main Z.env cutNum k 11:=by
    refine .quot (.add (var_read (show atReg Z.env .ti l from ownEnv Y .ti tl))
      (.mul (var_read neg) (.add (var_read gt) (var_read gt) ?_) ?_) ?_)
      (.add (var_read label) (var_read label) ?_) ?_ ?_ (nat_fits sk)
    all_goals first | decide | (unfold Fits;unfold Small at sl a0;omega) | omega
  have u₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (r:=.tj)
    loc (e 2 (by decide)) recd (nat_fits sk)
  exact ⟨_,.more a (.more t (.one u₀)),ownEnv Y .ti tl,ownEnv Z .tj (nat_fits sk),
    fun r i j=>by simp [save,Z,Y,WordRAM.bind,i,j],rfl,rfl⟩

#print axioms sizes
end WordRAM.FieldCPU.Gift
