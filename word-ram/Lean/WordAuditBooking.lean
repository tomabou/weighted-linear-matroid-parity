import WordAuditMeter
import WordAuditStock
import WordAuditSetArgs
/-! Chronological charge: startup with register preservation and spill, then every actual child, including address generation, reload and rescans. -/
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select (Resident)
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


open WordOrbit (Invoice marked)
open WordRelative.Source (Phase Journal)


open PortBill (physical)
def pinCost (u:Input F P) := addressPrice (physical u.n)+8
def firstCost (u:Input F P) := pinCost u+once (grand u)+1
def perCost (u:Input F P) := pinCost u+15+(11*(6*grand u)+5)+due (grand u) 3 1
def tabCost (u:Input F P) (ls:List (Invoice F P)) :=
  firstCost u + marked ls*perCost u

variable {ls:List (Invoice F P)} {c0:Cursor sc u}

theorem full_phase (ph:Phase c0 ls) (hn:0<grand u) :
    tabCost u ls ≤ 1200000*(grand u*grand u)*(depth (6*grand u)+1):=by
  let G:=grand u
  let d:=depth (6*G)
  have used:marked ls≤3*G:=ph.bound.2.2.2.2
  have pin:pinCost u≤73004*G:=by
    unfold pinCost addressPrice physical Input.n G
    unfold grand ParityPriceDigits.count at hn ⊢
    omega
  have prices:perCost u≤96000*(G*d+G):=by
    have bound:=childCharge hn
    unfold perCost
    change pinCost u+15+(11*(6*G)+5)+due G 3 1≤_
    change due G 3 1≤22000*(G*d+G) at bound
    change 0<G at hn
    omega
  have subtotal:=Nat.mul_le_mul used prices
  unfold tabCost firstCost once openingCost budget
  change pinCost u+(704000*(G*G)+36+25)+1+marked ls*perCost u≤1200000*(G*G)*(d+1)
  rw [Nat.mul_add _ d]
  rw [Nat.mul_left_comm (3*G) 96000,Nat.mul_assoc 3 G,Nat.mul_add G,←Nat.mul_assoc G G d] at subtotal
  rw [Nat.mul_assoc 1200000]
  have sq:G≤G*G:=by simpa [G] using Nat.mul_le_mul_left (grand u) hn
  change 0<G at hn
  omega

theorem full_journal {phases:List (List (Invoice F P))} {ans:Option (ParityLayout.Pairs Nat)}
    (j:Journal c0 phases ans) (hn:0<grand u) :
    (phases.map (tabCost u)).sum ≤
      phases.length*(1200000*(grand u*grand u)*(depth (6*grand u)+1)):=by
  induction j with
  | endAt now _ =>
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using full_phase now hn
  | moreAt now _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (full_phase now hn) ih)
      (Nat.le_of_eq (Nat.add_comm _ _))

#print axioms full_journal
end Foreign.Weave
end WordAudit
