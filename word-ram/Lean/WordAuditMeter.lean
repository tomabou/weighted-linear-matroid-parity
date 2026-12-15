import WordAuditDrive
import WordAuditBoot
/-! The caller supplies a live-axis directory, not the chosen set or the answer. -/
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

theorem childCharge {G:Nat} (positive:0<G) :
    due G 3 1≤22000*(G*depth (6*G)+G):=by
  let d:=depth (6*G)
  have lim:2^d≤48*G:=Notify.exponent positive
  have scan:=Nat.mul_le_mul_right d lim
  have wide:=Nat.mul_le_mul_right d positive
  change 1*d≤G*d at wide
  rw [Nat.one_mul] at wide
  unfold due quote Notify.price Bisect.fee Agenda.sortCharge
  change 6+(186*G+1+(4*2^d+1)+(33+28*G+(14*2^d+2^d*d*453+14+d*(18+96*G)))+3)+5 ≤
    22000*(G*d+G)
  rw [Nat.mul_add d,Nat.mul_left_comm d 96,Nat.mul_comm d G]
  rw [Nat.mul_assoc 48] at scan
  omega

def phaseCharge (G:Nat) (ls:List (Invoice F P)) :=
  budget G+marked ls*(11*(6*G)+5+due G 3 1)

variable {ls:List (Invoice F P)} {c0:Cursor sc u}

theorem aggregate (ph:Phase c0 ls) (hn:0<grand u) :
    phaseCharge (grand u) ls≤800000*(grand u*grand u)*(depth (6*grand u)+1) := by
  let G:=grand u
  let d:=depth (6*G)
  have used:marked ls≤3*G:=ph.bound.2.2.2.2
  have prices:11*(6*G)+5+due G 3 1≤23000*(G*d+G):=by
    have bound:=childCharge hn
    unfold d G
    omega
  have subtotal:=Nat.mul_le_mul used prices
  unfold phaseCharge budget
  change 704000*(G*G)+marked ls*(11*(6*G)+5+due G 3 1)≤800000*(G*G)*(d+1)
  rw [Nat.mul_add _ d]
  rw [Nat.mul_left_comm (3*G) 23000,Nat.mul_assoc 3 G,Nat.mul_add G,←Nat.mul_assoc G G d] at subtotal
  rw [Nat.mul_assoc 800000]
  omega

theorem metered {phases:List (List (Invoice F P))} {ans:Option (ParityLayout.Pairs Nat)}
    (j:Journal c0 phases ans) (hn:0<grand u) :
    (phases.map (phaseCharge (grand u))).sum ≤
      phases.length*(800000*(grand u*grand u)*(depth (6*grand u)+1)):=by
  induction j with
  | endAt now _ =>
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using aggregate now hn
  | moreAt now _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (aggregate now hn) ih)
      (Nat.le_of_eq (Nat.add_comm _ _))

#print axioms metered
#print axioms aggregate
end Foreign.Weave
end WordAudit
