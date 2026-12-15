import WordClockWire
import WordClockFeed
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}


namespace Gap
open Cuts (bank gap mask dir)
variable {up:Bool} {rx tx:List Nat}
def prior (x:Sheet F P) (lane up:Bool) (i j:Nat) := dir up (mask x i lane up) j

theorem ascending (x:Sheet F P) (lane sideBit up:Bool):
    (current x true sideBit).Pairwise (fun i k=>∀ j, prior x lane up k j=true → prior x lane up i j=true):=by
  have h:=FiveScanFast.arranged (task x) true sideBit
  rw [FiveScanFast.Sorted,FiveScanFast.contents] at h
  apply h.imp
  intro i k e j
  cases up
  · simp [prior,dir,Cuts.mask,FiveScanFast.lower];grind
  simp only [prior,dir,Cuts.mask,FiveScanFast.upper,FiveScan.below]
  cases (task x).cap <;> cases lane <;> simp <;> grind

theorem descending (x:Sheet F P) (lane sideBit up:Bool) (i:Nat):
    (current x lane sideBit).reverse.Pairwise (fun j k=>prior x lane up i j=true → prior x lane up i k=true):=by
  rw [List.pairwise_reverse]
  exact Cuts.prefixLaw x i lane sideBit up

/-- Receivers are consumed once in descending order. A true comparison
leaves the receiver in place and retires the current sender; a false one
retires one receiver, independently of the next sender. -/
inductive Sweep (p:Nat→Nat→Bool) (limit:Nat→Nat):List Nat→List Nat→Prop
  | nil (ys:List Nat): Sweep p limit [] ys
  | emit {i:Nat} {xs ys:List Nat} (edge:∀j,ys.head?=some j→p i j=true)
    (bound:limit i=ys.length)
    (next:Sweep p limit xs ys): Sweep p limit (i::xs) ys
  | skip {i j:Nat} {xs ys:List Nat} (edge:p i j=false)
    (next:Sweep p limit (i::xs) ys):Sweep p limit (i::xs) (j::ys)

theorem sweep {p:Nat→Nat→Bool} {limit:Nat→Nat}
    (asc:tx.Pairwise (fun i k=>∀j,p k j=true→p i j=true))
    (desc:∀i, rx.Pairwise (fun j k=>p i j=true→p i k=true))
    (balance:∀i∈tx,limit i=(rx.filter (p i)).length):
    Sweep p limit tx rx:=by
  induction tx generalizing rx with
  | nil=>exact .nil _
  | cons i tx ih=>
    induction rx with
    | nil=>
      exact .emit (by simp) (balance _ (by simp))
        (ih (List.pairwise_cons.mp asc).2 desc (fun _ m=>balance _ (List.mem_cons_of_mem _ m)))
    | cons j rx step=>
      cases h:p i j
      · apply Sweep.skip h
        apply step (fun l=>(List.pairwise_cons.mp (desc l)).2)
        intro k mk
        have q:p k j=false:=by
          rcases List.mem_cons.mp mk with e | t
          · exact e.symm ▸ h
          cases s:p k j
          · rfl
          have:= (List.pairwise_cons.mp asc).1 k t j s
          simp [h] at this
        simpa [q] using balance k mk
      · apply Sweep.emit (by simpa using h)
        · rw [balance i (by simp)]
          have eq:(j::rx).filter (p i)=j::rx:=by
            apply List.filter_eq_self.mpr
            intro k mk
            rcases List.mem_cons.mp mk with e|t
            · exact e.symm ▸ h
            exact (List.pairwise_cons.mp (desc i)).1 k t h
          rw [eq]
        exact ih (List.pairwise_cons.mp asc).2 desc (fun _ m=>balance _ (List.mem_cons_of_mem _ m))

theorem schedule (x:Sheet F P) (lane sideBit up:Bool):
    Sweep (prior x lane up) (fun i=>gap x i lane (!sideBit) up)
      (current x true sideBit) (current x lane (!sideBit)).reverse:=by
  apply sweep (ascending _ _ _ _) (descending _ _ _ _)
  intro i _
  rw [List.filter_reverse,List.length_reverse]
  rfl

#print axioms schedule
end Gap
end Clock.Agenda
end WordAudit
