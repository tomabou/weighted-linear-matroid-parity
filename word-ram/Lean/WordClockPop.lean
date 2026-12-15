import WordClockWindow
import WordClockJump
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Clock.Cuts
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}

open WordClockJump
variable {color J:Nat→Nat}

def seek (xs:List Nat) (color J:Nat→Nat) (k stop p:Nat) :=
  if p<stop then
    if color (xs[p]?.getD 0)=k then J p else p
  else p

def pop (xs:List Nat) (color J:Nat→Nat) (k stop p:Nat) :=
  let j:=seek xs color J k stop p
  if j<stop then some (xs[j]?.getD 0,j+1) else none

theorem seeking (good:Good xs color J) (limit:stop≤xs.length) (hp:p<stop) :
    Link xs color k p (seek xs color J k stop p) := by
  have h:p<xs.length:=by omega
  let i:=xs[p]
  have hit:xs[p]?=some i:=List.getElem?_eq_getElem h
  rw [seek,ite_eq_left hp,hit,Option.getD_some]
  by_cases same:color i=k
  · rw [ite_eq_left same,←same]
    exact good p i hit
  rw [ite_eq_right same]
  exact aim hit same

theorem exactPop (good:Good xs color J) (limit:stop≤xs.length) :
    FiveScanTree.Cursor (pop xs color J k stop) (active xs color k stop) := by
  intro p
  by_cases yes:p<stop
  · have q:=seeking (k:=k) good limit yes
    let j:=seek xs color J k stop p
    rw [q.skip]
    by_cases inb:j<stop
    · have h:j<xs.length:=by omega
      let i:=xs[j]
      have hit:xs[j]?=some i:=List.getElem?_eq_getElem h
      have z:=head (f:=color) (k:=k) hit inb
      rw [ite_eq_right (q.clear i hit)] at z
      rw [z,pop]
      rw [ite_eq_left inb]
      rw [hit];rfl
    rw [out (Nat.le_of_not_lt inb),pop]
    rw [ite_eq_right inb]
    rfl
  simp [out (Nat.le_of_not_lt yes),pop,seek,yes,FiveScanTree.rest]

def sequence (x:Sheet F P) (k:Nat) (lane:Bool) (p:Nat) :=
  let side:= !(task x).g.pos k
  let color:=(task x).g.block
  (active (bank x lane side) color (color k) (gap x k lane side true) p).map (k,·)

def pull (x:Sheet F P) (k:Nat) (lane:Bool) (J:Nat→Nat) (p:Nat) :=
  let side:= !(task x).g.pos k
  let color:=(task x).g.block
  (pop (bank x lane side) color J (color k) (gap x k lane side true) p).map fun t=>((k,t.1),t.2)

theorem series (send:role x k=.plus) :
    let side:= !(task x).g.pos k
    let color:=(task x).g.block
    let J:=jumps (bank x lane side) color
    FiveScanTree.Cursor (pull x k lane J) (sequence x k lane) ∧
      sequence x k lane (gap x k lane side false)=FiveScan.stream (task x) (k,FiveScan.group (task x) lane) := by
  intro side color J
  refine ⟨?_,seed send⟩
  intro p
  have h:=exactPop (k:=color k) (installed (bank x lane side) color)
    (show gap x k lane side true≤(bank x lane side).length from List.length_filter_le _ _) p
  unfold pull sequence
  dsimp only
  change FiveScanTree.rest _ ((pop (bank x lane side) color J (color k) (gap x k lane side true) p).map _)=_
  cases e:pop (bank x lane side) color J (color k) (gap x k lane side true) p with
  | none =>
    rw [e] at h
    exact congrArg (List.map (k,·)) h
  | some pair =>
    rw [e] at h
    exact congrArg (List.map (k,·)) h

#print axioms series
end Clock.Cuts
end WordAudit

