import PortSeatRoster
import PortChartRackPlain
/-! Untouched real pairs are classified by their actual physical sides, regardless of prior history. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortChart.Exit.Reopen (freeBound indexed)
open ParityBud (ends)
abbrev plain (g : Shelf F) (i : Nat) := classAt (PortRoster.initial g.rows g.cols) i

theorem sideRow (a : Vault sc u g w) (even : u.m%2=0) (real : i/2<grand u) :
    decide (i∈g.rows)=decide (i∈g.B) := by
  have h := (indexed even (i:=i)).mpr real
  have nd := ((ParityLayout.grouping g.B g.N g.D g.E).nodup_iff.mp a.grounded.sparse.1)
  have non : i∉g.D := fun m=>(List.nodup_append.mp nd).2.2 i (a.grounded.part.subset h)
    i (List.mem_append_left _ m) rfl
  simp [Shelf.rows,non]

theorem plainEq (a : Vault sc u g w) (even : u.m%2=0) (on : i∈g.axes)
    (clear : headKey w i=none) (routes : Nat→List Nat) :
    plain g i=code (role u g w routes i) := by
  have real := freeBound a even on clear
  rw [plain,classAt,xorWord,PortClass.rosterBit,PortClass.rosterBit,sideRow a even (by omega),
    sideRow a even (by omega),role,clear]
  change (if ParityDefect.single g.B (pair (i/2)) then 1 else 2)=
    code (if i/2<grand u ∧ ParityDefect.single g.B (pair (i/2)) then .plus else .idle)
  cases (ParityDefect.single g.B (pair (i/2))) <;> simp [real,PortClockShift.code]

def localCode (w : Books P) (routes : Nat→List Nat) (k i : Nat) :=
  if i=bud w k ∨ i∈routes k then 2 else 0

def label (u : Input F P) (w : Books P) (ks : List Nat) (i : Nat) :=
  match ks.find? (fun k=>cabin w k i) with
  | some k => grand u+k
  | none => i/2

def color (g : Shelf F) (w : Books P) (routes : Nat→List Nat) (ks : List Nat) (i : Nat) :=
  match ks.find? (fun k=>cabin w k i) with
  | some k => localCode w routes k i
  | none => plain g i

theorem colorRead (a : Vault sc u g w) (even : u.m%2=0) (on : i∈g.axes) (routes : Nat→List Nat) :
    color g w routes w.cs i=code (role u g w routes i) := by
  change (match headKey w i with
    | some k => localCode w routes k i
    | none => plain g i)=_
  cases h : headKey w i with
  | none => exact plainEq a even on h routes
  | some k =>
    rw [role,h]
    by_cases b : i=bud w k ∨ i∈routes k <;> simp [b,localCode,PortClockShift.code]

theorem labelStep (u : Input F P) (w : Books P) (k i : Nat) (ks : List Nat) :
    label u w (k::ks) i=if cabin w k i then grand u+k else label u w ks i := by
  cases h : cabin w k i <;> simp [label,h]
theorem colorStep (g : Shelf F) (w : Books P) (routes : Nat→List Nat)
    (k i : Nat) (ks : List Nat) :
    color g w routes (k::ks) i=if cabin w k i then localCode w routes k i else color g w routes ks i := by
  cases h : cabin w k i <;> simp [color,h]

#print axioms sideRow
#print axioms plainEq
#print axioms colorRead
#print axioms labelStep
#print axioms colorStep

end PortSeat
